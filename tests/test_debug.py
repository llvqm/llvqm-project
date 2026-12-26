import json
import math
from pathlib import Path
import tempfile
import unittest

import llvqm as l
from llvqm import Debugger, Error, qir
from llvqm.core import block, flow, instruction as op
from test_build import launch
from test_flow import CASES, EX, word


class Steps(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.src = EX/"adaptive.llq"
        cls.sites = {}
        cls.ir = l.load(cls.src, locations=cls.sites)

    def test_replay_requires_ir_before_constructing_a_session(self):
        from unittest.mock import patch
        from llvqm.core import digest
        record = Debugger(self.ir, CASES[0][0]).record()
        record["input"].update(ir="stored.llq", hash=digest("stored.llq"))
        with patch.object(Debugger, "__init__", side_effect=AssertionError("unexpected session")):
            with self.assertRaisesRegex(Error, "replay input mismatch"):
                Debugger.replay(record)

    def test_paths(self):
        self.assertEqual(l.load(self.src), self.ir)
        for draws, expected in CASES:
            with self.subTest(draws=draws):
                d = Debugger(self.ir, draws)
                self.assertEqual(d.result, l.run(self.ir, draws))
                self.assertEqual(word(d.result), expected)
                measures = [event for event in d.events if event["kind"] == "measure"]
                self.assertEqual([e["wire"] for e in measures],
                                 [0, 1, 3] if expected == "000" else [0, 1, 2, 3])
                self.assertEqual([[e["slot"], e["bit"]] for e in measures], d.result["measurements"])
                for event in measures:
                    before = d.seek(event["index"])
                    self.assertEqual(before["state"]["draws"], event["draws"])
                    post = d.step()
                    self.assertEqual(post["state"]["draws"], event["draws"]+1)
                    self.assertEqual(d.back(), before)
                    self.assertEqual(d.result, l.run(self.ir, draws))
                end = d.until("return")
                self.assertEqual(end["event"]["bits"], d.result["bits"])
                self.assertEqual(d.back(d.cursor)["state"]["amplitudes"][0], [1, 0])

    def test_breakpoints(self):
        d = Debugger(self.src, CASES[3][0])
        self.assertEqual(d.current["event"]["source"]["line"], 8)
        stop = d.until("measure", occurrence=3)
        point = stop["event"]["source"]
        self.assertEqual((point["wireName"], point["line"], point["column"]), ("c", 14, 15))
        self.assertIn("measure c", point["text"])
        self.assertEqual(stop["event"]["p1"], .5)
        self.assertAlmostEqual(stop["state"]["amplitudes"][1][0], math.sqrt(.5), places=15)
        edge = d.step()["event"]
        self.assertEqual((edge["kind"], edge["slot"], edge["bit"]), ("branch", 3, True))
        self.assertEqual(edge["next"], edge["one"])
        self.assertEqual(d.until(wire=3, line=18)["event"]["source"]["wireName"], "d")
        with self.assertRaisesRegex(Error, "no matching"):
            d.until("measure", wire=2)
        self.assertEqual(Debugger.replay(json.loads(json.dumps(d.record()))).record(), d.record())

    def test_fallback_limits_reset(self):
        ir = flow(4, [block([op("x", 3), op("reset", 3), op("measure", 3)], [0])], 1)
        d = Debugger(ir, [.6, .5], max_amplitudes=2)
        ir["blocks"].clear()
        before = d.until("reset")
        self.assertNotIn("source", before["event"])
        self.assertTrue(before["state"]["truncated"])
        self.assertEqual(before["state"]["amplitudeCount"], 16)
        self.assertTrue(before["event"]["bit"])
        self.assertEqual(d.seek(1, offset=8)["state"]["amplitudes"], [[1, 0], [0, 0]])
        self.assertEqual(d.seek(2, offset=0)["state"]["amplitudes"], [[1, 0], [0, 0]])
        self.assertEqual(d.result["draws"], 2)
        self.assertEqual(d.result["bits"], [False])
        self.assertFalse(any("state" in row for row in d.events))
        self.assertEqual(d.back(), before)
        with self.assertRaisesRegex(Error, "outside state"):
            d.seek(1, offset=16)
        with self.assertRaisesRegex(Error, "outside execution"):
            d.seek(55)
        with self.assertRaises(Error):
            d.back(2)
        self.assertEqual(d.current, before)

    def test_missing_draw_and_changed_history(self):
        with self.assertRaisesRegex(Error, "missing replay sample at index 2"):
            Debugger(self.ir, [.25, .75])
        with self.assertRaisesRegex(Error, "capacity"):
            Debugger(self.ir, max_qubits=1)
        with self.assertRaisesRegex(Error, "samples"):
            Debugger(self.ir, [math.nan])
        d = Debugger(self.ir, CASES[1][0])
        data = d.record()
        data["events"][0]["wires"] = [1]
        with self.assertRaisesRegex(Error, "recorded execution mismatch"):
            Debugger.replay(data)
        self.assertNotEqual(data["events"], d.events)

    def test_qir(self):
        text = "\n; first\n" + qir.render(self.ir)
        sites = {}
        self.assertEqual(qir.parse(text, locations=sites), self.ir)
        self.assertIn("__mz__", text.splitlines()[sites[10, 3]["line"]-1])
        self.assertIn("br i1", sites[10, 4]["text"])
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/"entry.ll"
            path.write_text(text)
            d = Debugger(path, CASES[0][0])
            self.assertEqual(d.until("branch")["event"]["source"]["file"], str(path))
            self.assertEqual(d.until("measure", wire=3)["event"]["source"]["text"].strip(),
                             sites[0, 0]["text"].strip())

    def test_build_lines(self):
        with tempfile.TemporaryDirectory() as tmp:
            result = l.build(self.src, targets="forte", budget=1, output_dir=tmp)
            self.assertEqual(result["status"], 1)
            issue, = result["devices"]["forte"]["diagnostics"]
            self.assertEqual(issue["code"], "branch")
            self.assertEqual(issue["line"], self.sites[issue["block"], issue["instruction"]]["line"])

    def test_basis_order(self):
        result = launch("debug", EX/"bell.llq", "--samples", ".5,.5", "--break", "measure")
        self.assertIn("q0 on the right", result.stdout)
        self.assertIn("[3]  |11⟩", result.stdout)

    def test_cli(self):
        result = launch("debug", self.src, "--samples", ".25,.25,.25", "--break", "measure",
                        "--occurrence", "3", "--max-amplitudes", "0", "--json")
        self.assertEqual(result.returncode, 0, result.stderr)
        data = json.loads(result.stdout)
        self.assertEqual(data["events"][data["cursor"]]["source"]["wireName"], "d")
        self.assertEqual(data["state"]["amplitudes"], [])
        self.assertEqual(word(data["result"]), "000")
        self.assertEqual(Debugger.replay(data).result, data["result"])


class NativeSteps(unittest.TestCase):
    def test_around_boundary(self):
        ir = flow(1, [block([op("h", 0), op("measure", 0)], [0])], 1)
        for u in (math.nextafter(.5, 0), .5, math.nextafter(.5, 1)):
            d = Debugger(ir, [u])
            event = d.step()["event"]
            self.assertEqual(event["sample"], u)
            self.assertEqual(event["bit"], u < .5)
            self.assertEqual(l.run(ir, [u], jit=True)["bits"], d.result["bits"])


class Differential(unittest.TestCase):
    def test_stage_and_branch(self):
        d = Debugger(EX/"adaptive.llq", [.25, .25, .25, .25])
        first = d.record()["input"]["ir"]
        altered = d.record()["input"]["ir"]
        edge = altered["blocks"][-1]
        edge["one"], edge["zero"] = edge["zero"], edge["one"]
        report = d.compare(passes=[], stages=[("clean", first), ("swap", altered)])
        issue = report["first"]
        self.assertEqual((issue["stageIndex"], issue["stage"], issue["fields"]), (2, "swap", ["next"]))
        self.assertEqual(issue["expected"]["source"]["line"], 11)
        self.assertEqual(issue["observation"], 1)
        self.assertFalse(issue["possibleRounding"])
        self.assertEqual(issue["candidates"][0]["originals"][0]["line"], 11)
        self.assertTrue(d.compare()["matches"])

    def test_operator_and_wire(self):
        d = Debugger(EX/"bell.llq", [.25, .25])
        altered = d.record()["input"]["ir"]
        altered["blocks"][0]["ops"][0] = op("z", 0)
        issue = d.compare(stages=[("replace", altered)])["first"]
        self.assertEqual(issue["stage"], "replace")
        self.assertEqual(issue["candidates"][0]["originals"][0]["line"], 6)
        self.assertEqual(issue["expected"]["source"]["line"], 8)
        self.assertIn("bit", issue["fields"])
        other = d.record()["input"]["ir"]
        other["blocks"][0]["ops"][2]["wires"] = [1]
        report = d.compare(passes=[], stages=[("wire", other)])
        self.assertEqual(report["first"]["fields"], ["wire"])
        self.assertEqual(report["stages"][0]["lean"]["result"], report["stages"][1]["lean"]["result"])

    def test_inverse_and_zero_origins(self):
        ops = [op("swap", 0, 1), op("tdg", 0), op("t", 0), op("rz", 0, angles=["pi/3"]),
               op("rz", 1, angles=["0"]), op("rz", 0, angles=["-pi/3"]), op("swap", 1, 0)]
        ir = flow(2, [block(ops)], 0)
        report = Debugger(ir, []).compare()
        self.assertTrue(report["matches"])
        edits = [e for stage in report["stages"] for e in stage["changes"]]
        self.assertEqual([(e["rule"], [p["instruction"] for p in e["originals"]])
                          for e in edits], [("fold-phase", [1, 2]), ("fold-rotations", [4]),
                                            ("fold-rotations", [3, 5]), ("swap", [0, 6])])
        self.assertTrue(all(e.get("zero") for e in edits[1:3]))
        # The nested pass names both instructions of every pair it removes.
        ops = [op("cp", 0, 1, angles=["pi/4"]), op("h", 1), op("rz", 1, angles=["pi/3"]),
               op("rz", 1, angles=["-pi/3"]), op("h", 1), op("cp", 0, 1, angles=["-pi/4"])]
        report = Debugger(flow(2, [block(ops)], 0), []).compare(passes=["fold-nested"])
        self.assertTrue(report["matches"])
        edits = [e for stage in report["stages"] for e in stage["changes"]]
        self.assertEqual([[p["instruction"] for p in e["originals"]] for e in edits], [[2, 3], [1, 4], [0, 5]])

    def test_origins(self):
        x, cx = op("x", 0), op("cx", 0, 1)
        rz = op("rz", 0, angles=["pi/5"])
        ir = flow(2, [block([rz, x, cx, cx, x, rz, rz, op("measure", 0)], [0])], 1)
        report = Debugger(ir, [.25]).compare()
        self.assertTrue(report["matches"])
        _, _, rotations, first, second, nested = report["stages"]
        self.assertEqual(nested["changes"], [])
        self.assertEqual([p["instruction"] for p in rotations["changes"][0]["originals"]], [5, 6])
        self.assertEqual([[p["instruction"] for p in edit["originals"]] for edit in first["changes"]],
                         [[2, 3], [1, 4]])
        self.assertEqual([p["instruction"] for p in second["changes"][0]["originals"]], [0, 5, 6])
        self.assertEqual(second["trace"]["after"], report["stages"][-1]["hash"])

    def test_rounding(self):
        from llvqm.debug import difference
        from copy import deepcopy
        d = Debugger(flow(1, [block([op("h", 0), op("measure", 0)], [0])], 1), [.5])
        a = dict(result=d.result, events=d.events)
        b = deepcopy(a)
        b["events"][1].update(p1=math.nextafter(.5, 1), bit=True)
        mismatch = difference(a, b)
        self.assertTrue(mismatch["possibleRounding"])
        self.assertEqual(mismatch["fields"], ["bit"])
        b["events"][1].update(p1=1.0)
        self.assertFalse(difference(a, b)["possibleRounding"])

    def test_bad_label(self):
        ir = l.load(EX/"adaptive.llq")
        broken = qir.render(ir).replace("label %b4,", "label %missing,", 1)
        with self.assertRaisesRegex(Error, r"file.ll:\d+: missing QIR label %missing.*%b4"):
            qir.parse(broken, filename="file.ll")


class NativeComparison(unittest.TestCase):
    def test_jit_branches(self):
        ir = l.load(EX/"adaptive.llq")
        for draws, expected in CASES:
            report = Debugger(ir, draws).compare(passes=[], jit=True)
            self.assertTrue(report["matches"], report["first"])
            jit = report["stages"][0]["jit"]
            self.assertEqual(word(jit["result"]), expected)
            self.assertEqual([e["wire"] for e in jit["events"] if e["kind"] == "measure"],
                             [0, 1, 3] if expected == "000" else [0, 1, 2, 3])
            self.assertNotIn("events", l.run(ir, draws, jit=True))
        self.assertNotIn("llvqm_enter", qir.render(ir))

    def test_jit_reset_and_jump(self):
        ir = flow(1, [block([op("measure", 0)], [0]), block([op("x", 0), op("reset", 0)], test=-2)], 1)
        report = Debugger(ir, [.6, .3]).compare(passes=[], jit=True)
        self.assertTrue(report["matches"], report["first"])
        rows = report["stages"][0]["jit"]["events"]
        self.assertEqual([e["kind"] for e in rows], ["reset", "jump", "measure", "return"])
        self.assertEqual([e["draws"] for e in rows], [0, 1, 1, 2])

    def test_cli_replay(self):
        ir = l.load(EX/"adaptive.llq")
        with tempfile.TemporaryDirectory() as directory:
            samples = Path(directory)/"samples.txt"
            header = f'{ir["qubits"]} {qir.slots(ir)} {len(CASES)}\n'
            samples.write_text(header + "".join(f'{len(r)} {" ".join(map(str, r))}\n' for r, _ in CASES))
            args = ("run", EX/"adaptive.llq", "--samples-file", samples, "--json", "--jit")
            result = launch(*args)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual([word(json.loads(row)) for row in result.stdout.splitlines()],
                             [expected for _, expected in CASES])
            samples.write_text(header+"2 0.25\n")
            self.assertNotEqual(launch(*args).returncode, 0)

    def test_concrete_file_against_parametric_input(self):
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp)/"compare.ll"
            file.write_bytes(l.export(l.load(EX/"rotations.llq"), "ll", [["theta", "pi/3"]]))
            result = launch("debug", EX/"rotations.llq", "--samples", ".25", "--bind", "theta=pi/3",
                            "--passes", "", "--against", file, "--jit", "--json")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue(json.loads(result.stdout)["comparison"]["matches"])

    def test_cli_diff(self):
        result = launch("debug", EX/"rotations.llq", "--bind", "theta=pi/3",
                        "--samples", ".5", "--diff", "--jit", "--json")
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout)["comparison"]
        self.assertTrue(report["matches"])
        self.assertTrue(all("jit" in row for row in report["stages"]))
        self.assertEqual([p["line"] for p in report["stages"][-1]["changes"][0]["originals"]], [6, 7])


def reduction_flow():
    return flow(2, [block([op("h", 1), op("x", 0), op("measure", 0, slot=2)], [2]),
                    block([op("h", 1)], [-1]), block([op("measure", 1)], test=0, one=1, zero=0)], 1)


class Reduction(unittest.TestCase):
    def test_structure(self):
        from llvqm.reduce import _candidates, _size
        ir = reduction_flow()
        original = json.dumps(ir)
        candidates = list(_candidates(ir))
        self.assertTrue(any(_size(c)[1] == 0 for c in candidates))
        for graph in candidates:
            self.assertEqual(graph, l.kernel(graph))
            self.assertLess(_size(graph), _size(ir))
        self.assertEqual(json.dumps(ir), original)

    def test_reject_other_failures(self):
        from llvqm.reduce import _minimize
        ir = flow(2, [block([op("x", 0), op("h", 1), op("y", 1),
                             op("x", 1), op("measure", 0)], [0])], 1)
        cases = iter([dict(slot=0), Error("invalid draw 1"), Error("uninitialized result"),
                      dict(slot=1), None, Error("incompatible target"), None, None])

        def test(candidate):
            v = next(cases, None)
            if isinstance(v, Error):
                raise v
            return "qir", candidate, v

        _, best, _, attempts, stop = _minimize(ir, test, 128)
        self.assertEqual(best, ir)
        self.assertEqual(stop, "exhausted")
        self.assertEqual({row["verdict"] for row in attempts},
                         {"reproduced", "absent", "invalid", "different"})
        with self.assertRaisesRegex(Error, "does not reproduce"):
            _minimize(ir, lambda c: ("", c, None), 4)

    def test_budget(self):
        for limit in (True, -1, 0, 129):
            with self.assertRaises(Error):
                l.reduce_circuit(reduction_flow(), max_trials=limit)


class NativeReduction(unittest.TestCase):
    def test_ux_and_artifacts(self):
        from test_ux import ux
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            original = l.export(ux.reduction_case(), "ll")
            source = root/"reduce.ll"
            source.write_bytes(original)
            product = root/"forte.json"
            product.write_bytes(b"preserve me")
            result = launch("reduce", source, "--mode", "ux", "-o", root, "--json")
            self.assertEqual(result.returncode, 0, result.stderr)
            data = json.loads(result.stdout)
            self.assertTrue(data["diagnosticOnly"])
            self.assertEqual((data["original"][0], data["final"][0]), (5, 2))
            self.assertLessEqual(data["trials"], ux.TRIALS)
            folder = Path(data["directory"])
            self.assertEqual(data["trials"], (folder/"trials.counter").stat().st_size)
            self.assertTrue(ux.grade("reduce", folder/"reduced.ll"))
            self.assertEqual(launch(*data["replay"][1:]).returncode, 0)
            self.assertEqual(source.read_bytes(), original)
            self.assertEqual(product.read_bytes(), b"preserve me")
            (folder/"reduced.ll").write_bytes(original)
            with self.assertRaisesRegex(Error, "changed investigation"):
                l.reproduce(folder/"investigation.json")

    def test_branch(self):
        with tempfile.TemporaryDirectory() as tmp:
            opts = dict(mode="omit", gate="x", wire=0, samples=[.25, .25], output_dir=tmp)
            data = l.reduce_circuit(reduction_flow(), **opts)
            self.assertEqual(data["final"], [3, 0, 1])
            self.assertIn("different", [a["verdict"] for a in data["attempts"]])
            self.assertEqual(data["signature"]["expected"]["event"]["draws"], 1)
            self.assertTrue(l.reproduce(data["replay"][2])["reproduced"])
            manifest = Path(data["replay"][2])
            data["signature"]["expected"]["event"]["slot"] = 0
            manifest.write_text(json.dumps(data))
            with self.assertRaisesRegex(Error, "no longer reproduced"):
                l.reproduce(manifest)
            stop = l.reduce_circuit(reduction_flow(), max_trials=1, **opts)
            self.assertEqual((stop["trials"], stop["stop"], stop["reduced"]), (1, "budget", False))
            self.assertNotEqual(stop["directory"], data["directory"])

    def test_folded_jump_is_not_a_reduction(self):
        ir = flow(2, [block([op("measure", 0), op("measure", 1, slot=1)], [0,1]),
                      block([op("x", 0), op("h", 1)], test=-2)], 2)
        with tempfile.TemporaryDirectory() as tmp:
            data = l.reduce_circuit(ir, mode="omit", gate="x", wire=0, samples=[.5,.5],
                                    max_trials=1, output_dir=tmp)
            self.assertEqual(data["original"], data["final"])
            self.assertFalse(data["reduced"])

    def test_minimal_and_missing_draw(self):
        ir = flow(1, [block([op("x", 0), op("measure", 0)], [0])], 1)
        with tempfile.TemporaryDirectory() as tmp:
            opts = dict(mode="omit", gate="x", wire=0, output_dir=tmp)
            minimal = l.reduce_circuit(ir, samples=[.25], **opts)
            self.assertFalse(minimal["reduced"])
            self.assertEqual(minimal["stop"], "exhausted")
            with self.assertRaisesRegex(Error, "missing replay sample"):
                l.reduce_circuit(ir, samples=[], **opts)
            with self.assertRaisesRegex(Error, "does not reproduce"):
                l.reduce_circuit(ir, samples=[.25], mode="passes", output_dir=tmp)
            with self.assertRaisesRegex(Error, "does not reproduce"):
                l.reduce_circuit(ir, samples=[.25], mode="jit", output_dir=tmp)
