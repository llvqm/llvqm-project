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

    def test_origins(self):
        x, cx = op("x", 0), op("cx", 0, 1)
        rz = op("rz", 0, angles=["pi/5"])
        ir = flow(2, [block([rz, x, cx, cx, x, rz, rz, op("measure", 0)], [0])], 1)
        report = Debugger(ir, [.25]).compare()
        self.assertTrue(report["matches"])
        _, first, second = report["stages"]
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

    def test_cli_diff(self):
        result = launch("debug", EX/"rotations.llq", "--bind", "theta=pi/3",
                        "--samples", ".5", "--diff", "--jit", "--json")
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout)["comparison"]
        self.assertTrue(report["matches"])
        self.assertTrue(all("jit" in row for row in report["stages"]))
        self.assertEqual([p["line"] for p in report["stages"][-1]["changes"][0]["originals"]], [6, 7])
