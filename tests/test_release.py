"""End-to-end checks requiring the proof audit, all adapters and native LLVM."""
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import llvqm
from llvqm import h2, ionq, kingston, qir, search
from llvqm.artifacts import verify
from llvqm.core import PASSES, ROOT, block, digest, flow, instruction as op
from llvqm.profiles import DEVICES, PINS
from llvqm.native import PROJECTIVE
from test_build import EX, launch
from test_report import check_artifact, model

FILES = ["kingston.qasm", "forte.json", "h2.bc"]


class SuiteCoverage(unittest.TestCase):
    def test_every_test_is_in_check_sh(self):
        # Only the combined job has all the adapters needed for discovery.
        from test_package import suite_runs

        def ids(tests):
            for test in tests:
                if isinstance(test, unittest.TestSuite):
                    yield from ids(test)
                else:
                    yield test.id()

        loader = unittest.TestLoader()
        discovered = set(ids(loader.discover(str(ROOT/"tests"), pattern="*.py")))
        names = [name for run in suite_runs("all") for name in run[3:]]
        selected = set(ids(loader.loadTestsFromNames(names)))
        self.assertFalse(loader.errors, loader.errors)
        self.assertFalse(discovered - selected,
                         "missing from ci/check.sh\n" + "\n".join(sorted(discovered - selected)))


class Integration(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        if "LLVQM_AUDIT_OUTPUT" in os.environ:
            path = Path(os.environ["LLVQM_AUDIT_OUTPUT"])
        else:
            path = cls.root/"audit.json"
            subprocess.run(["lake", "build"], cwd=ROOT/"proofs", check=True)
            subprocess.run(["lake", "env", "lean", "Audit.lean"], cwd=ROOT/"proofs", check=True,
                           env=dict(os.environ, LLVQM_AUDIT_OUTPUT=str(path)))
        cls.audit = json.loads(path.read_text())

    def build(self, name, samples, status, files):
        page = self.root/(name+".html")
        command = launch("build", EX/(name+".llq"), "--target", "all", "--budget", "2",
                         "--samples", samples, "--jit", "--report", page, "-o", self.root, "--json")
        self.assertEqual(command.returncode, status, command.stderr+command.stdout[:200])
        saved = json.loads(command.stdout)
        view = model(page.read_text())
        self.assertEqual((saved["status"], saved["files"]), (status, files))
        folder = Path(saved["directory"])
        self.assertCountEqual([p.name for p in folder.iterdir()], files)
        self.assertEqual(saved["input"]["hash"], digest(saved["input"]["ir"]))
        self.assertTrue(saved["execution"]["matches"])
        for field in ("files", "status", "verdict", "targets", "optimization", "diagnostics"):
            self.assertEqual(saved[field], view[field])
        for name in DEVICES:
            item = saved["devices"][name]
            self.assertEqual(item["profileHash"], PINS[name])
            for field in ("status", "verdict", "diagnostics", "search", "revision"):
                self.assertEqual(item[field], view["devices"][name][field])
            if item["status"]:
                self.assertNotIn("artifact", item)
                continue
            check_artifact(self, view["devices"][name]["artifact"], item["artifact"])
            report = item["search"]
            self.assertEqual(report["objective"], "two-qubit")
            winner = report["candidates"][report["selected"]]
            self.assertEqual(winner["rank"], 1)
            fields = winner["evidence"]["fields"]
            self.assertEqual(fields["source"], saved["input"]["hash"])
            self.assertEqual(fields["profile"], PINS[name])
            self.assertEqual(fields["proposal"], digest(winner["plan"]))
            self.assertEqual(item["transformation"]["theorem"], self.audit["pipeline"])
            self.assertEqual(winner["theorem"], self.audit["pipeline"])
            self.assertEqual(fields["transformation"], digest(item["transformation"]))
            self.assertEqual(fields["readback"], item["artifact"]["readbackHash"])
            path = folder/item["artifact"]["file"]
            self.assertEqual(fields["artifact"], hashlib.sha256(path.read_bytes()).hexdigest())
            self.assertTrue(all(v == "checked" for v in winner["checks"].values()))
        self.assertEqual(llvqm.recheck_build(saved), dict(status=status, files=files, rechecked=len(files)))
        manifest = folder.with_suffix(".json")
        manifest.write_text(command.stdout)
        proc = launch("verify-build", manifest, "--json")
        self.assertEqual(proc.returncode, status)
        self.assertEqual(json.loads(proc.stdout)["files"], files)
        return saved, folder

    def test_projective_files(self):
        page = self.root/"projective.html"
        manifest = self.root/"projective.json"
        for n in (1, 4, 8):
            payload = ",".join(["false"] * n)
            command = launch("build", EX/"phase-family.llq", "--target", "all", "--budget", "1",
                             "--entry", f"measured {n} #v[{payload}] with stage 3 {n}",
                             "--global-phase", "projective", "--json", "--report", page, "-o", self.root)
            self.assertEqual(command.returncode, 0, command.stderr+command.stdout[:240])
            manifest.write_text(command.stdout)
            saved = json.loads(command.stdout)
            self.assertEqual(saved["files"], ["kingston.projective.qasm", "forte.projective.json",
                                              "h2.projective.bc"])
            view = model(page.read_text())
            self.assertEqual(view["globalPhase"], "projective")
            for key in DEVICES:
                item = saved["devices"][key]
                trial = item["search"]["candidates"][0]
                self.assertEqual(trial["equivalence"]["residual"], dict(zeta8Exponent=n, nativeAngle="0"))
                self.assertEqual(trial["theorem"], self.audit["projectivePipeline"])
                self.assertEqual(trial["metrics"]["gates"], 0)
                self.assertEqual(trial["metrics"]["measurements"], n)
                self.assertEqual(view["devices"][key]["search"], item["search"])
                self.assertEqual(trial["evidence"]["fields"]["artifact"], item["artifact"]["sha256"])
            proc = launch("verify-build", manifest, "--json")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(json.loads(proc.stdout)["rechecked"], 3)
        changed = deepcopy(saved)
        changed["devices"]["kingston"]["transformation"]["program"]["flow"]["blocks"][0]["output"].reverse()
        with self.assertRaises(llvqm.Error):
            llvqm.recheck_build(changed)
        saved["globalPhase"] = "exact"
        manifest.write_text(json.dumps(saved))
        self.assertNotEqual(launch("verify-build", manifest).returncode, 0)

    def test_folded_device_identity(self):
        gates = [op("h", 0), op("p", 0, angles=["0"]), op("h", 0),
                 op("cp", 0, 1, angles=["pi/4"]), op("cp", 0, 1, angles=["-pi/4"])]
        ir = flow(2, [block(gates + [op("measure", 0), op("measure", 1, slot=1)], [0,1])], 2)
        saved = llvqm.build(ir, budget=1, output_dir=self.root)
        self.assertEqual(llvqm.recheck_build(saved)["rechecked"], 3)
        self.assertEqual(saved["optimization"]["before"]["gates"], 5)
        self.assertEqual(saved["optimization"]["after"]["gates"], 0)
        for device in DEVICES:
            trial = saved["devices"][device]["search"]["candidates"][0]
            self.assertEqual(trial["metrics"]["two_qubit"], 0)
            self.assertEqual(trial["metrics"]["measurements"], 2)

    def test_phase_comparison(self):
        circuit = llvqm.load(EX/"phase-cost.llq")
        self.assertEqual(circuit["qubits"], 4)
        for mode in ("exact", "projective"):
            saved = llvqm.build(circuit, budget=1, output_dir=self.root, global_phase=mode)
            self.assertEqual(llvqm.recheck_build(saved)["rechecked"], 3)
            costs = {}
            for key in DEVICES:
                trial = saved["devices"][key]["search"]["candidates"][0]
                costs[key] = (trial["phase"]["gates"], trial["metrics"]["two_qubit"])
                self.assertEqual(trial["equivalence"]["effective"], mode)
            self.assertEqual(costs, dict(kingston=(505, 88), forte=(231, 28), h2=(0, 8))
                             if mode == "exact" else dict(kingston=(0, 18), forte=(0, 6), h2=(0, 8)))

    def test_audit_rejects_unregistered_local_library(self):
        proofs = ROOT/"proofs"
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            marker = folder/"ExtraLibrary.lean"
            marker.write_text("def extraLibraryValue : Nat := 1\n")
            toolchain = (ROOT/"lean-toolchain").read_text().strip()
            subprocess.run(["lean", "-o", "ExtraLibrary.olean", marker.name], cwd=folder,
                           env=dict(os.environ, ELAN_TOOLCHAIN=toolchain), check=True)
            from test_audit import audit_source
            source = audit_source("ExtraLibrary")
            env = dict(os.environ, LLVQM_AUDIT_OUTPUT=str(folder/"audit.json"),
                       LEAN_PATH=os.pathsep.join([tmp, os.environ.get("LEAN_PATH", "")]))
            check = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=proofs, env=env,
                                   input=source, capture_output=True, text=True)
            self.assertNotEqual(check.returncode, 0)
            self.assertIn("ExtraLibrary is outside the replay roots", check.stdout + check.stderr)
            self.assertFalse((folder/"audit.json").exists())

    def test_audit_registry(self):
        self.assertEqual(self.audit["schema"], "llvqm.audit/1")
        modules = set(self.audit["projectModules"])
        self.assertTrue({"Checker", "LLVQM.Control.Device", "LLVQM.Request"} <= modules)
        for module in re.findall(r"^import (LLVQM[.\w]*)", (ROOT/"Checker.lean").read_text(), re.M):
            self.assertIn(module, modules)
        self.assertEqual(self.audit["pipeline"], search.THEOREM)
        self.assertEqual(self.audit["projectivePipeline"], PROJECTIVE)
        self.assertNotEqual(search.THEOREM, PROJECTIVE)
        self.assertIn(PROJECTIVE, self.audit["results"])
        self.assertEqual(self.audit["passes"], list(PASSES))
        self.assertEqual(set(self.audit["allowedAxioms"]), {"propext", "Classical.choice", "Quot.sound"})
        self.assertEqual(self.audit["kernelReplay"], "Lean.Kernel.Environment.replay")
        pinned = json.loads((ROOT/"proofs"/"statements.json").read_text())
        self.assertEqual(self.audit["results"], [name for name, _ in pinned])
        self.assertEqual(self.audit["statementHashes"], dict(pinned))
        self.assertEqual(len(pinned), len(dict(pinned)))
        definitions = json.loads((ROOT/"proofs"/"definitions.json").read_text())
        self.assertEqual(self.audit["definitionHashes"], dict(definitions))
        self.assertEqual(len(definitions), len(dict(definitions)))
        configuration = json.loads((ROOT/"proofs"/"configuration.json").read_text())
        self.assertEqual(self.audit["configurationHashes"], dict(configuration))
        self.assertEqual(set(dict(configuration)), {"lake-manifest.json", "lakefile.toml", "lean-toolchain"})
        for name in ("Target.Check.Published", "Target.Check.executeProgram", "Target.Check.emittedBlocks",
                     "Target.Native.dataFlow", "Target.Native.readWalk", "Routing.Transport.Matches",
                     "Target.Phase.allocate", "Checked.optimize",
                     "Target.H2.File.Last.ctorIdx._impl", "Control.Ty.ctorIdx._impl"):
            self.assertRegex(self.audit["definitionHashes"]["LLVQM."+name], r"^[0-9a-f]{64}$")
        self.assertIn(search.THEOREM, self.audit["results"])
        for _, digest in pinned:
            self.assertRegex(digest, r"^[0-9a-f]{64}$")

    def test_statement_pin_rejects_drift(self):
        # Use a separate two-statement inventory to exercise the same check
        # as the Lean driver without updating the tracked baseline.
        import importlib.util
        spec = importlib.util.spec_from_file_location("pins", ROOT/"proofs"/"statement_hashes.py")
        pins = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(pins)
        actual = [[search.THEOREM, "premise → result"], ["second", "other"]]
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            with self.assertRaisesRegex(ValueError, "statements changed"):
                pins.check(actual, root)
            baseline = (root/".lake"/"statements.actual.json").read_bytes()
            (root/"statements.json").write_bytes(baseline)
            self.assertEqual(list(pins.check(actual, root)), [search.THEOREM, "second"])
            for altered in (actual[:1], actual[::-1], actual + actual,
                            [[search.THEOREM, "premise → True"], actual[1]],
                            [[search.THEOREM, "False → premise → result"], actual[1]]):
                with self.assertRaises(ValueError):
                    pins.check(altered, root)
                self.assertEqual((root/"statements.json").read_bytes(), baseline)

            name = "LLVQM.Target.Check.Published"
            terms = [[name, "Prop := predicate"], ["dep", "Nat := 1"]]
            with self.assertRaisesRegex(ValueError, "definitions changed"):
                pins.check(terms, root, "definitions")
            path = root/"definitions.json"
            original = (root/".lake"/"definitions.actual.json").read_bytes()
            path.write_bytes(original)
            self.assertEqual(len(pins.check(terms[::-1], root, "definitions")), 2)
            for change in ([[name, "Prop := True"], terms[1]], terms[1:], terms + [["new", "Nat"]]):
                with self.assertRaisesRegex(ValueError, "definitions changed"):
                    pins.check(change, root, "definitions")
                self.assertEqual(path.read_bytes(), original)
                self.assertEqual((root/"statements.json").read_bytes(), baseline)

    def test_bell_and_physical_mutations(self):
        saved, folder = self.build("bell", ".25,.25", 0, FILES)
        self.assertEqual(saved["execution"]["original"]["bits"], [True, True])
        # Valid syntax with changed wiring or angle must fail independent readback.
        qasm = (folder/FILES[0]).read_bytes()
        altered = re.sub(rb"sx \$(\d+);", lambda m: b"sx $1;" if m[1] == b"0" else b"sx $0;", qasm, count=1)
        self.assertNotEqual(altered, qasm)
        tape = json.loads((folder/FILES[1]).read_bytes())
        pulse = next(op for op in tape["circuit"] if "phase" in op)
        pulse["phase"] = .25 if pulse["phase"] != .25 else .5
        for name, data in [("kingston", altered), ("forte", json.dumps(tape).encode())]:
            item = saved["devices"][name]
            with self.subTest(name=name), self.assertRaises(llvqm.Error):
                verify(item["transformation"]["program"], search.CODECS[name], data)
        old = {p: p.read_bytes() for p in folder.iterdir()}
        second = llvqm.build(EX/"adaptive.llq", output_dir=self.root, budget=1)
        self.assertEqual(second["files"], ["h2.bc"])
        self.assertNotEqual(second["directory"], saved["directory"])
        self.assertEqual({p: p.read_bytes() for p in folder.iterdir()}, old)

    def test_asymmetric(self):
        saved, folder = self.build("order", ".25,.25", 0, FILES)
        self.assertEqual(saved["execution"]["jit"]["bits"], [True, False])
        expected = [op("x", 0), op("measure", 0), op("measure", 1, slot=1)]
        self.assertEqual(kingston.read((folder/FILES[0]).read_bytes())["body"], expected)
        self.assertEqual(h2.read((folder/FILES[2]).read_bytes())["blocks"], [block(expected, [0, 1])])
        item = saved["devices"]["forte"]
        full = folder/FILES[1]
        self.assertEqual(ionq.read(full.read_bytes())["pulses"][0]["wires"], [0])
        outcome = ionq.decode(item["transformation"]["program"], full, item["artifact"], "10",
                              encoding="wire-order")
        self.assertEqual(outcome, "10")

    def test_branch_tamper(self):
        saved, folder = self.build("adaptive", ".25,.75,.25,.75", 1, ["h2.bc"])
        self.assertEqual(saved["execution"]["original"]["bits"], [True]*3)
        text = qir.disassemble((folder/"h2.bc").read_bytes())
        changed = re.sub(r"(br i1 %\w+, label %)(\w+)(, label %)(\w+)",
                         r"\g<1>\g<4>\g<3>\g<2>", text, count=1)
        self.assertNotEqual(text, changed)
        payload = qir.assemble(changed)
        item = saved["devices"]["h2"]
        with self.assertRaises(llvqm.Error):
            verify(item["transformation"]["program"], h2.CODEC, payload)

    def test_reject_missing_proof(self):
        ir = flow(1, [block([op("x", 0), op("measure", 0)], [0])], 1)
        original = search.lower
        for field in ("theorem", "hints", "parts", "constraints", "terminal"):
            def drop(*args, **kwargs):
                result = original(*args, **kwargs)
                result.pop(field)
                return result

            with self.subTest(field=field), patch("llvqm.search.lower", drop):
                saved = llvqm.build(ir, output_dir=self.root, targets="forte", budget=1)
                self.assertEqual(saved["status"], 3)
                self.assertEqual(saved["files"], [])
                self.assertIsNone(saved["directory"])
        good = llvqm.build(ir, output_dir=self.root, targets="forte", budget=1)
        for key in ("theorem", "allocation", "trace", "parts", "hints", "terminal"):
            bad = deepcopy(good)
            bad["devices"]["forte"]["transformation"].pop(key)
            with self.subTest(field=key), self.assertRaises(llvqm.Error):
                llvqm.recheck_build(bad)
        item = good["devices"]["forte"]
        candidate = item["search"]["candidates"][0]
        candidate["theorem"] = "unregistered"
        self.assertFalse(search.rank([candidate]))
        with self.assertRaises(llvqm.Error):
            llvqm.recheck_build(good)

    def test_phase_conditions(self):
        ir = flow(1, [block([op("u3", 0, angles=["pi/2", "0", "0"]), op("measure", 0)], [0])], 1)
        result = llvqm.build(ir, targets="forte", output_dir=self.root, budget=2)
        candidate = result["devices"]["forte"]["transformation"]
        self.assertEqual(candidate["allocation"]["wire"], 1)
        self.assertEqual(candidate["program"]["ancilla"], 1)
        self.assertEqual(llvqm.recheck_build(result)["files"], ["forte.json"])
        bad = dict(search.profile("forte"), initial_zero=False)
        with self.assertRaises(llvqm.Error):
            search.lower(ir, bad)
        candidate["program"]["ancilla"] = 0
        with self.assertRaises(llvqm.Error):
            llvqm.recheck_build(result)

    def test_exit_codes(self):
        wide = flow(157, [block([])], 0)
        full = flow(36, [block([op("gphase", angles=["pi/3"])])], 0)
        unknown = flow(9, [block([op("gphase", angles=["pi/256"])])], 0)
        for ir, target, status, code in [(wide, "all", 1, "capacity"),
                                         (full, "forte", 1, "phase-capacity"),
                                         (unknown, "forte", 3, "phase-unverified")]:
            source = self.root/"test.llqir"
            source.write_bytes(llvqm.export(ir, "llqir"))
            page = self.root/"unavailable.html"
            proc = launch("build", source, "--target", target, "--budget", "1", "--json",
                          "-o", self.root, "--report", page)
            result = json.loads(proc.stdout)
            self.assertEqual(proc.returncode, status)
            self.assertEqual((result["files"], result["status"]), ([], status))
            self.assertEqual(model(page.read_text())["status"], status)
            self.assertIsNone(result["directory"])
            for v in result["devices"].values():
                self.assertEqual(v["diagnostics"][0]["code"], code)
