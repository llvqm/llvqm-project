from copy import deepcopy
from itertools import product
import hashlib
import json
import os
import sys
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import llvqm
from llvqm.core import ROOT, ToolUnavailable, block, flow, instruction as op
from llvqm.profiles import DEVICES, UnknownCapability

CLI = ROOT/"bin/llvqm"
EX = ROOT/"examples"


def launch(*args):
    return subprocess.run([CLI, *args], capture_output=True, text=True)


def stable(result):
    return {k: v for k, v in result.items() if k not in ("performance", "directory")}


class Batch(unittest.TestCase):
    def test_all_27_outcomes(self):
        ir = flow(1, [block([op("x", 0)])], 0)
        with tempfile.TemporaryDirectory() as tmp:
            for states in product((0, 1, 3), repeat=3):
                labels = dict(zip(DEVICES, states))
                order = []

                def outcome(_, name, store, *args):
                    order.append(name)
                    if labels[name] == 1:
                        raise RuntimeError("adapter failed")
                    if labels[name] == 3:
                        raise UnknownCapability("unknown device information")
                    (store.root/name).write_text("checked")
                    return dict(status=0, artifact=dict(file=name))

                with self.subTest(states=states), patch("llvqm.build._device", outcome):
                    report = llvqm.build(ir, output_dir=tmp, budget=1)
                    self.assertEqual(order, list(DEVICES))
                    self.assertEqual([v["status"] for v in report["devices"].values()], list(states))
                    self.assertEqual(report["status"], 1 if 1 in states else max(states))
                    successes = [k for k in DEVICES if labels[k] == 0]
                    self.assertEqual(report["files"], successes)
                    if successes:
                        self.assertCountEqual([p.name for p in Path(report["directory"]).iterdir()], successes)
                    else:
                        self.assertIsNone(report["directory"])

    def test_manifest_versions(self):
        from llvqm.report import report_data
        fixture = ROOT/"tests/fixtures/v0.1.0"
        saved = json.loads((fixture/"manifest.json").read_bytes())
        self.assertEqual(hashlib.sha256((fixture/"forte.json").read_bytes()).hexdigest(),
                         saved["devices"]["forte"]["artifact"]["sha256"])
        self.assertNotIn("globalPhase", report_data(saved))
        with self.assertRaisesRegex(llvqm.Error, "v0.1.0 verify-build"):
            llvqm.recheck_build(saved, fixture)
        with tempfile.TemporaryDirectory() as tmp:
            current = llvqm.build(saved["input"]["ir"], targets="forte", budget=1, output_dir=tmp)
            self.assertEqual(current["schema"], "llvqm.build/4")
            self.assertEqual(llvqm.recheck_build(current)["rechecked"], 1)
            with self.assertRaisesRegex(llvqm.Error, "schema"):
                llvqm.recheck_build(dict(current, schema="llvqm.build/5"))
            del current["globalPhase"]
            with self.assertRaisesRegex(llvqm.Error, "globalPhase"):
                llvqm.recheck_build(current)

    def test_untouched_v0_1_1_manifest(self):
        # Written by the released v0.1.1. Its phase wire has a pulse pair in
        # the second segment, whose phase debt is zero.
        fixture = ROOT/"tests/fixtures/v0.1.1/zero-debt"
        saved = json.loads((fixture/"manifest.json").read_bytes())
        self.assertEqual(saved["schema"], "llvqm.build/1")
        self.assertEqual(saved["devices"]["forte"]["transformation"]["phase"]["corrected"], 2)
        self.assertEqual(llvqm.recheck_build(saved, fixture)["rechecked"], 1)
        changed = deepcopy(saved)
        changed["devices"]["forte"]["search"]["candidates"][0]["phase"]["corrected"] = 1
        with self.assertRaisesRegex(llvqm.Error, "corrected"):
            llvqm.recheck_build(changed, fixture)
        with tempfile.TemporaryDirectory() as tmp:
            again = llvqm.build(saved["input"]["ir"], targets="forte", budget=1, output_dir=tmp)
            self.assertEqual(again["devices"]["forte"]["transformation"]["phase"]["corrected"], 1)

    def test_losing_costs_are_rebuilt(self):
        ops = [op("h", q) for q in range(5)] + [op("cp", 0, 1, angles=["pi/4"])]
        ir = flow(5, [block(ops + [op("measure", q, slot=q) for q in range(5)], list(range(5)))], 5)
        with tempfile.TemporaryDirectory() as tmp:
            good, plain = (llvqm.build(ir, targets="forte", budget=b, output_dir=tmp) for b in (2, 1))
        # Select the genuine artifact with 54 two-qubit gates by raising the
        # recorded cost of the better candidate.
        new, old = good["devices"]["forte"], plain["devices"]["forte"]
        rows = new["search"]["candidates"]
        self.assertEqual([r["metrics"]["path_two_qubit_max"] for r in rows], [53, 1])
        rows[1]["metrics"]["path_two_qubit_max"] = 60
        rows[1]["rank"] = 2
        rows[0] = dict(old["search"]["candidates"][0], rank=1)
        new["search"]["selected"] = 0
        new["transformation"], new["artifact"] = old["transformation"], old["artifact"]
        good["files"], good["directory"] = plain["files"], plain["directory"]
        with self.assertRaisesRegex(llvqm.Error, r"candidate #1: .*path_two_qubit_max"):
            llvqm.recheck_build(good)

    def test_skipped_spare_wire(self):
        from llvqm.build import describe
        ops = [op("h", q) for q in range(5)] + [op("cp", 0, 1, angles=["pi/4"]), op("h", 0), op("h", 1)]
        reads = [op("measure", q, slot=q) for q in range(5)]
        ir = flow(5, [block(ops + reads, list(range(5)))], 5)
        zero = flow(5, [block([op("h", q) for q in range(5)] + reads, list(range(5)))], 5)
        full = flow(36, [block(ops + reads, list(range(5)))], 5)
        skipped = [dict(variant="phaseSpare", reason="budget", budget=2)]
        cases = [(ir, dict(budget=1), skipped), (ir, dict(budget=2), []), (ir, dict(budget=3), []),
                 (zero, dict(budget=1), []), (full, dict(budget=1), []),
                 (ir, dict(budget=1, global_phase="projective"), [])]
        with tempfile.TemporaryDirectory() as tmp:
            for case, options, expected in cases:
                with self.subTest(qubits=case["qubits"], **options):
                    result = llvqm.build(case, targets="forte", output_dir=tmp, **options)
                    search = result["devices"]["forte"]["search"]
                    self.assertEqual(search["notTried"], expected)
                    self.assertEqual("--budget 2 includes it" in describe(result), bool(expected))
                    self.assertEqual(result["diagnostics"] if not result["status"] else [], [])
                    if not result["status"]:
                        self.assertEqual(llvqm.recheck_build(result)["rechecked"], 1)
                    if expected:
                        self.assertEqual(result["status"], 0)
                        search["notTried"] = []
                        with self.assertRaisesRegex(llvqm.Error, "notTried"):
                            llvqm.recheck_build(result)

    def test_cli_api_and_recheck(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = EX/"rotations.llq"
            api = llvqm.build(path, targets="forte", output_dir=tmp, budget=1,
                              bindings={"theta": "pi/3"}, samples=[.25])
            proc = launch("build", path, "-o", tmp, "--budget", "1", "--bind", "theta=pi/3",
                          "--target", "forte", "--samples", ".25", "--json")
            self.assertEqual(proc.returncode, 0, proc.stderr+proc.stdout[:300])
            report = json.loads(proc.stdout)
            self.assertEqual(stable(api), stable(report))
            self.assertTrue(report["execution"]["matches"])
            self.assertEqual(report["optimization"]["before"]["gates"], 4)
            self.assertEqual(report["optimization"]["after"]["gates"], 3)
            self.assertEqual(report["files"], ["forte.json"])
            self.assertNotEqual(report["directory"], api["directory"])
            original = Path(api["directory"])/"forte.json"
            manifest = Path(tmp)/"checked.json"
            manifest.write_text(json.dumps(api))
            checked = launch("verify-build", manifest, "--json")
            self.assertEqual(checked.returncode, 0, checked.stderr)
            self.assertEqual(json.loads(checked.stdout)["rechecked"], 1)
            original.write_bytes(b"{}")
            rejected = launch("verify-build", manifest, "--json")
            self.assertEqual(rejected.returncode, 1)
            self.assertIn("stale", json.loads(rejected.stdout)["error"])
            self.assertEqual(llvqm.recheck_build(report)["rechecked"], 1)

    def test_recheck_rejects_oversize_before_layout(self):
        from llvqm.build import _optimize
        from llvqm.core import digest, kernel
        from llvqm.profiles import profile
        with tempfile.TemporaryDirectory() as tmp:
            ir = flow(1, [block([op("x", 0)])], 0)
            result = llvqm.build(ir, targets="forte", output_dir=tmp, budget=1)
            ir["qubits"] = profile("forte")["qubits"] + 1
            ir = kernel(ir)
            result["input"].update(ir=ir, hash=digest(ir))
            result["optimization"] = _optimize(ir, None)[0]
            with patch("llvqm.build.proposals", side_effect=AssertionError("unexpected layout")):
                with self.assertRaisesRegex(llvqm.Error, "inconsistent build manifest: .*capacity"):
                    llvqm.recheck_build(result)

    def test_changed_evidence(self):
        with tempfile.TemporaryDirectory() as tmp:
            ir = flow(1, [block([op("x", 0), op("measure", 0)], [0])], 1)
            original = llvqm.build(ir, targets=["forte"], output_dir=tmp, budget=1)
            for key in ("source", "proof", "profile", "allocation", "trace", "plan", "files"):
                doc = deepcopy(original)
                target = doc["devices"]["forte"]
                if key == "source":
                    doc["input"]["ir"]["blocks"][0]["ops"][0]["name"] = "h"
                elif key == "profile":
                    target["revision"] += "-old"
                elif key == "allocation":
                    target["transformation"]["program"]["ancilla"] = 1
                elif key == "trace":
                    target["transformation"]["trace"] = []
                elif key == "proof":
                    target["search"]["candidates"][0]["checks"]["proof"] = "unknown"
                elif key == "plan":
                    target["search"]["candidates"][0]["plan"]["retain"] = True
                else:
                    doc["files"].append("old.json")
                with self.subTest(key=key), self.assertRaises(llvqm.Error):
                    llvqm.recheck_build(doc)

    def test_symlink_and_missing_lean(self):
        with tempfile.TemporaryDirectory() as tmp:
            alias = Path(tmp)/"alias"
            alias.symlink_to(CLI)
            launcher = Path(tmp)/"llvqm"
            launcher.symlink_to(alias.name)
            env = dict(os.environ, PATH="/usr/bin:/bin", LLVQM_PYTHON=sys.executable)
            run = subprocess.run([launcher, "--version"], env=env, capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertIn(llvqm.__version__, run.stdout)
            with patch("llvqm.core.shutil.which", return_value=None):
                with self.assertRaisesRegex(ToolUnavailable, r"Lean 4\.36\.0 on PATH.*llqir"):
                    llvqm.compile_source("llq 1\n#run x")

    def test_tool_lookup(self):
        from llvqm import qir
        with tempfile.TemporaryDirectory() as tmp:
            lean, llvm = Path(tmp)/"lean-bin", Path(tmp)/"llvm-bin"
            for folder in (lean, llvm):
                folder.mkdir()
                for name in (("lean", "leanc", "clang") if folder == lean else ("clang",)):
                    (folder/name).touch(mode=0o755)
            with patch.dict(os.environ, LLVM_BIN=""), patch.object(qir, "_llvm_dirs", return_value=[lean, llvm]):
                self.assertEqual(qir.llvm("clang"), str(llvm/"clang"))
            with patch.dict(os.environ, LLVM_BIN=str(llvm)):
                with self.assertRaisesRegex(ToolUnavailable, "lli"):
                    qir.llvm("lli")

    def test_local_width_and_device_width(self):
        with tempfile.TemporaryDirectory() as tmp:
            case = flow(21, [block([op("measure", 0)], [0])], 1)
            report = llvqm.build(case, output_dir=tmp, targets="forte", budget=1, simulate=True)
            self.assertEqual((report["status"], report["files"]), (3, ["forte.json"]))
            self.assertEqual(report["diagnostics"][0]["code"], "simulation-limit")
            self.assertEqual(llvqm.recheck_build(report)["status"], 3)
            case["qubits"] = 37
            failure = llvqm.build(case, output_dir=tmp, targets="forte", budget=1, simulate=True)
            self.assertEqual(failure["status"], 1)
            self.assertIsNone(failure["directory"])
            self.assertEqual(len(list(Path(tmp).glob("run-*"))), 1)

    def test_export_phase_diagnostic(self):
        help_text = launch("export", "--help").stdout
        self.assertNotIn("projective", help_text)
        ir = flow(1, [block([op("measure", 0)], [0])], 1)
        with self.assertRaisesRegex(llvqm.Error, "build --global-phase projective"):
            llvqm.export(ir, "qasm", global_phase="projective")
        with tempfile.TemporaryDirectory() as tmp:
            dst = Path(tmp)/"out.qasm"
            cmd = launch("export", EX/"bell.llq", "--global-phase", "projective", "-o", dst)
            self.assertNotEqual(cmd.returncode, 0)
            self.assertIn("build --global-phase projective", cmd.stderr)
            self.assertFalse(dst.exists())
            self.assertEqual(launch("export", EX/"bell.llq", "--global-phase", "exact").returncode, 0)

    def test_residual_scalar_display(self):
        from llvqm.native import residual_scalar
        from llvqm.build import describe
        from test_report import model

        def display(angle, stage=4, z=0):
            return residual_scalar(dict(zeta8Exponent=z, nativeAngle=angle), stage)

        self.assertEqual(display("-43*pi/8"), "ζ₁₆⁵")
        self.assertEqual(display("-43*pi/8", z=10), "ζ₁₆⁹")
        self.assertEqual(display("9*pi/4", z=7), "1")
        self.assertEqual(display("-pi/3"), "exp(i·(5*pi/3))")
        self.assertEqual(display("1/7+-pi/8"), "exp(i·(1/7+15*pi/8))")
        self.assertEqual(display("pi/8", 3), "exp(i·(pi/8))")
        self.assertEqual(display("pi/8", 10**9), "ζ₁₆¹")
        with tempfile.TemporaryDirectory() as tmp:
            source, page = Path(tmp)/"t.llq", Path(tmp)/"report.html"
            source.write_text("""llq 1
def single : Circuit Bool := do
  let q ← qubit
  gate .tdg q
  measure q
#circuit single with { coefficients := .dyadic 4 }
""")
            result = llvqm.build(source, targets="forte", budget=1, output_dir=tmp,
                                 report=page, global_phase="projective")
            row = result["devices"]["forte"]["search"]["candidates"][0]
            self.assertEqual(row["equivalence"]["residual"]["nativeAngle"], "-pi/8")
            self.assertEqual(row["residualScalar"], "ζ₁₆¹⁵")
            self.assertIn("U = ζ₁₆¹⁵ V", describe(result))
            self.assertEqual(model(page.read_text())["devices"]["forte"]["search"]["candidates"][0], row)
            self.assertEqual(llvqm.recheck_build(result)["rechecked"], 1)
            row["residualScalar"] = "1"
            with self.assertRaises(llvqm.Error):
                llvqm.recheck_build(result)

    def test_projective_subword_build(self):
        # The residual exponent is independent of the number of logical wires.
        gates = [op("h", 0)] + [op("z", 1), op("x", 1)]*2
        ir = flow(2, [block(gates+[op("measure", 0)], [0])], 1)
        with tempfile.TemporaryDirectory() as tmp:
            result = llvqm.build(ir, targets="forte", budget=1, output_dir=tmp,
                                 global_phase="projective")
            self.assertEqual(result["status"], 0)
            candidate = result["devices"]["forte"]["transformation"]
            self.assertEqual(candidate["equivalence"]["residual"]["zeta8Exponent"], 4)
            self.assertEqual(llvqm.recheck_build(result)["rechecked"], 1)
            # Recheck a saved scalar suffix with a retained preparation.
            del result["devices"]["forte"]["search"]["candidates"][0]["residualScalar"]
            self.assertEqual(llvqm.recheck_build(result)["rechecked"], 1)

    def test_replay_before_projective_subwords(self):
        from llvqm.native import lower
        gates = [op("h", 0)] + [op("z", 0), op("x", 0)]*2
        ir = flow(1, [block(gates+[op("measure", 0)], [0])], 1)

        def keep_original(*args, **kwargs):
            return lower(*args, **dict(kwargs, projective_prefix=len(gates)))

        with tempfile.TemporaryDirectory() as tmp:
            with patch("llvqm.search.lower", keep_original), patch("llvqm.build.lower", keep_original):
                old = llvqm.build(ir, targets="forte", budget=1, output_dir=tmp,
                                  global_phase="projective")
            device = old["devices"]["forte"]
            row = device["search"]["candidates"][0]
            self.assertEqual(row["equivalence"]["residual"]["zeta8Exponent"], 0)
            del row["residualScalar"]
            self.assertEqual(llvqm.recheck_build(old)["rechecked"], 1)
            device["transformation"]["expanded"]["blocks"][0]["ops"].pop(1)
            with self.assertRaises(llvqm.Error):
                llvqm.recheck_build(old)

    def test_projective_scope(self):
        from llvqm.native import lower
        measured = op("measure", 0)
        frozen = flow(1, [block([measured, op("x", 0), op("x", 0)], [0])], 1)
        self.assertEqual(llvqm.optimize(frozen)["blocks"][0]["ops"], [measured])
        with tempfile.TemporaryDirectory() as tmp:
            for ir in (frozen, flow(1, [block([op("h", 0)])], 0),
                       flow(1, [block([op("reset", 0), measured], [0])], 1), EX/"adaptive.llq"):
                result = llvqm.build(ir, targets="forte", budget=1, output_dir=tmp, global_phase="projective")
                self.assertEqual((result["status"], result["files"], result["directory"]), (1, [], None))
                self.assertEqual(result["diagnostics"][0]["code"], "projective-scope")
                self.assertEqual(result["diagnostics"][0]["severity"], "error")
                self.assertEqual(result["devices"]["forte"]["verdict"], "error")
            with self.assertRaisesRegex(llvqm.Error, "global phase"):
                llvqm.build(frozen, targets="forte", global_phase="auto", output_dir=tmp)
            self.assertFalse(list(Path(tmp).iterdir()))
        # The whole original request is checked even if an exact pass can remove the offending gates.
        invalid = llvqm.load(EX/"phase-family.llq")
        invalid["params"] = ["a"]
        invalid["blocks"][0]["ops"][:2] = [op("rz", 0, angles=[a]) for a in ("a", "-a")]
        with self.assertRaisesRegex(llvqm.Error, "unsupported angle in dyadic stage 3"):
            lower(invalid, "forte", bindings=[["a", "pi/4"]], passes=["merge-rz"], global_phase="projective")

    def test_projective_witness(self):
        from llvqm.native import PROJECTIVE, THEOREM
        from llvqm.core import digest
        case = flow(1, [block([op("u3", 0, angles=["a", "0", "0"]), op("measure", 0)], [0])],
                    1, params=["a"])
        with tempfile.TemporaryDirectory() as tmp:
            def attempt(**options):
                return llvqm.build(case, targets="forte", budget=1, bindings={"a": "pi/2"},
                                   output_dir=tmp, **options)

            strict = attempt()
            self.assertEqual(strict["globalPhase"], "exact")
            old = strict["devices"]["forte"]["transformation"]
            self.assertEqual((old["theorem"], old["phase"]["gates"], old["allocation"]["wire"]),
                             (THEOREM, 2, 1))
            self.assertEqual(stable(strict), stable(attempt(global_phase="exact")))
            saved = attempt(global_phase="projective")
            item = saved["devices"]["forte"]
            candidate = item["transformation"]
            row = item["search"]["candidates"][0]
            eq = candidate["equivalence"]
            self.assertEqual(eq["residual"], dict(zeta8Exponent=0, nativeAngle="-pi/4"))
            self.assertEqual((eq["theorem"], eq["requested"], eq["effective"], eq["scope"]),
                             (PROJECTIVE, "projective", "projective", "standalone-terminal-readout"))
            self.assertEqual(row["equivalence"], eq)
            self.assertEqual(row["evidence"]["fields"]["equivalence"], digest(eq))
            self.assertEqual((row["ancillas"], eq["correction"]["gates"]), (0, 0))
            self.assertEqual(llvqm.recheck_build(saved)["rechecked"], 1)
            for field in ("request", "mode", "scope", "angle", "exponent", "proof", "cost",
                          "result", "readout", "source", "bindings", "missing", "forged"):
                doc = json.loads(json.dumps(saved))
                target = doc["devices"]["forte"]
                trial = target["search"]["candidates"][0]
                proof = trial["equivalence"]
                with self.subTest(field=field), self.assertRaises(llvqm.Error):
                    if field == "request":
                        doc["globalPhase"] = "exact"
                    elif field == "mode":
                        proof["effective"] = "exact"
                    elif field == "scope":
                        proof["scope"] = "exact-segments"
                    elif field == "angle":
                        proof["residual"]["nativeAngle"] = "0"
                    elif field == "exponent":
                        proof["residual"]["zeta8Exponent"] = 4
                    elif field == "proof":
                        trial["theorem"] = THEOREM
                    elif field == "cost":
                        proof["correction"]["gates"] = 1
                    elif field == "result":
                        target["transformation"]["equivalence"]["requested"] = "exact"
                    elif field == "readout":
                        target["transformation"]["program"]["flow"]["blocks"][0]["output"] = [-1]
                    elif field == "source":
                        doc["input"]["ir"]["blocks"][0]["ops"][0]["angles"][0] = "0"
                    elif field == "bindings":
                        doc["bindings"][0][1] = "pi/3"
                    elif field == "missing":
                        del proof["residual"]
                    else:
                        # Recompute every affected digest after forging a plausible residual.
                        proof["residual"]["nativeAngle"] = "pi/4"
                        target["transformation"]["equivalence"] = proof
                        fields = trial["evidence"]["fields"]
                        fields.update(equivalence=digest(proof), transformation=digest(target["transformation"]))
                        trial["evidence"]["sha256"] = digest(fields)
                    llvqm.recheck_build(doc)
            file = Path(saved["directory"])/saved["files"][0]
            self.assertEqual(file.name, "forte.projective.json")
            file.write_bytes(file.read_bytes() + b" ")
            with self.assertRaisesRegex(llvqm.Error, "stale artifact"):
                llvqm.recheck_build(saved)

    def test_exact_phase_cost_and_replay(self):
        ops = [op("h", q) for q in range(5)] + [op("cp", 0, 1, angles=["pi/4"])]
        ops += [op("measure", q, slot=q) for q in range(5)]
        case = flow(5, [block(ops, list(range(5)))], 5)
        with tempfile.TemporaryDirectory() as tmp:
            result = llvqm.build(case, targets="forte", output_dir=tmp)
            self.assertEqual(result["status"], 0, result["diagnostics"])
            search = result["devices"]["forte"]["search"]
            self.assertEqual(search["tried"], 6)
            base, spare = search["candidates"][:2]
            self.assertEqual(dict(base["plan"], phaseSpare=True), spare["plan"])
            self.assertEqual([x["metrics"]["two_qubit"] for x in (base, spare)], [53, 1])
            self.assertEqual([x["allocation"]["wire"] for x in (base, spare)], [None, 5])
            self.assertEqual([x["verdict"] for x in (base, spare)], ["checked"]*2)
            winner = search["candidates"][search["selected"]]
            self.assertTrue(winner["plan"]["phaseSpare"])
            self.assertEqual(winner["metrics"]["two_qubit"], 1)
            self.assertEqual(winner["equivalence"]["effective"], "exact")
            self.assertEqual(llvqm.recheck_build(result)["rechecked"], 1)
            for field in ("order", "proposal", "allocation"):
                tampered = deepcopy(result)
                report = tampered["devices"]["forte"]["search"]
                selected = report["candidates"][report["selected"]]
                if field == "order":
                    report["order"].reverse()
                elif field == "proposal":
                    selected["plan"]["phaseSpare"] = False
                else:
                    selected["allocation"]["wire"] = 0
                with self.subTest(field=field), self.assertRaises(llvqm.Error):
                    llvqm.recheck_build(tampered)

    def test_phase_budget(self):
        with tempfile.TemporaryDirectory() as tmp:
            case = flow(8, [block([op("p", 0, angles=["pi/64"]), op("measure", 0)], [0])], 1)
            result = llvqm.build(case, targets="kingston", budget=1, output_dir=tmp)
            self.assertEqual((result["status"], result["files"], result["directory"]), (3, [], None))
            diag, = result["diagnostics"]
            self.assertEqual(diag["code"], "phase-limit")
            self.assertIn("8192", diag["message"])
            self.assertIn("13793", diag["message"])
            for row in result["devices"]["kingston"]["search"]["candidates"]:
                self.assertEqual(row["verdict"], "unverified")
                self.assertNotIn("allocation", row)

    def test_forte_rejection_uses_input_locations(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp)/"tof.llq"
            source.write_text("""llq 1

def tof : Circuit (Bool × Bool) := do
  let a ← qubit
  let b ← qubit
  let c ← qubit
  applyGate .ccx [a, b, c]
  let x ← measure c
  gate .h a
  let y ← measure a
  return (x, y)

#run tof
""")
            ir = flow(2, [block([op("x", 0), op("x", 0), op("measure", 0),
                                 op("h", 1), op("measure", 1, slot=1)], [0, 1])], 2)
            for case, instruction, line in [(source, 2, 9), (ir, 3, None)]:
                with self.subTest(instruction=instruction):
                    result = llvqm.build(case, targets="forte", output_dir=tmp, budget=6)
                    device = result["devices"]["forte"]
                    diag, = device["diagnostics"]
                    self.assertEqual(diag["code"], "mid-measure")
                    self.assertEqual((diag["block"], diag["instruction"], diag.get("line")),
                                     (0, instruction, line))
                    self.assertEqual([row["diagnostic"] for row in device["search"]["candidates"]],
                                     [diag]*6)

    def test_fused_gate_rejection_has_no_spurious_input_link(self):
        from llvqm.native import lower
        from llvqm.routing import RouteError
        from llvqm.search import diagnostic

        rz = op("rz", 1, angles=["pi/3"])
        ir = flow(2, [block([op("measure", 0), rz, rz, op("measure", 1, slot=1)], [0, 1])], 2)
        with self.assertRaises(RouteError) as caught:
            lower(ir, "forte", passes=["merge-rz"], lines={(0, 1): 7, (0, 2): 8})
        diag = diagnostic(caught.exception, "route")
        self.assertIn("expanded block 0, instruction 1", diag["message"])
        self.assertTrue({"block", "instruction", "line"}.isdisjoint(diag))

    def test_rejected_proposal_diagnostics(self):
        from llvqm.native import require_checked
        from llvqm.core import Error
        from llvqm.build import describe
        import llvqm.search as search
        reasons = [dict(message=f"not supported on ({a}, {b})", line=i+11,
                        instruction=f"cz {a}, {b}", severity="violation")
                   for i, (a, b) in enumerate([("$4", "$16"), ("$16", "$4")]*100)]
        with self.assertRaises(Error) as ctx:
            require_checked(dict(status=1, findings=reasons))
        message = str(ctx.exception)
        self.assertEqual(message.count("100 occurrences"), 2)
        self.assertIn("native instruction 11", message)
        self.assertIn("native instruction 12", message)
        self.assertLess(len(message), 240)
        original = search.lower

        def reject_alternate(*args, **kwargs):
            if kwargs["alternate"]:
                raise Error(message)
            return original(*args, **kwargs)

        with tempfile.TemporaryDirectory() as tmp, patch.object(search, "lower", reject_alternate):
            ir = flow(1, [block([op("x", 0)])], 0)
            result = llvqm.build(ir, targets="forte", budget=2, output_dir=tmp)
            device = result["devices"]["forte"]
            self.assertEqual((result["status"], result["diagnostics"], device["diagnostics"]), (0, [], []))
            self.assertNotIn(message, describe(result))
            self.assertEqual(device["search"]["candidates"][1]["diagnostic"]["message"], message)

    def test_mixed_devices_and_diagnostics(self):
        with tempfile.TemporaryDirectory() as tmp:
            case = flow(1, [block([op("x", 0)])], 0)
            with patch.dict("sys.modules", {"openqasm3": None}):
                result = llvqm.build(case, targets=["forte", "kingston"], budget=1, output_dir=tmp)
            self.assertEqual(result["status"], 3)
            self.assertEqual(len(result["diagnostics"]), 1)
            diag, = result["diagnostics"]
            self.assertEqual(diag["device"], "kingston")
            self.assertIn("python/requirements.txt", diag["suggestion"])
            manifest = Path(tmp)/"mixed.json"
            manifest.write_text(json.dumps(result))
            check = launch("verify-build", manifest)
            self.assertEqual(check.returncode, 3, check.stderr)
            self.assertIn("kingston  unverified", check.stdout)
            original = Path(result["directory"])/"forte.json"
            comparator = Path(tmp)/"ordinary.txt"
            comparator.write_text("mode")
            self.assertEqual(original.stat().st_mode & 0o777, comparator.stat().st_mode & 0o777)

            comparator_dir = Path(tmp)/"ordinary-dir"
            comparator_dir.mkdir(mode=0o755)
            self.assertEqual(original.parent.stat().st_mode & 0o777, comparator_dir.stat().st_mode & 0o777)

    def test_zero_width_forte_request(self):
        with tempfile.TemporaryDirectory() as tmp:
            result = llvqm.build(EX/"family.llq", entry="loadV1.measured (request 0 #v[])",
                                 targets="forte", output_dir=tmp)
            self.assertEqual(result["status"], 1)
            self.assertEqual(result["devices"]["forte"]["verdict"], "error")
            issue, = result["diagnostics"]
            self.assertEqual((issue["code"], issue["severity"]), ("request", "error"))
            self.assertIn("positive physical register width", issue["message"])
            self.assertEqual(llvqm.recheck_build(result)["status"], 1)
            self.assertEqual(list(Path(tmp).iterdir()), [])
            # No public readout is fine if the physical operator has a wire.
            body = llvqm.build(EX/"family.llq", entry="loadV1.coherent (request 1 #v[true])",
                               targets="forte", budget=1, output_dir=tmp)
            self.assertEqual(body["status"], 0, body["diagnostics"])

    def test_command_errors(self):
        with tempfile.TemporaryDirectory() as tmp:
            for flags in [["--target", "unknown"], ["--target", "all", "--target", "forte"],
                          ["--budget", "0"], ["--bind", "theta"], ["--samples", ".1,,.5"]]:
                self.assertEqual(launch("build", EX/"bell.llq", "-o", tmp, *flags).returncode, 2)
            self.assertEqual(list(Path(tmp).iterdir()), [])
            proc = launch("build", Path(tmp)/"missing.llq", "--json")
            self.assertEqual(proc.returncode, 1)
            self.assertEqual(json.loads(proc.stdout)["diagnostics"][0]["code"], "input")
            proc = launch("build", EX/"rotations.llq", "-o", tmp, "--target", "forte",
                          "--budget", "1", "--json")
            self.assertEqual(proc.returncode, 1)
            report = json.loads(proc.stdout)
            self.assertEqual(report["files"], [])
            self.assertEqual(report["devices"]["forte"]["diagnostics"][0]["code"], "bindings")
            self.assertEqual(report["diagnostics"][0]["severity"], "error")

    def test_missing_capability(self):
        with tempfile.TemporaryDirectory() as tmp:
            ir = flow(1, [block([op("x", 0)])], 0)
            with patch("llvqm.build.profile", side_effect=UnknownCapability("missing")):
                result = llvqm.build(ir, output_dir=tmp)
            self.assertEqual(result["status"], 3)
            self.assertEqual(result["files"], [])
            self.assertEqual(len(result["devices"]), 3)
            self.assertEqual({d["device"] for d in result["diagnostics"]}, set(DEVICES))
            self.assertEqual(list(Path(tmp).iterdir()), [])
            self.assertEqual(llvqm.recheck_build(result)["status"], 3)


class IBM(unittest.TestCase):
    def test_skipped_merged_phase_wire(self):
        from llvqm.build import describe
        # Produced by v0.1.3 with examples/bell.llq --target kingston --budget 1.
        fixture = ROOT/"tests/fixtures/v0.1.3/merged-phase"
        saved = json.loads((fixture/"manifest.json").read_bytes())
        self.assertEqual(saved["devices"]["kingston"]["search"]["notTried"], [])
        self.assertEqual(llvqm.recheck_build(saved, fixture)["rechecked"], 1)
        with tempfile.TemporaryDirectory() as tmp:
            for budget in (1, 2):
                result = llvqm.build(saved["input"]["ir"], targets="kingston", budget=budget, output_dir=tmp)
                report = result["devices"]["kingston"]["search"]
                expected = [dict(variant="phaseSpare", reason="budget", budget=2)] if budget == 1 else []
                self.assertEqual(report["notTried"], expected)
                self.assertEqual("--budget 2 includes it" in describe(result), budget == 1)
                self.assertEqual(llvqm.recheck_build(result)["rechecked"], 1)

    def test_phase_limit_is_per_candidate(self):
        case = flow(8, [block([op("p", 0, angles=["pi/64"]), op("measure", 0)], [0])], 1)
        with tempfile.TemporaryDirectory() as tmp:
            result = llvqm.build(case, targets="kingston", budget=2, output_dir=tmp)
            search = result["devices"]["kingston"]["search"]
            base, spare = search["candidates"]
            self.assertEqual(base["diagnostic"]["code"], "phase-limit")
            self.assertEqual((search["selected"], spare["allocation"]["wire"]), (1, 8))
            self.assertEqual(spare["phase"]["gates"], 1)
            self.assertEqual(llvqm.recheck_build(result)["rechecked"], 1)

    def test_untouched_branch_manifests(self):
        # Each release scheduled a second test of the same bit differently.
        for version, name in [("v0.1.1", "retest"), ("v0.1.2", "empty-if")]:
            fixture = ROOT/"tests/fixtures"/version/name
            saved = json.loads((fixture/"manifest.json").read_bytes())
            with self.subTest(version=version), tempfile.TemporaryDirectory() as tmp:
                self.assertEqual(llvqm.recheck_build(saved, fixture)["rechecked"], 1)
                again = llvqm.build(saved["input"]["ir"], targets="kingston", budget=1, output_dir=tmp)
                before, after = (r["devices"]["kingston"]["transformation"]["control"] for r in (saved, again))
                self.assertEqual([sum("slot" in x for x in view) for view in (before, after)], [1, 2])

    def test_missing_parser_does_not_hide_edited_artifact(self):
        with tempfile.TemporaryDirectory() as tmp:
            result = llvqm.build(EX/"bell.llq", targets=["kingston", "forte"], output_dir=tmp, budget=1)
            self.assertEqual(result["status"], 0)
            with patch.dict(sys.modules, {"openqasm3": None}):
                with self.assertRaisesRegex(UnknownCapability, "openqasm3"):
                    llvqm.recheck_build(result)
                path = Path(result["directory"])/"forte.json"
                path.write_bytes(path.read_bytes() + b" ")
                with self.assertRaisesRegex(llvqm.Error, "stale artifact"):
                    llvqm.recheck_build(result)

    def test_two_devices(self):
        with tempfile.TemporaryDirectory() as tmp:
            result = llvqm.build(EX/"bell.llq", targets=["forte", "kingston"],
                                 output_dir=tmp, budget=1)
            self.assertEqual(result["status"], 0)
            self.assertEqual(result["files"], ["forte.json", "kingston.qasm"])
            self.assertEqual(llvqm.recheck_build(result)["rechecked"], 2)
            cli = launch("build", EX/"bell.llq", "--target", "forte,kingston", "-o", tmp, "--budget", "1",
                         "--json")
            self.assertEqual(json.loads(cli.stdout)["files"], result["files"])


class Native(unittest.TestCase):
    def test_jit_capability_and_mismatch(self):
        from llvqm import qir
        ir = flow(1, [block([op("h", 0), op("measure", 0)], [0])], 1)
        locate, observe = qir.llvm, qir.observe

        def missing_lli(tool):
            if tool == "lli":
                raise ToolUnavailable("LLVM tool lli not found")
            return locate(tool)

        def mismatched(*args):
            data = observe(*args)
            data["result"]["bits"] = [False]
            data["events"][-1]["bits"] = [False]
            return data

        with tempfile.TemporaryDirectory() as tmp:
            opts = dict(samples=[.25], budget=1, output_dir=tmp, targets="forte", jit=True)
            with patch.object(qir, "llvm", missing_lli):
                missing = llvqm.build(ir, **opts)
            self.assertEqual(missing["status"], 3)
            self.assertEqual(missing["diagnostics"][0]["severity"], "unverified")
            self.assertEqual(llvqm.recheck_build(missing)["status"], 3)
            valid = llvqm.build(ir, **opts)
            self.assertEqual(valid["status"], 0)
            with patch.object(qir, "observe", mismatched):
                bad = llvqm.build(ir, **opts)
            self.assertFalse(bad["execution"]["matches"])
            self.assertEqual(bad["status"], 1)
            for result in (missing, valid, bad):
                self.assertEqual(result["files"], ["forte.json"])
                self.assertEqual(llvqm.recheck_build(result)["rechecked"], 1)

    def test_wrong_validator_and_receipt(self):
        import quantinuum_qircheck as module
        ir = flow(1, [block([op("x", 0)])], 0)
        with tempfile.TemporaryDirectory() as tmp:
            opts = dict(budget=1, output_dir=tmp, targets="h2")
            with patch.object(module, "__version__", "0.0.1-stub", create=True):
                missing = llvqm.build(ir, **opts)
            self.assertEqual((missing["status"], missing["files"]), (3, []))
            self.assertIn("0.0.1-stub", missing["diagnostics"][0]["message"])
            valid = llvqm.build(ir, **opts)
            self.assertEqual(valid["status"], 0)
            metadata = valid["devices"]["h2"]["artifact"]["tools"]
            self.assertEqual(metadata["quantinuum-qircheck"], "0.9.0")
            self.assertEqual(llvqm.recheck_build(valid)["status"], 0)
            with patch.object(module, "__version__", "0.0.1-stub", create=True):
                with self.assertRaises(UnknownCapability):
                    llvqm.recheck_build(valid)
            from llvqm import qir
            run = qir.llvm_run

            def other_version(args, *a, **kw):
                if args[-1] == "--version" and Path(args[0]).name.startswith("llvm-dis"):
                    return "LLVM version 99.1.2"
                return run(args, *a, **kw)

            both = llvqm.build(ir, budget=1, output_dir=tmp, targets=["h2", "forte"])
            self.assertEqual(both["status"], 0)
            with patch.object(qir, "llvm_run", side_effect=other_version):
                with self.assertRaisesRegex(UnknownCapability, "llvm-dis version differs") as err:
                    llvqm.recheck_build(valid)
                self.assertIn(metadata["llvm-dis"], str(err.exception))
                self.assertIn("99.1.2", str(err.exception))
                # The manifest alone shows that these bytes are not the winner.
                edited = deepcopy(valid)
                receipt = edited["devices"]["h2"]["artifact"]
                path = Path(tmp)/"edited"/"h2.bc"
                path.parent.mkdir()
                path.write_bytes((Path(valid["directory"])/"h2.bc").read_bytes() + b"x")
                receipt.update(sha256=hashlib.sha256(path.read_bytes()).hexdigest(), size=path.stat().st_size)
                with self.assertRaisesRegex(llvqm.Error, "artifact.sha256") as err:
                    llvqm.recheck_build(edited, path.parent)
                self.assertNotIsInstance(err.exception, UnknownCapability)
                # A definite failure of a later device takes precedence.
                with self.assertRaisesRegex(UnknownCapability, "llvm-dis version differs"):
                    llvqm.recheck_build(both)
                (Path(both["directory"])/"forte.json").write_bytes(b"{}")
                with self.assertRaisesRegex(llvqm.Error, "stale artifact") as err:
                    llvqm.recheck_build(both)
                self.assertNotIsInstance(err.exception, UnknownCapability)
            metadata["llvm-dis"] = "unknown"
            with self.assertRaises(llvqm.Error):
                llvqm.recheck_build(valid)

    def test_partial(self):
        with tempfile.TemporaryDirectory() as tmp:
            proc = launch("build", EX/"adaptive.llq", "-o", tmp, "--budget", "1",
                          "--target", "all", "--samples", ".25,.75,.25,.75", "--jit", "--json")
            report = json.loads(proc.stdout)
            self.assertEqual(proc.returncode, 1)
            self.assertEqual([report["devices"][d]["status"] for d in DEVICES], [1, 1, 0])
            self.assertEqual(report["files"], ["h2.bc"])
            self.assertEqual([p.name for p in Path(report["directory"]).iterdir()], ["h2.bc"])
            self.assertTrue(report["execution"]["matches"])
            self.assertEqual(report["execution"]["jit"]["bits"], [True]*3)
            self.assertEqual(llvqm.recheck_build(report)["status"], 1)
            replay = launch("run", EX/"adaptive.llq", "--shots", "2", "--json")
            self.assertEqual(len([json.loads(line) for line in replay.stdout.splitlines()]), 2)
