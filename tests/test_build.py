from copy import deepcopy
from itertools import product
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import llvqm
from llvqm.core import ROOT, block, flow, instruction as op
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
                    self.assertCountEqual([p.name for p in Path(report["directory"]).iterdir()], successes)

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

    def test_missing_capability(self):
        with tempfile.TemporaryDirectory() as tmp:
            ir = flow(1, [block([op("x", 0)])], 0)
            with patch("llvqm.build.profile", side_effect=UnknownCapability("missing")):
                result = llvqm.build(ir, output_dir=tmp)
            self.assertEqual(result["status"], 3)
            self.assertEqual(result["files"], [])
            self.assertEqual(len(result["devices"]), 3)


class IBM(unittest.TestCase):
    def test_two_devices(self):
        with tempfile.TemporaryDirectory() as tmp:
            result = llvqm.build(EX/"bell.llq", targets=["forte", "kingston"],
                                 output_dir=tmp, budget=1)
            self.assertEqual(result["status"], 0)
            self.assertEqual(result["files"], ["forte.json", "kingston.qasm"])
            self.assertEqual(llvqm.recheck_build(result)["rechecked"], 2)


class Native(unittest.TestCase):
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
