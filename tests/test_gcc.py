"""Automated build tasks use GNU GCC and LLC 2. No human timings are inferred."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from llvqm.core import ROOT
sys.path.insert(0, str(ROOT/"ci"))
import check_gcc as comparison


class Protocol(unittest.TestCase):
    def test_shared_problem_and_operations(self):
        original = (ROOT/"examples/parity-v2.llc").read_text().split("#run")[0]
        self.assertEqual(original.rstrip(), (comparison.FIXTURES/"Parity.llc").read_text().rstrip())
        self.assertEqual(list(comparison.order(2)),
                         [(1, "gcc"), (1, "llvqm"), (2, "llvqm"), (2, "gcc")])
        expected = {"initial": (4, 0), "change": (4, 1), "repair": (5, 1), "reuse": (4, 0)}
        for tasks in comparison.plan().values():
            for name, steps in tasks.items():
                edits = sum(step["action"] == "edit" for step in steps)
                self.assertEqual((len(steps)-edits, edits), expected[name])
                self.assertEqual("".join(step.get("expected", "") for step in steps),
                                 "10" if name == "change" else "01")

    def test_reject_clang_compatibility_macros(self):
        with patch.object(comparison, "probe", return_value="Apple clang version 21"):
            with self.assertRaisesRegex(ValueError, "expected GNU GCC"):
                comparison.gnu_gcc(sys.executable)
        with patch.object(comparison, "probe", side_effect=[
                "Free Software Foundation", "12.3.0", "#define __GNUC__ 12\n#define __clang__ 1"]):
            with self.assertRaisesRegex(ValueError, "macros"):
                comparison.gnu_gcc(sys.executable)
        with self.assertRaisesRegex(ValueError, "GNU GCC not found"):
            comparison.gnu_gcc("/not-a-real-directory/gcc")

    def test_driver_traces_and_locations(self):
        # GCC mentions its input more than once and also prints a bare .c.
        invocations, inputs = comparison.traces("gcc", """
 /tool/cc1 Main.c -dumpbase Main.c -dumpbase-ext .c
 as -o Main.o tmp.s
 /tool/collect2 -o app Main.o
""")
        self.assertEqual(inputs, ["Main.c"])
        self.assertEqual(invocations, {"cc1": 1, "as": 1, "collect2": 1})
        invocations, inputs = comparison.traces("llvqm", """
 llvqm -v -c Main.llc
 /tool/llvqm --source-deps
 compile Main.llc
 lean --stdin
 write Main.oq
""")
        self.assertEqual(inputs, ["Main.llc"])
        self.assertEqual(invocations, {"llvqm": 1, "lean": 1})
        for tool, correct in [
            ("gcc", "Main.c:8:20: error: 'reslut' undeclared"),
            ("llvqm", "Main.llc:6:10: error: Unknown identifier `reslut`"),
        ]:
            self.assertTrue(comparison.diagnostic(tool, correct))
            self.assertFalse(comparison.diagnostic(tool, correct.replace("Main", "Parity")))
            self.assertFalse(comparison.diagnostic(tool, correct.replace("reslut", "other")))

    def test_failures_and_missing_measurements(self):
        unavailable = {k: {"unavailable": "missing"} for k in comparison.TOOLS}
        with patch.object(comparison, "tools", return_value=unavailable), patch.object(sys, "stderr"):
            report = comparison.benchmark(None, 2)
        self.assertEqual(len(report["records"]), 16)
        report["records"][0] = dict(trial=1, tool="gcc", task="initial", steps=[], error="timeout")
        row = comparison.score(report)["gcc"]["initial"]
        self.assertEqual((row["failed"], row["missing"], row["passed"], row["median_ns"]), (1, 1, 0, None))
        with self.assertRaises(ValueError):
            comparison.score(dict(report, trials=True))
        with self.assertRaises(ValueError):
            comparison.score(dict(report, records=report["records"][:-1]))
        with self.assertRaises(ValueError):
            comparison.score(dict(report, records=[report["records"][1], *report["records"][1:]]))


class Native(unittest.TestCase):
    def test_compile_both_drivers_and_regrade(self):
        if sys.platform == "darwin" and not os.environ.get("LLVQM_GCC"):
            try:
                comparison.compiler(None)
            except (OSError, ValueError, subprocess.SubprocessError) as exc:
                self.skipTest(f"GNU GCC required: {exc}")
        with tempfile.TemporaryDirectory() as td:
            path = Path(td)/"paired.json"
            runner = [sys.executable, "-B", ROOT/"ci/check_gcc.py"]
            attempt = subprocess.run([*runner, "--trials", "1", "-o", path], capture_output=True, text=True)
            self.assertEqual(attempt.returncode, 0, attempt.stderr)
            check = subprocess.run([*runner, "--check", path], capture_output=True, text=True)
            self.assertEqual((check.returncode, check.stdout), (0, attempt.stdout), check.stderr)
            self.assertIn("Link median ms", check.stdout)
            saved = json.loads(path.read_bytes())
        for tool, tasks in saved["results"].items():
            for name, assessment in tasks.items():
                self.assertEqual(assessment["passed"], 1)
                self.assertGreater(assessment["median_ns"], 0)
                grade, = assessment["grades"]
                self.assertEqual(len(grade["compiled"]), 2 if name == "initial" else 1)
                self.assertTrue(grade["internal"])
        for row in saved["records"]:
            tool, task = row["tool"], row["task"]
            link, = (step for step in row["steps"] if step["action"] == "link")
            measurement, = (line for line in check.stdout.splitlines() if line.startswith(f"| {task} | {tool} |"))
            self.assertEqual(measurement.split("|")[7].strip(), f"{link['elapsed_ns']/1e6:.3f}")
            if task == "initial":
                initial = row["after"]
                row["steps"][-1]["stdout"] = "0\n"
            elif task == "change":
                module = "Parity.o" if tool == "gcc" else "Parity.oq"
                row["after"][module]["mtime_ns"] += 1
            elif task == "repair":
                row["steps"][0]["stderr"] = "missing SDK"
            else:
                row["before"]["Parity.c" if tool == "gcc" else "Parity.llc"] = {}
            self.assertEqual(comparison.grade(row, saved["tools"][tool], initial)["status"], "failed")
        with self.assertRaisesRegex(ValueError, "saved scores"):
            comparison.summary(saved)
