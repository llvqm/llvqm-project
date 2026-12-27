"""Quantum optimization levels for the compiler, linker and debugger."""
import json
from pathlib import Path
import random
import subprocess
import tempfile
import unittest

import llvqm as l
from llvqm.core import ROOT, block, flow, instruction as op, optimize_level
from llvqm.metrics import metrics
from llvqm.qlink import _lower

CLI, LINK, QAR = (ROOT/"bin"/name for name in ("llvqm", "qlink", "qar"))
EX = ROOT/"examples"
LEVELS = EX/"levels.llq"


class Project(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def cli(self, *args, tool=CLI, error=None):
        proc = subprocess.run([tool, *args], cwd=self.root, text=True, capture_output=True)
        if error:
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn(error, proc.stderr)
            self.assertNotIn("Traceback", proc.stderr)
        else:
            self.assertEqual(proc.returncode, 0, proc.stderr)
        return proc.stdout


class Levels(Project):
    def test_driver(self):
        plain = self.cli("-S", LEVELS, "-o", "-")
        self.assertEqual(plain, self.cli("-O3", "-S", LEVELS, "-O0", "-o", "-"))
        for level, count in enumerate((7, 5, 4, 2)):
            out = self.cli("-S", LEVELS, f"-O{level}", "-o", "-")
            ir = json.loads(out)
            self.assertEqual(metrics(ir)["gates"], count)
            self.assertEqual(metrics(ir)["path_multi_qubit_max"], 0 if level == 3 else 2)
            if level == 0:
                self.assertEqual(out, plain)
            if level == 1:
                self.assertEqual(out, self.cli("-O", "-S", LEVELS, "-o", "-"))
            if level >= 2:
                self.assertEqual([o["angles"] for o in ir["blocks"][0]["ops"] if o["name"] == "rz"], [["pi/2"]])
        self.cli("-O4", "-S", LEVELS, error="-O4")
        self.cli("opt", LEVELS, "-O1", "--passes", "x", error="--passes")
        self.cli("debug", LEVELS, "--passes", "x", "-O3", error="--passes")
        self.cli("-S", "-O2", EX/"rotations.llq", LEVELS, "-MD")
        self.assertEqual(metrics(l.load(self.root/"levels.llqir"))["gates"], 4)
        rot = l.load(self.root/"rotations.llqir")
        self.assertEqual(rot["blocks"][0]["ops"][1]["angles"], ["theta"])
        self.assertEqual(self.root.joinpath("rotations.d").read_text(), f"rotations.llqir: {EX/'rotations.llq'}\n")

    def test_objects_and_library(self):
        self.cli("-O3", "-c", LEVELS)
        unoptimized = self.cli("-S", "levels.oq", "--entry", "levels", "-o", "-")
        self.assertEqual(metrics(json.loads(unoptimized))["gates"], 7)
        self.cli("rcs", "libtest.aq", "levels.oq", tool=QAR)
        (self.root/"levels.oq").unlink()
        (self.root/"Use.llq").write_text("llq 1\nimport levels\n#run levels\n")
        self.cli("-O3", "-S", "-MD", "Use.llq", "-L.", "-ltest")
        self.assertEqual(metrics(l.load(self.root/"Use.llqir"))["gates"], 2)
        self.assertEqual((self.root/"Use.d").read_text(), "Use.llqir: Use.llq libtest.aq\n")

    def test_replay_and_debug(self):
        self.cli("opt", LEVELS, "-O3", "--trace", "steps.json", "-o", "opt.llqir")
        saved = (self.root/"opt.llqir").read_text()
        self.assertEqual(saved, self.cli("replay", LEVELS, "--trace", "steps.json"))
        self.assertEqual(saved, self.cli("compile", LEVELS, "-O3"))
        self.assertEqual(json.loads(self.cli("inspect", LEVELS, "-O3"))["gates"], 2)
        self.assertEqual(self.cli("run", LEVELS, "-O3", "--samples", ".25"), "1\n")
        history = json.loads((self.root/"steps.json").read_text())
        report = json.loads(self.cli("debug", LEVELS, "--diff", "-O3", "--samples", ".25", "--json"))
        comparison = report["comparison"]
        self.assertTrue(comparison["matches"])
        self.assertEqual([r["trace"] for r in comparison["stages"][1:]], history)
        cx = next(c for row in comparison["stages"] for c in row["changes"] if c["rule"] == "cx")
        self.assertEqual([p["line"] for p in cx["originals"]], [8, 10])
        next(r for r in history if r["pass"] == "group-wires")["order"][0].reverse()
        with self.assertRaisesRegex(l.Error, "rewrite result mismatch"):
            l.replay(report["input"]["ir"], history)

    def test_angles(self):
        text = (EX/"rotations.llq").read_text().split("  coefficients :=")[0]
        (self.root/"D.llq").write_text(text + "  coefficients := LLVQM.Coefficients.dyadic 3\n}\n")
        self.cli("-S", "-O3", "D.llq")
        symbolic = l.load(self.root/"D.llqir")
        self.assertEqual([g["angles"] for g in symbolic["blocks"][0]["ops"] if g["name"] == "rz"],
                         [["theta/2"], ["theta/2"]])
        # Each pi/4 is invalid at stage 3 even though their sum pi/2 is valid.
        for level in ("-O2", "-O3"):
            self.cli(level, "-S", "D.llq", "--bind", "theta=pi/2", error="unsupported angle")
            self.cli(level, "D.llqir", "--bind", "theta=pi/2", error="unsupported angle")
        self.assertEqual(l.load(self.root/"D.llqir"), symbolic)
        good = self.cli("opt", "-O3", "D.llqir", "--bind", "theta=pi", "--trace", "steps.json")
        self.assertEqual(good, self.cli("replay", "D.llqir", "--trace", "steps.json"))
        self.assertEqual(json.loads(good)["blocks"][0]["ops"][1]["angles"], ["pi"])
        unbound = flow(1, [block([op("rz", 0, angles=[a]) for a in ("theta", "-theta")])], 0, params=["theta"])
        with self.assertRaisesRegex(l.Error, "unbound angle"):
            _lower([unbound], [], 20, 3)

    def test_dependencies_and_fences(self):
        for gate in (op("barrier", 2), op("measure", 2), op("reset", 2), op("x", 0), op("cx", 2, 1)):
            pair = op("cx", 0, 1)
            ir = flow(3, [block([pair, gate, pair])], 0)
            self.assertEqual(optimize_level(ir, 3), ir)
        bare = flow(1, [block([op("x", 0), op("x", 0)])], 0)
        bare["coefficients"]["name"] = "bare"
        self.assertEqual(optimize_level(bare, 3)["blocks"][0]["ops"], [])
        # Remove a pair when it improves only the depth bound.
        ir = flow(2, [block([op("x", 0), op("h", 1), op("x", 0)])], 0)
        self.assertEqual(metrics(optimize_level(ir, 3))["path_depth_bound"], 1)
        # Keep the exact O2 order when grouping offers no improvement.
        ir = flow(2, [block([op("x", 0), op("h", 1), op("z", 0)])], 0)
        self.assertNotEqual(l.kernel(ir, "group-wires")["flow"], ir)
        self.assertEqual(optimize_level(ir, 3), ir)

    def test_grouping_preserves_every_wire_order(self):
        rng = random.Random(7)
        ops = []
        for index in range(512):
            gate, width = rng.choice([("x", 1), ("h", 1), ("cx", 2), ("ccx", 3),
                                      ("barrier", 2), ("reset", 1), ("measure", 1)])
            ops.append(op(gate, *rng.sample(range(6), width), slot=index if gate == "measure" else 0))
        group = l.kernel(flow(6, [block(ops)], 0), "group-wires")
        order, = group["order"]
        self.assertEqual(sorted(order), list(range(len(ops))))
        self.assertNotEqual(order, sorted(order))
        self.assertEqual(group["flow"]["blocks"][0]["ops"], [ops[i] for i in order])
        for wire in range(6):
            positions = [i for i in order if wire in ops[i]["wires"]
                         or ops[i]["name"] in ("measure", "reset", "barrier")]
            self.assertEqual(positions, sorted(positions))

    def test_worst_path_includes_three_qubit_gates(self):
        ccx = op("ccx", 0, 1, 2)
        ir = flow(4, [block([ccx, op("x", 3), ccx], [0]), block([op("cx", 0, 1)], [0]),
                      block([op("h", 0), op("measure", 0)], test=0, one=1, zero=0)], 1)
        result = optimize_level(ir, 3)
        self.assertEqual([metrics(x)["path_multi_qubit_max"] for x in (ir, result)], [2, 1])
        for draw in (.25, .75):
            session = l.Debugger(ir, [draw])
            self.assertTrue(session.compare(level=3)["matches"])
            self.assertEqual(session.result, l.run(result, [draw]))
        # A longer alternative path keeps both maxima unchanged. A lower
        # total gate count alone must not break a tie with O2.
        ir["blocks"][1]["ops"] = [op("cx", 0, 1), op("cx", 1, 2), op("cx", 0, 1)]
        self.assertEqual(optimize_level(ir, 3), optimize_level(ir, 2))


class Native(Project):
    def test_native_levels(self):
        self.cli("-S", LEVELS)
        for level in range(4):
            self.cli(f"-O{level}", "levels.llqir", "-o", "app", tool=LINK)
            for sample, expected in ((".25", "1\n"), (".75", "0\n")):
                self.assertEqual(self.cli("--samples", sample, tool="./app"), expected)
        self.cli("-O3", "-MD", LEVELS, "-o", "direct")
        self.assertEqual(self.cli("--samples", ".25", tool="./direct"), "1\n")
        self.assertEqual((self.root/"direct.d").read_text(), f"direct: {LEVELS}\n")
        self.cli("-c", LEVELS)
        self.cli("levels.oq", "-O3", "--entry", "levels", "-o", "linked")
        self.assertEqual(self.cli("--samples", ".75", tool="./linked"), "0\n")

    def test_stages(self):
        first = flow(3, [block([op("cx", 0, 1), op("x", 2), op("cx", 0, 1)])], 0)
        last = flow(3, [block([op("x", 2), op("measure", 2)], [0])], 1)
        stages = _lower([first, last], [], 20, 3)
        self.assertEqual([metrics(s)["gates"] for s in stages], [1, 1])
