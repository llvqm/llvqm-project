from itertools import product
import unittest
from unittest.mock import Mock, patch

from llvqm.core import CANCELLATIONS, ROOT, block, flow, instruction as op, kernel, load, optimize, replay, trace
from llvqm.metrics import Compilation, metrics


def enumerate_paths(ir):
    def visit(i):
        b = ir["blocks"][i]
        k = sum(len(u["wires"]) == 2 and u["name"] != "barrier" for u in b["ops"])
        if b["test"] == -1:
            yield k
        else:
            targets = [b["one"]] if b["test"] == -2 else [b["one"], b["zero"]]
            for target in targets:
                for count in visit(target):
                    yield k + count

    return list(visit(len(ir["blocks"])-1))


class Costs(unittest.TestCase):
    def test_paths(self):
        pair = op("cx", 0, 1)
        for before, left, right, after in product(range(3), repeat=4):
            ir = flow(3, [
                block([pair]*after+[op("barrier", 1, 2), op("ccx", 0, 1, 2)], [0]),
                block([pair]*left, test=-2), block([pair]*right, test=-2),
                block([pair]*before+[op("measure", 2)], test=0, one=1, zero=2)
            ], 1)
            m = metrics(ir)
            self.assertEqual(m["two_qubit"], before+left+right+after)
            self.assertEqual(m["path_two_qubit_max"], max(enumerate_paths(ir)))
            self.assertEqual(m["path_multi_qubit_max"], max(enumerate_paths(ir))+1)
        self.assertEqual(kernel(ir), ir)

    def test_repeated_join(self):
        blocks = [block([op("cz", 0, 1)])]
        for i in range(200):
            blocks.append(block([op("cx", 0, 1), op("measure", 1, slot=i)],
                                test=i, one=i, zero=i))
        m = metrics(kernel(flow(2, blocks, 0)))
        self.assertEqual((m["two_qubit"], m["path_two_qubit_max"]), (201, 201))

    def test_rotations(self):
        ir = load(ROOT/"examples/rotations.llq")
        with Compilation() as observations:
            output, records = trace(ir, timings=observations.passes)
        self.assertEqual(trace(ir), (output, records))
        self.assertEqual(replay(ir, records), optimize(ir))
        for circuit, gates, depth in [(ir, 4, 5), (output, 3, 4)]:
            m = metrics(circuit)
            self.assertEqual((m["gates"], m["path_depth_bound"]), (gates, depth))
        report = observations.report()
        self.assertEqual([s["passes"] for s in report["passes"]],
                         [["fold-phase"], list(CANCELLATIONS), ["merge-rz"]])
        self.assertGreaterEqual(report["elapsedNs"], sum(s["elapsedNs"] for s in report["passes"]))
        self.assertNotIn("elapsedNs", str(records))

    def test_optional_memory(self):
        with patch("llvqm.metrics._memory_reader", side_effect=ImportError("missing psutil")):
            with Compilation() as run:
                pass
        self.assertIsNone(run.report()["peakRssBytes"])
        self.assertIn("psutil", run.report()["memory"]["unavailable"])
        with patch("llvqm.metrics._memory_reader", return_value=lambda: 9000):
            with Compilation() as run:
                pass
        self.assertEqual(run.report()["peakRssBytes"], 9000)
        for sample in (Mock(side_effect=PermissionError("unavailable")), lambda: 0):
            with patch("llvqm.metrics._memory_reader", return_value=sample):
                with Compilation() as run:
                    pass
            self.assertIsNone(run.report()["peakRssBytes"])
            self.assertTrue(run.report()["memory"]["unavailable"])
        with self.assertRaises(ValueError):
            Compilation(interval=0)

    def test_pass_order(self):
        rz, x = op("rz", 0, angles=["pi/4"]), op("x", 0)
        ir = flow(1, [block([rz, x, x, rz])], 0)
        for order, count in [(["x", "merge-rz"], 1), (["merge-rz", "x"], 2)]:
            timing = []
            output, records = trace(ir, order, timings=timing)
            self.assertEqual([s["passes"][0] for s in timing], order)
            self.assertEqual(metrics(output)["gates"], count)
            self.assertEqual(output, optimize(ir, order))
            self.assertEqual(output, replay(ir, records))
