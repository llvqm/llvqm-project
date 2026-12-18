"""Exercise the same physical addresses as the Lean placement pass."""
import unittest

from llvqm.core import Error, block, flow, instruction as op, kernel, run
from llvqm.physical import _inspect


class Placement(unittest.TestCase):
    def test_reverse_edge(self):
        ir = flow(2, [block([
            op("x", 0), op("cx", 0, 1), op("x", 0),
            op("measure", 0), op("measure", 1, slot=1)], [0, 1])], 2)
        target = dict(llvqm_isa=1, name="reverse", qubits=2, instructions=[
            dict(name="cx", arity=2, operands=[[1, 0]]),
            dict(name="x", arity=1, operands=[[0], [1]]),
            dict(name="measure", arity=1, operands=[[0], [1]])])

        def inspect(circuit):
            return _inspect(target, [dict(op=u, line=i+1) for i, u in
                                     enumerate(circuit["blocks"][0]["ops"])])["status"]
        self.assertEqual(inspect(ir), 1)
        placed = kernel(ir, "place", device="reverse", revision="1", placement=[1, 0], capacity=2)
        self.assertEqual(inspect(placed["flow"]), 0)
        self.assertEqual(run(placed["flow"], [0.5, 0.5])["bits"], [False, True])

    def test_shared_successor_and_reset(self):
        ir = flow(2, [
            block([op("reset", 0), op("measure", 0, slot=1),
                   op("measure", 1, slot=2)], [2, 0, 1]),
            block([op("x", 1)], test=-2),
            block([op("h", 0), op("measure", 0)], test=0, one=1, zero=0)
        ], 3)
        kwargs = dict(device="sparse", revision="1", placement=[3, 1], capacity=5)
        placed = kernel(ir, "place", entries=[[3, 1]]*3, **kwargs)
        self.assertEqual(placed["flow"]["qubits"], 4)
        self.assertEqual(placed["flow"]["registers"], ir["registers"])
        for sample in (0.25, 0.75):
            draws = [sample, 0.5, 0.5, 0.5]
            a, b = [run(c, draws) for c in [ir, placed["flow"]]]
            self.assertEqual(a["bits"], b["bits"])
        with self.assertRaisesRegex(Error, "join"):
            kernel(ir, "place", entries=[[1, 3], [3, 1], [3, 1]], **kwargs)
