import io
import unittest

import llvqm as l
from llvqm.artifacts import radians
from llvqm.core import ROOT, block, flow, instruction as op
from llvqm.native import lower
from llvqm.profiles import profile
from llvqm.routing import RouteError
from test_targets import all_gates


def reference(ir, bindings=()):
    from qiskit import qpy
    from qiskit.quantum_info import Operator
    circuit, = qpy.load(io.BytesIO(l.export(ir, "qpy", bindings)))
    return Operator(circuit).data


def native_matrix(ir):
    from qiskit import QuantumCircuit
    from qiskit.quantum_info import Operator
    circuit = QuantumCircuit(ir["qubits"])
    for u in ir["blocks"][0]["ops"]:
        getattr(circuit, u["name"])(*map(radians, u["angles"]), *u["wires"])
    return Operator(circuit).data


def assert_embedded(actual, expected, labels):
    import numpy as np
    # Columns for arbitrary logical inputs tensor zero on every unused wire.
    indices = [sum(((j >> i) & 1) << w for i, w in enumerate(labels))
               for j in range(1 << len(labels))]
    embedding = np.eye(actual.shape[0])[:, indices]
    np.testing.assert_allclose(actual @ embedding, embedding @ expected, atol=2e-12, rtol=0)


class PhysicalKingston(unittest.TestCase):
    def test_bell(self):
        ir = l.load(ROOT / "examples/bell.llq")
        result = lower(ir, "kingston", labels=[4, 3])
        p = result["program"]
        self.assertEqual(result["constraints"]["verdict"], "checked")
        self.assertEqual(p["placement"], [4, 3])
        self.assertIsNone(p["ancilla"])
        ops = p["flow"]["blocks"][0]["ops"]
        self.assertEqual(len(ops), len(p["origins"][0]))
        self.assertLessEqual({u["name"] for u in ops}, {"rz", "sx", "x", "cz", "measure"})
        self.assertEqual([u["wires"] for u in ops if u["name"] == "cz"], [[4, 3]])
        self.assertEqual(ops[-2:], [op("measure", 4), op("measure", 3, slot=1)])
        with self.assertRaises(RouteError):
            lower(ir, "kingston", labels=[0, 2])

    def test_correction_path(self):
        from llvqm.core import UnknownCapability
        from llvqm.metrics import metrics
        # Sorted addresses would try to couple 4 and 16 after routing.
        placements = [[3, 23, 22, 16, 2, 4, 1], [1, 16, 4, 3, 23, 22, 2]]
        data = profile("kingston")
        ir = flow(7, [block([op("p", 0, angles=["pi/8"])])], 0)
        for labels in placements:
            result = lower(ir, data, labels=labels)
            out = result["program"]["flow"]
            pairs = [u["wires"] for u in out["blocks"][0]["ops"] if u["name"] == "cz"]
            self.assertTrue(pairs)
            self.assertTrue(all(pair in data["coupling"] for pair in pairs))
            self.assertEqual(result["phase"]["gates"], metrics(out)["gates"] - 1)
            self.assertEqual(result["phase"]["two_qubit"], len(pairs))
            self.assertIsNone(result["program"]["ancilla"])
        full = flow(7, [block([op("p", 0, angles=["pi/32"])])], 0)
        with self.assertRaisesRegex(UnknownCapability, "coupled path of 7"):
            lower(full, data, labels=placements[0])

    def test_operators(self):
        labels = [2, 0, 1]
        angles = ["theta+17*pi/3", "-2*theta/3+-pi/4", "1/7+3*pi", "-5*theta/2"]
        bindings = [["theta", "2/5+-pi/6"]]
        for u in all_gates()["blocks"][0]["ops"]:
            if u["name"] == "measure":
                continue
            with self.subTest(gate=u["name"]):
                instruction = dict(u, angles=angles[:len(u["angles"])])
                ir = flow(3, [block([instruction])], 0, params=["theta"])
                result = lower(ir, "kingston", bindings, labels=labels)
                p = result["program"]
                self.assertIn(p["ancilla"], (None, 3))
                ops = p["flow"]["blocks"][0]["ops"]
                self.assertEqual(len(ops), len(p["origins"][0]))
                self.assertTrue(all(u["wires"] in profile("kingston")["coupling"]
                                    for u in ops if u["name"] == "cz"))
                assert_embedded(native_matrix(p["flow"]), reference(ir, bindings), labels)

    def test_alternate_scalar_and_spectator(self):
        labels = [1, 2]
        for k in range(8):
            ir = flow(2, [block([op("p", 0, angles=[f"{k}*pi/2"]), op("cx", 0, 1)])], 0)
            p = lower(ir, "kingston", labels=labels, alternate=True)["program"]
            self.assertIsNone(p["ancilla"])
            assert_embedded(native_matrix(p["flow"]), reference(ir), labels)

    def test_fences_and_control(self):
        ir = flow(2, [block([op("measure", 1, slot=1)], [1, 0, -2]),
                      block([op("barrier", 1, 0), op("x", 1)], test=-2),
                      block([op("h", 0), op("measure", 0)], test=0, one=1, zero=0)], 3)
        out = lower(ir, "kingston")["program"]["flow"]
        self.assertEqual(out["blocks"][1]["ops"][0], op("barrier", 1, 0))
        for samples in ([.25, .4], [.75, .7]):
            self.assertEqual(l.run(ir, samples)["bits"], l.run(out, samples)["bits"])
        for u in (op("measure", 1, slot=2), op("reset", 1)):
            ir["blocks"][1]["ops"] = [u]
            with self.assertRaisesRegex(RouteError, "inside a conditional"):
                lower(ir, "kingston")
        nested = flow(2, [block([], [0]), block([op("x", 0)], test=-2),
                          block([], test=1, one=1),
                          block([op("measure", 0), op("measure", 1, slot=1)], test=0, one=2)], 1)
        with self.assertRaisesRegex(RouteError, "nested"):
            lower(nested, "kingston")
