import copy
import unittest

import numpy as np

from llvqm.artifacts import radians
from llvqm.core import ROOT, Error, block, flow, instruction as op, load
from llvqm.forte import check_native, logical_bits
from llvqm.native import lower
from llvqm.profiles import UnknownCapability, profile
from llvqm.routing import RouteError
from test_kingston import assert_embedded, native_matrix, random_circuit, reference
from test_targets import all_gates


def pulses(tape, n):
    # Apply the published matrices directly to all computational input columns.
    matrix = np.eye(1 << n, dtype=complex)
    rows = np.arange(1 << n)
    for u in tape["pulses"]:
        (a,) = map(radians, u["angles"])
        if u["name"] == "zz":
            q, r = u["wires"]
            sign = 1 - 2*(((rows >> q) ^ (rows >> r)) & 1)
            matrix *= np.exp(-0.5j * a * sign[:, None])
            continue
        assert u["name"] in ("gpi", "gpi2")
        gate = np.array([[0, np.exp(-1j*a)], [np.exp(1j*a), 0]])
        if u["name"] == "gpi2":
            gate = (np.eye(2) - 1j*gate) / np.sqrt(2)
        q, = u["wires"]
        axis = n-q-1
        block_matrix = matrix.reshape((2,)*n + (1 << n,))
        applied = np.tensordot(gate, block_matrix, axes=([1], [axis]))
        matrix = np.moveaxis(applied, 0, axis).reshape(matrix.shape)
    return matrix


class Forte(unittest.TestCase):
    def test_bell_and_readout(self):
        result = lower(load(ROOT / "examples/bell.llq"), "forte")
        tape, p = result["terminal"], result["program"]
        self.assertEqual(tape["output"], [0, 1])
        self.assertEqual(p["ancilla"], 2)
        self.assertEqual(sum(u["name"] == "zz" for u in tape["pulses"]), 1)
        self.assertEqual(logical_bits(p, "110", "wire-order"), "11")
        self.assertEqual(logical_bits(p, "001", "wire-order"), "00")
        ir = flow(2, [block([op("x", 0), op("measure", 0), op("measure", 1, slot=1)],
                            [0, 1])], 2)
        p = lower(ir, "forte", labels=[1, 0])["program"]
        self.assertEqual(logical_bits(p, "01", "wire-order"), "10")
        self.assertEqual(logical_bits(p, "2", "decimal"), "10")
        self.assertIsNone(p["ancilla"])

    def test_exact_operators(self):
        for u in all_gates()["blocks"][0]["ops"]:
            if u["name"] == "measure":
                continue
            n = max(len(u["wires"]), 1)
            labels = list(reversed(range(n)))
            with self.subTest(gate=u["name"]):
                angles = ["1/7+pi/4", "-2*pi/5", "1/9", "pi/2"][:len(u["angles"])]
                ir = flow(n, [block([dict(u, angles=angles)])], 0)
                result = lower(ir, "forte", labels=labels)
                p = result["program"]
                self.assertEqual(result["constraints"]["status"], 0)
                self.assertEqual(len(p["flow"]["blocks"][0]["ops"]), len(p["origins"][0]))
                physical = pulses(result["terminal"], p["flow"]["qubits"])
                assert_embedded(physical, reference(ir), labels)

    def test_partial_interactions(self):
        """One ZZ through part of a turn replaces two entanglers (issue #185)."""
        from llvqm.ionq import CODEC, write
        from llvqm.artifacts import verify
        for angle in ["pi/4", "-pi/3", "pi/2", "3*pi", "29*pi/8", "1/7", "-22/7+pi/5"]:
            for ops in ([op("cx", 0, 1), op("rz", 1, angles=[angle]), op("cx", 0, 1)],
                        [op("cp", 1, 0, angles=[angle])]):
                with self.subTest(angle=angle, ops=len(ops)):
                    ir = flow(2, [block(ops)], 0)
                    result = lower(ir, "forte", labels=[1, 0])
                    p = result["program"]
                    zz = [u for u in result["terminal"]["pulses"] if u["name"] == "zz"]
                    self.assertLessEqual(len(zz), 1)
                    self.assertTrue(all(0 <= radians(u["angles"][0]) <= np.pi/2 for u in zz))
                    n = p["flow"]["qubits"]
                    assert_embedded(pulses(result["terminal"], n), reference(ir), [1, 0])
                    verify(p, CODEC, write(p))
        qft = flow(5, [block([u for i in range(5) for u in
                              [op("h", i)] + [op("cp", j, i, angles=[f"pi/{2**(j-i)}"])
                                              for j in range(i+1, 5)]])], 0)
        tape = lower(qft, "forte")["terminal"]
        self.assertEqual(sum(u["name"] == "zz" for u in tape["pulses"]), 10)

    def test_joined_pulses(self):
        from llvqm.metrics import device_metrics
        for seed in range(12):
            with self.subTest(seed=seed):
                ir = random_circuit(seed)
                separate, joined = (lower(ir, "forte", rules=rules) for rules in (2, 3))
                before, after = (device_metrics("forte", r["program"]["flow"]) for r in (separate, joined))
                self.assertLessEqual(after["two_qubit"], before["two_qubit"])
                self.assertLess(after["pulses"], before["pulses"])
                p = joined["program"]
                self.assertEqual(len(p["flow"]["blocks"][0]["ops"]), len(p["origins"][0]))
                assert_embedded(pulses(joined["terminal"], p["flow"]["qubits"]), reference(ir), [0, 1])

    def test_relative_phase(self):
        for angle in ["pi/2", "3*pi", "1/7"]:
            ir = flow(1, [block([op("u3", 0, angles=[angle, "0", "0"])])], 0)
            result = lower(ir, "forte")
            p = result["program"]
            n = p["flow"]["qubits"]
            actual = pulses(result["terminal"], n)
            state = np.array([1, 1j, -1, -1j])/2
            J = np.eye(1 << n)[:, :2]
            control = np.concatenate([J @ state[:2], actual @ J @ state[2:]])
            expected = np.concatenate([state[:2], reference(ir) @ state[2:]])
            np.testing.assert_allclose(control, np.kron(np.eye(2), J) @ expected, atol=1e-12)

    def test_optional_wire_exact_operator(self):
        # Compare every column, including its phase and the restored spare in the middle.
        labels = [0, 2, 3]
        ir = flow(3, [block([op("h", 1), op("cx", 0, 1), op("barrier", 0),
                             op("cx", 2, 1)])], 0)
        for spare in (False, True):
            result = lower(ir, "forte", labels=labels, phase_spare=spare)
            self.assertEqual(result["allocation"]["wire"], 1 if spare else None)
            assert_embedded(pulses(result["terminal"], 4), reference(ir), labels)

    def test_data_only(self):
        for name, n, u in [("forte", 3, op("cx", 0, 1)),
                           ("forte", 3, op("u3", 0, angles=["pi/2", "0", "0"])),
                           ("kingston", 4, op("t", 2))]:
            ir = flow(n, [block([u])], 0)
            result = lower(ir, name, alternate=True)
            p = result["program"]
            self.assertIsNone(p["ancilla"])
            unitary = pulses(result["terminal"], n) if name == "forte" else native_matrix(p["flow"])
            np.testing.assert_allclose(unitary, reference(ir), rtol=0, atol=2e-12)

    def test_reject(self):
        for op2 in [op("measure", 0, slot=1), op("x", 0), op("reset", 0)]:
            with self.assertRaises(RouteError):
                lower(flow(1, [block([op("measure", 0), op2], [0])], 1), "forte")
        result = lower(load(ROOT / "examples/bell.llq"), "forte")
        p = copy.deepcopy(result["program"])
        zz = next(u for u in p["flow"]["blocks"][0]["ops"] if u["name"] == "zz")
        zz["angles"] = ["3*pi/4"]
        tape = copy.deepcopy(result["terminal"])
        next(u for u in tape["pulses"] if u["name"] == "zz")["angles"] = ["3*pi/4"]
        with self.assertRaisesRegex(Error, "ZZ"):
            check_native(p, tape, profile("forte"))
        with self.assertRaisesRegex(UnknownCapability, "exceeds eight"):
            lower(flow(9, [block([op("p", 0, angles=["pi/128"])])], 0), "forte")
        with self.assertRaisesRegex(Error, "spare wire"):
            lower(flow(36, [block([op("p", 0, angles=["1/5"])])], 0), "forte")
