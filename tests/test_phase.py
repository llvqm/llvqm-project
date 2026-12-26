import unittest

from llvqm.core import Error, block, flow, instruction as op, kernel


def u3(t):
    return op("u3", 0, angles=[t, "0", "0"])


def plan(*ops, device="forte", n=1, capacity=2, initial=True, labels=None):
    circuit = flow(n, [block([*ops, op("measure", 0)], [0])], 1)
    return kernel(circuit, "phasePlan", device=device, capacity=capacity, initialZero=initial,
                  placement=labels)


class Phase(unittest.TestCase):
    def test_allocation(self):
        self.assertIsNone(plan(op("x", 0), initial=False, capacity=1)["allocation"]["wire"])
        cancelled = plan(u3("pi/2"), u3("-pi/2"), initial=False, capacity=1)
        self.assertEqual(cancelled["residuals"], ["0"])
        self.assertIsNone(cancelled["allocation"]["wire"])
        quarter = plan(u3("pi/2"))
        self.assertEqual(quarter["allocation"]["wire"], 1)
        self.assertEqual(quarter["requiresAuxiliary"], [True])
        self.assertEqual(quarter["residuals"], ["-pi/4"])
        self.assertEqual(quarter["corrections"], [[op("gpi", 1, angles=["0"]),
                                                   op("gpi", 1, angles=["pi/4"])]])
        # A third data wire changes the determinant bound. Failure to
        # synthesize a permitted scalar must not trigger a fourth wire.
        wide = plan(u3("pi/2"), n=3, capacity=3)
        self.assertIsNone(wide["allocation"]["wire"])
        self.assertEqual(wide["requiresAuxiliary"], [False])

    def test_sparse_capacity(self):
        # Only occupied labels should affect the amount of work.
        for labels, expected in [([0], 1), ([37], 0), ([1, 0, 37, 2], 3)]:
            result = plan(u3("1/7"), n=len(labels), capacity=10**12, labels=labels)
            self.assertEqual(result["allocation"]["wire"], expected)

    def test_reuse(self):
        case = plan(u3("pi/2"), op("barrier", 0), u3("1/7"), labels=[1])
        self.assertEqual(case["allocation"]["wire"], 0)
        self.assertEqual(case["requiresAuxiliary"], [True, True])
        self.assertEqual([p["wires"] for run in case["corrections"] for p in run], [[0]]*4)
        with self.assertRaisesRegex(Error, "spare wire"):
            plan(u3("pi/2"), capacity=1)
        with self.assertRaisesRegex(Error, "initialization"):
            plan(u3("pi/2"), initial=False)
        with self.assertRaisesRegex(Error, "duplicate"):
            plan(u3("pi/2"), n=2, labels=[1, 1])

    def test_zero_debt_runs_need_no_auxiliary_pulses(self):
        from llvqm.native import lower
        fence = op("barrier", 0)
        gates = [op("t", 0), fence, op("x", 0), fence, op("s", 0), op("sdg", 0)]
        for device, count in [("kingston", 1), ("forte", 2)]:
            with self.subTest(device=device):
                self.assertEqual(list(map(len, plan(*gates, device=device)["corrections"])),
                                 [count, 0, 0])
                ir = flow(1, [block(gates + [op("measure", 0)], [0])], 1)
                phase = lower(ir, device)["phase"]
                self.assertEqual((phase["runs"], phase["corrected"], phase["gates"]), (3, 1, count))

    def test_exact_thresholds(self):
        for device in ["kingston", "h2"]:
            self.assertIsNone(plan(u3("pi/2"), device=device)["allocation"]["wire"])
            exact = plan(op("p", 0, angles=["pi/2+1/1000000000000000000000"]), device=device)
            self.assertEqual(exact["allocation"]["wire"], 1)
            self.assertEqual(exact["corrections"][0][0]["name"], "rz")

    def test_coherent_expansion(self):
        from llvqm.native import lower
        cp = op("cp", 0, 1, angles=["pi/4"])
        ops = [op("h", q) for q in range(5)] + [cp]*8
        # Forte joins the interactions on one pair, up to its largest angle.
        for device, count in (("kingston", 16), ("forte", 2), ("h2", 16)):
            with self.subTest(device=device):
                base = plan(*ops, device=device, n=5, capacity=6)
                self.assertEqual(len(base["residuals"]), 1)
                self.assertIsNone(base["allocation"]["wire"])
                result = lower(flow(5, [block(ops)], 0), device)
                actual = result["program"]["flow"]["blocks"][0]["ops"]
                self.assertFalse(any(u["name"] == "barrier" for u in actual))
                self.assertEqual(sum(len(u["wires"]) == 2 for u in actual), count)
                self.assertEqual(result["phase"]["runs"], 1)
                self.assertEqual(result["phase"]["two_qubit"], 0)
        # Authored fences still split the run, even on the same two wires.
        barrier = op("barrier", 0, 1)
        self.assertEqual(plan(cp, barrier, cp, device="kingston", n=5, capacity=6)["residuals"],
                         ["pi/16", "pi/16"])
        ir = flow(2, [block([cp, barrier, cp])], 0)
        for action, count in [("expand", 1), ("kingston", 5)]:
            gates = kernel(ir, action)["blocks"][0]["ops"]
            self.assertEqual([op for op in gates if op["name"] == "barrier"], [barrier]*count)

    def test_controlled_superposition(self):
        import numpy as np
        # Independent matrix test using the two axes from the generated plan.
        pulses, = plan(u3("pi/2"))["corrections"]
        aux = np.eye(2, dtype=complex)
        for pulse in pulses:
            axis = {"0": 0, "pi/4": np.pi/4}[pulse["angles"][0]]
            aux = np.array([[0, np.exp(-1j*axis)], [np.exp(1j*axis), 0]]) @ aux
        ry = np.array([[1, -1], [1, 1]]) / np.sqrt(2)
        logical = np.exp(-1j*np.pi/4) * ry
        J = np.kron(np.eye(2), [[1], [0]])
        np.testing.assert_allclose(np.kron(ry, aux) @ J, J @ logical, atol=1e-15)
        state = np.array([1, -1j, 1j, -1])/2
        expected = np.concatenate([state[:2], logical @ state[2:]])
        embedded = np.concatenate([J @ state[:2], np.kron(ry, aux) @ J @ state[2:]])
        np.testing.assert_allclose(embedded, np.kron(np.eye(2), J) @ expected, atol=1e-15)
