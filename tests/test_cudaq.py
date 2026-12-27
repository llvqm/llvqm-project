"""Check the optional CUDA-Q source contract without installing an SDK."""
import importlib.util
import json
from pathlib import Path
from unittest.mock import patch
import subprocess
import tempfile
import unittest

import llvqm as l
from llvqm.core import ROOT, block, flow, instruction as op


def circuit(*ops, n=2, output=(), params=()):
    return flow(n, [block(ops, output)], len(output), params=params)


spec = importlib.util.spec_from_file_location("cudaq_check", ROOT/"ci/check_cudaq.py")
check = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check)


class SimulatorCheck(unittest.TestCase):
    def test_unavailable_is_separate_from_failure(self):
        with patch.object(check.shutil, "which", return_value=None):
            self.assertEqual(check.assess("qpp-cpu")["status"], "unavailable")
        with patch.object(check.shutil, "which", return_value="/sdk/nvq++"):
            with patch.object(check, "invoke", side_effect=["test compiler", "qpp-cpu"]):
                self.assertEqual(check.assess("nvidia")["status"], "unavailable")
            with patch.object(check, "invoke", side_effect=ValueError("broken compiler")):
                self.assertEqual(check.assess("qpp-cpu")["status"], "failed")

    def test_complex_reference_and_mutations(self):
        positive = check.QFT
        for wrong in ([x.conjugate() for x in positive],
                      [positive[0], positive[2], positive[1], positive[3]]):
            self.assertEqual(list(map(abs, wrong)), list(map(abs, positive)))
            with self.assertRaisesRegex(ValueError, "ordered amplitude"):
                check.compare(wrong, positive)
        lines = "amplitude 0 0 0\namplitude 1 1 0\namplitude 2 0 0\namplitude 3 0 0\n"
        args = (check.basis(2, 1), {"10": "01"})
        self.assertEqual(check.validate("reversed", lines+"sample 10 01 1024", *args)["maximumError"], 0)
        for bad in ("sample 10 10 1024", "sample 01 01 1024", "sample 10 01 1023",
                    "amplitude 0 0 0\nsample 10 01 1024", "amplitude 2 nan 0"):
            with self.assertRaises(ValueError):
                check.validate("reversed", lines+bad, *args)


class Source(unittest.TestCase):
    def test_order_and_entry_points(self):
        ir = flow(2, [
            block([op("measure", 0, slot=3)], [5, 3, -2, -1, 3]),
            block([op("x", 0), op("measure", 1, slot=5)], test=-2)
        ], 5, registers=[dict(name="lo", width=2), dict(name="hi", width=3)])
        text = l.export(ir, "cudaq").decode()
        self.assertIn("x(q[0]);", text)
        self.assertNotIn("mz(", text.split("void llvqm_read")[0])
        self.assertIn("raw.at(1), raw.at(0), '1', '0', raw.at(0)", text)
        self.assertIn("state.amplitude(basis)", text)
        self.assertIn("basis[k] = (i >> k) & 1", text)
        self.assertNotIn("swap(", text)
        self.assertEqual(text.count("mz("), 1)

    def test_ordinary_optimization_and_explicit_binding(self):
        ir = circuit(op("x", 1), op("x", 1), op("cp", 1, 0, angles=["theta"]),
                     params=["theta"])
        with self.assertRaisesRegex(l.Error, "bindings"):
            l.export(ir, "cudaq")
        text = l.export(ir, "cudaq", [["theta", "pi/4"]]).decode()
        self.assertNotIn("x(q[1])", text)
        self.assertIn("r1<cudaq::ctrl>(((1.0 / 4.0) * M_PI), q[1], q[0]);", text)
        self.assertNotIn("theta", text)

    def test_family_stage_and_binding(self):
        source = ROOT/"examples/phase-family.llq"
        for n in (4, 8):
            payload = ",".join(["true"] + ["false"]*(n-1))
            entry = f"measured {n} #v[{payload}] with stage 3 {n}"
            ir = l.load(source, entry)
            text = l.export(ir, "cudaq").decode()
            self.assertIn("llvqm.dyadic/3", text)
            # Each pair of adjacent T gates folds to S before C++ emission.
            self.assertEqual(sum(op["name"] == "t" for op in ir["blocks"][0]["ops"]), 6*n)
            self.assertNotIn("  t(q[", text)
            gates = [line.strip() for line in text.splitlines() if line.startswith(("  h(q[", "  s(q["))]
            self.assertEqual(gates, [f"{g}(q[{i}]);" for i in range(n) for g in "sh"*3])
            self.assertIn(f"cudaq::qvector q({n});", text)
            self.assertIn(f"raw.at({n-1})", text)
        ir["params"] = ["a"]
        ir["blocks"][0]["ops"][:0] = [op("rz", 0, angles=[v]) for v in ("a", "-a")]
        with self.assertRaisesRegex(l.Error, "unsupported angle in dyadic stage 3"):
            l.export(ir, "cudaq", [["a", "pi/4"]])
        self.assertNotIn(b"rz(", l.export(ir, "cudaq", [["a", "pi/2"]]))
        ir["coefficients"]["equations"] = []
        with self.assertRaisesRegex(l.Error, "involution"):
            l.export(ir, "cudaq", [["a", "pi/2"]])

    def test_vocabulary_and_scalars(self):
        text = l.export(check.vocabulary(), "cudaq").decode()
        self.assertIn("x<cudaq::ctrl>(q[0], q[1], q[2])", text)
        self.assertIn("ry<cudaq::ctrl>", text)
        self.assertIn("r1(((1.0 / 16.0) * M_PI), q[0]);", text)
        ts = l.export(circuit(op("u3", 1, angles=["pi/4", "pi/2", "pi/8"])), "cudaq")
        self.assertEqual(ts.count(b"x(q[0]);"), 6)
        self.assertIn(b"(-1.0 / 16.0)", ts)
        phase = l.export(circuit(op("gphase", angles=["pi"])), "cudaq")
        self.assertEqual(phase.count(b"r1("), 2)
        self.assertEqual(phase.count(b"x(q[0]);"), 2)

    def test_exact_periods_before_cpp_emission(self):
        def emit(gate, *angles):
            wires = [0, 1] if gate in ("crz", "cu") else [0]
            return l.export(circuit(op(gate, *wires, angles=angles)), "cudaq")

        huge = f"{2**53}*pi"
        for residual in ("0", "1"):
            self.assertEqual(emit("rz", huge + "+" + residual), emit("rz", residual))
        self.assertNotEqual(emit("crz", "2*pi"), emit("crz", "4*pi"))
        self.assertEqual(emit("crz", "4*pi"), emit("crz", "0"))
        self.assertEqual(emit("cu", "4*pi", "2*pi", "2*pi", "2*pi"),
                         emit("cu", "0", "0", "0", "0"))
        self.assertEqual(emit("u3", "2*pi", "4*pi", "4*pi"), emit("u3", "0", "0", "0"))
        self.assertNotEqual(emit("u3", "0", "2*pi", "0"), emit("u3", "0", "0", "0"))
        with self.assertRaisesRegex(l.Error, "large radians"):
            emit("rz", f"{2**53}+pi")

    def test_barriers_fence_optimization_but_emit_no_gate(self):
        ir = circuit(op("x", 0), op("barrier", 0, 1), op("x", 0),
                     op("measure", 0), op("barrier", 0), output=[0])
        text = l.export(ir, "cudaq")
        self.assertEqual(text.count(b"x(q[0]);"), 2)
        self.assertIn(b"raw.at(0)", text)
        self.assertNotIn(b"barrier", text)

    def test_refusals(self):
        named = circuit(op("x", 0))
        named["coefficients"]["name"] = "unspecified"
        dynamic = flow(1, [block([]), block([]), block([op("measure", 0)], test=0, one=1)], 0)
        for ir, reason in [(named, "complex"), (dynamic, "feedback"),
                           (circuit(n=0), "1 to 20"), (circuit(n=21), "1 to 20"),
                           (circuit(op("reset", 0)), "reset"),
                           (circuit(op("measure", 0), op("x", 1), op("x", 1)), "terminal"),
                           (circuit(op("rz", 0, angles=["pi/3"])), "dyadic"),
                           (circuit(op("p", 0, angles=["1/18014398509481984"])), "dyadic")]:
            with self.subTest(reason=reason), self.assertRaisesRegex(l.Error, reason):
                l.export(ir, "cudaq")
        for kwargs in ({"global_phase": "projective"}, {"target": "ibm-kingston-composer-v1"},
                       {"consumer": "standard"}, {"version": "3.1"}):
            with self.assertRaises(l.Error):
                l.export(circuit(), "cudaq", **kwargs)

    def test_explicit_cli_and_no_output_on_failure(self):
        with tempfile.TemporaryDirectory() as tmp:
            src, dst = Path(tmp)/"in.llqir", Path(tmp)/"out.cpp"
            src.write_text(json.dumps(circuit(op("h", 1))))

            def invoke(*args):
                return subprocess.run([ROOT/"bin/llvqm", "export", src, *args],
                                      capture_output=True, text=True)

            self.assertEqual(json.loads(invoke().stdout)["format"], "llvqm.ir/1")
            for args in (("--to", "cudaq", "--global-phase", "projective"), (),
                         ("--to", "cudaq", "--consumer", "standard")):
                failed = invoke(*args, "-o", dst)
                self.assertNotEqual(failed.returncode, 0)
                self.assertFalse(dst.exists())
                self.assertEqual(failed.stdout, "")
            result = invoke("--to", "cudaq", "-o", dst)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("llvqm_apply", dst.read_text())
            src.write_text(json.dumps(circuit(op("reset", 0))))
            old = dst.read_bytes()
            self.assertNotEqual(invoke("--to", "cudaq", "-o", dst).returncode, 0)
            self.assertEqual(dst.read_bytes(), old)


class ControlSource(unittest.TestCase):
    def test_control_frequencies(self):
        expected = {"00": .5, "11": .5}
        good = "sample 00 514\nsample 11 510\n"
        self.assertEqual(check.validate_control(good, expected), {"00": 514, "11": 510})
        for text in (good.replace("00", "01"), good.replace("510", "500"),
                     good + good, "sample 00 1024\n"):
            with self.assertRaises(ValueError):
                check.validate_control(text, expected)

    def test_direct_kernel(self):
        from test_control_ir import HIT
        ir = json.loads(HIT.read_text())
        text = l.export(ir, "cudaq").decode()
        self.assertIn("llvqm_control(bool port0)", text)
        self.assertIn("std::vector<bool> out(1)", text)
        self.assertIn("cudaq::run(shots, llvqm_control, port0)", text)
        self.assertNotIn("cudaq::sample", text)
        self.assertNotIn("get_state", text)
        self.assertEqual(text.count("mz(q[0])"), 1)
        self.assertLess(text.index("while ("), text.index("mz("))
        self.assertNotIn("port0", l.export(ir, "cudaq", inputs={"want": False}).decode())

    def test_angles_and_layout(self):
        from test_control_feedback import single, gate, measure
        p = single(gate("rx", 0, angles=["theta"]), dict(op="barrier", wires=[0]),
                   gate("cu", 1, 0, angles=["1/3", "pi/5", "1", "pi/2"]),
                   gate("u3", 1, angles=["0", "1/3", "-pi/7"]), measure("answer", 1),
                   bits=["answer"], width=2)
        p["params"] = ["theta"]
        with self.assertRaisesRegex(l.Error, "block 7, instruction 0.*theta"):
            l.export(p, "cudaq")
        cpp = l.export(p, "cudaq", bindings={"theta": "1/3"}).decode()
        self.assertIn("rx(3.33333333333333315e-01, q[0]);", cpp)
        self.assertIn("ry<cudaq::ctrl>", cpp)
        self.assertNotIn("barrier(", cpp)
        self.assertNotIn("theta", cpp)
        self.assertIn("cudaq::qvector q(1)", l.export(
            single(gate("gphase", angles=["pi"]), width=0), "cudaq").decode())

    def test_cli(self):
        from test_control_ir import CLI, PARITY
        with tempfile.TemporaryDirectory() as d:
            out = Path(d)/"control.cpp"
            cmd = [CLI, "export", PARITY, "--to", "cudaq", "-o", out]
            out.write_text("keep")
            p = subprocess.run(cmd, text=True, capture_output=True, timeout=30)
            self.assertEqual(p.returncode, 1)
            self.assertIn("unbounded Nat", p.stderr)
            self.assertEqual(out.read_text(), "keep")
            p = subprocess.run(cmd + ["--input-bits", "12"], text=True, capture_output=True, timeout=30)
            self.assertEqual(p.returncode, 0, p.stderr)
            self.assertIn("port0 > 4095ULL", out.read_text())
