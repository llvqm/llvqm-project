"""Check the optional CUDA-Q source contract without installing an SDK."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

import llvqm as l
from llvqm.core import ROOT, block, flow, instruction as op


def circuit(*ops, n=2, output=(), params=()):
    return flow(n, [block(ops, output)], len(output), params=params)


def vocabulary():
    ops = [op(g, 0) for g in "id x y z h s sdg t tdg sx".split()]
    ops += [op(g, 0, angles=["pi/4"]) for g in "rx ry rz p".split()]
    ops += [op(g, 0, angles=["pi/4", "-pi/2", "pi"]) for g in ("U", "u3")]
    ops += [op("gphase", angles=["pi/2"])]
    ops += [op(g, 0, 1) for g in "cx cy cz ch swap".split()]
    ops += [op(g, 1, 0, angles=["pi/4"]) for g in "crx cry crz cp".split()]
    ops += [op("cu", 0, 1, angles=["pi/2", "pi/4", "pi/8", "pi/16"]),
            op("ccx", 0, 1, 2), op("cswap", 1, 2, 0)]
    return circuit(*ops, n=3)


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
            self.assertEqual(text.count("  h(q["), 3*n)
            self.assertEqual(text.count("  t(q["), 6*n)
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
        text = l.export(vocabulary(), "cudaq").decode()
        self.assertIn("x<cudaq::ctrl>(q[0], q[1], q[2])", text)
        self.assertIn("ry<cudaq::ctrl>", text)
        self.assertIn("r1(((1.0 / 16.0) * M_PI), q[0]);", text)
        ts = l.export(circuit(op("u3", 1, angles=["pi/4", "pi/2", "pi/8"])), "cudaq")
        self.assertEqual(ts.count(b"x(q[0]);"), 6)
        self.assertIn(b"(-1.0 / 16.0)", ts)
        phase = l.export(circuit(op("gphase", angles=["pi"])), "cudaq")
        self.assertEqual(phase.count(b"r1("), 2)
        self.assertEqual(phase.count(b"x(q[0]);"), 2)

    def test_refusals(self):
        named = circuit(op("x", 0))
        named["coefficients"]["name"] = "unspecified"
        dynamic = flow(1, [block([]), block([]), block([op("measure", 0)], test=0, one=1)], 0)
        for ir, reason in [(named, "complex"), (dynamic, "feedback"),
                           (circuit(n=0), "1 to 20"), (circuit(n=21), "1 to 20"),
                           (circuit(op("reset", 0)), "reset"),
                           (circuit(op("barrier", 0)), "barrier"),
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
