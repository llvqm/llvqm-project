import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import llvqm as l
from llvqm.core import ROOT, block, flow, instruction as op
from llvqm.physical import check_physical
from llvqm.qir import parse, verify_generated
from llvqm.qiskit_io import read

TARGET = "ibm-kingston-composer-v1"


def all_gates():
    ops = []
    for name in "id x y z h s sdg t tdg sx rx ry rz p U u3 gphase cx cy cz ch swap crx cry crz cp cu ccx cswap".split():
        n = 0 if name=="gphase" else 3 if name in ("ccx","cswap") else 2 if name[0]=="c" or name=="swap" else 1
        k = 4 if name=="cu" else 3 if name in ("U","u3") else int(name in "rx ry rz p gphase crx cry crz cp".split())
        ops.append(op(name,*range(n),angles=["pi/3"]*k))
    ops.extend(op("measure",i,slot=i) for i in range(3))
    return flow(3,[block(ops,[0,1,2])],3,[dict(name="flag",width=1),dict(name="value",width=2)])


def feedback_chain(rounds):
    blocks = [block([op("measure", 1, slot=rounds)], [rounds])]
    for slot in reversed(range(rounds)):
        join = len(blocks)-1
        blocks.append(block([op("x", 1)], test=-2, one=join, zero=join))
        blocks.append(block([op("h", 0), op("measure", 0, slot=slot)],
                            test=slot, one=join+1, zero=join))
    return flow(2, blocks, 1)


class Targets(unittest.TestCase):
    def test_long_feedback_roundtrip(self):
        ir = feedback_chain(1000)
        for fmt in ("qasm", "qpy"):
            with self.subTest(fmt=fmt):
                restored = l.kernel(read(l.export(ir, fmt), fmt))
                self.assertEqual(restored["blocks"], ir["blocks"])

    def test_repeated_bits_and_shared_assignments(self):
        from unittest.mock import patch
        header = "OPENQASM 3.0; qubit[12] q; bit[2] c; c[0] = measure q[0]; c[1] = 0;"
        branch = "if (c[0]) { c[1] = 1; }"
        ir = l.kernel(read((header + branch * 10 + "x q;").encode(), "qasm"))
        self.assertEqual(len(ir["blocks"]), 3)
        self.assertEqual(sum(len(b["ops"]) for b in ir["blocks"]), 25)
        self.assertEqual({b["output"][1] for b in ir["blocks"] if b["test"] == -1}, {-1, -2})
        shared = "if (c[0]) { c[1] = 1; } else { c[1] = 1; }"
        ir = l.kernel(read((header + shared + "x q;").encode(), "qasm"))
        self.assertEqual(sum(len(b["ops"]) for b in ir["blocks"]), 13)
        # Small budget, distinct result paths. The common suffix must be
        # charged for each path even though the AST produced it only once.
        with patch("llvqm.qasm_static.EXPANSION_LIMIT", 90):
            separate = "c[0] = measure q[0]; " + branch
            with self.assertRaisesRegex(l.Error, "expansion limit"):
                read((header + separate * 6 + "x q;").encode(), "qasm")

    def test_branch_local_bit_updates(self):
        def branches(code):
            src = "OPENQASM 3; qubit q; bit m; output bit[2] c; m = measure q; c[0] = 0;"
            return l.kernel(read((src + code + "x q;").encode(), "qasm"))["blocks"]

        # Both arms have the same effect, despite the extra temporary write.
        joined = branches("if (m) { c[0] = 1; c[1] = c[0]; c[0] = 0; } else { c[1] = 1; }")
        self.assertEqual(joined[-1]["one"], joined[-1]["zero"])
        self.assertEqual(joined[0]["output"], [-1, -2])
        # A measurement prevents a straight-line join. Undo both the partial
        # trial and the full first arm before visiting the second arm.
        split = branches("if (m) { c[0] = 1; c[0] = 1; c[1] = measure q; } else { c[1] = c[0]; }")
        self.assertEqual(split[split[-1]["one"]]["output"], [-2, 1])
        self.assertEqual(split[split[-1]["zero"]]["output"], [-1, -1])
        with self.assertRaisesRegex(l.Error, "not defined on every path"):
            branches("if (m) { c[1] = 1; }")

    def test_copied_operations_are_charged_by_size(self):
        from llvqm.core import SIZE_LIMIT
        source = """OPENQASM 3.0;
qubit[%d] q;
bit[13] c;
output bit o;
o = 0;
for int i in [0:12] { c[i] = measure q[i]; if (c[i]) { o = c[i]; } }
%s"""
        wires = lambda ir: sum(len(op["wires"]) for b in ir["blocks"] for op in b["ops"])
        self.assertLess(wires(read((source % (20, "barrier q;")).encode(), "qasm")), SIZE_LIMIT)
        digits = "0." + "123456789"*220
        for width, tail in [(1000, "barrier q;"), (13, f"U({digits},{digits},{digits}) q[0];")]:
            with self.subTest(width=width), self.assertRaisesRegex(l.Error, "expansion limit"):
                read((source % (width, tail)).encode(), "qasm")
        # Ordinary programs of the same size fit, whether written out or register-wide.
        gate = "U(-0.12345678901234567,1.2345678901234567,-2.1234567890123456) q;"
        for qubits, count, limit in [(1, 300, 10_000), (100, 480, SIZE_LIMIT)]:
            with self.subTest(qubits=qubits), patch("llvqm.core.SIZE_LIMIT", limit):
                [only] = read(f"OPENQASM 3.0; qubit[{qubits}] q;{gate*count}".encode(), "qasm")["blocks"]
                self.assertEqual(len(only["ops"]), 2*qubits*count)

    def test_wide_barrier_and_duplicate_operand(self):
        ir = read(b"OPENQASM 3.0; qubit[40000] q; barrier q;", "qasm")
        l.kernel(ir)
        ir["blocks"][0]["ops"][0]["wires"] = [0, 1, 2, 3, 1]
        with self.assertRaisesRegex(l.Error, "repeated operand"):
            l.kernel(ir)

    def test_reserved_parameters(self):
        from qiskit import qasm3

        params = ["x", "rz", "U", "input", "float", "measure", "tau", "τ", "CX", "u3",
                  "true", "im", "a·b", "a٩", "a\u0301", "sin", "cos", "arctan", "sqrt", "mod",
                  "popcount", "sizeof", "llvqm_param_0", "q", "x2", "theta"]
        expr = "-x+2*rz/3+" + "+".join(params[2:]) + "+pi/4"
        ir = flow(1, [block([op("x", 0), op("rz", 0, angles=[expr]),
                             op("measure", 0)], [0])], 1, params=params)
        for consumer in ("ibm-composer-v1", "standard"):
            source = l.export(ir, "qasm", consumer=consumer)
            self.assertIn(b"// llvqm.params ", source)
            self.assertEqual(l.kernel(read(source, "qasm")), ir)
            if consumer == "ibm-composer-v1":
                names = {p.name for p in qasm3.loads(source.decode()).parameters}
                self.assertEqual(len(names), len(params))
                self.assertTrue(set(params[-4:]) <= names)
                stripped = b"\n".join(s for s in source.splitlines() if not s.startswith(b"//"))
                self.assertEqual(set(l.kernel(read(stripped, "qasm"))["params"]), names)
        for damaged in [source.replace(b'"x"', b'"rz"'), source.replace(b'"x"', b'"x+pi"'),
                        source.replace(b'"x"', b'42'), source.replace(b'"x"', b'"pi"')]:
            with self.assertRaisesRegex(l.Error, "parameter metadata"):
                read(damaged, "qasm")

    def test_decimal_spans_and_limits(self):
        isa = dict(llvqm_isa=1, name="test", qubits=3, instructions=[
            dict(name="rzz", arity=2, parameters=1, bounds=[["0", "pi/2"]], operands=[[1, 2]])])
        for sep in ("\f", "\r", "\u2028", "\u2029"):
            comment = f"// notes{sep}// other\n"
            physical = "OPENQASM 3.0;\n" + comment + "//  0.5\nrzz(3.0) $1, $2;"
            self.assertEqual(check_physical(physical, isa)["status"], 1)
            logical = "OPENQASM 3.0;\nqubit q;\n" + comment + "// 0.25\nrx(3.0) q;"
            self.assertEqual(read(logical.encode(), "qasm")["blocks"][0]["ops"][0]["angles"], ["3"])
        for value in ("1e2049", "1e-2049", "1e2_049", "0."+"0"*2048):
            with self.assertRaisesRegex(l.Error, "decimal literal"):
                check_physical(f"OPENQASM 3.0;\nrzz({value}) $1, $2;", isa)
            with self.assertRaisesRegex(l.Error, "decimal literal"):
                read(f"OPENQASM 3.0;\nqubit q; rx({value}) q;".encode(), "qasm")

    def test_intermediate_angle_limit_and_rational_factors(self):
        for expr in ("1e2048*1e2048*1e2048", "1e-2048*1e-2048*1e-2048"):
            with self.assertRaisesRegex(l.Error, "intermediate angle"):
                read(f"OPENQASM 3.0; qubit q; rx({expr}) q;".encode(), "qasm")
        for angle in ("2/3*pi", "pi*2/3", "0.5*pi", "1e+3+pi"):
            ir = flow(1, [block([op("rx", 0, angles=[angle])])], 0)
            self.assertEqual(l.kernel(read(l.export(ir, "qasm"), "qasm"), "lower"),
                             l.kernel(ir, "lower"))

    def test_small_and_large_angles_stay_exact_and_finite(self):
        import math
        from qiskit import qasm3
        third = 1e305/3*math.pi
        for angle, value in [("1e-309", 1e-309), ("1e-320", 1e-320), ("3e-310*pi", 3e-310*math.pi),
                             ("1e-309/3", 1e-309/3), ("1e305/3*pi", third), ("-1e305/3*pi", -third)]:
            with self.subTest(angle=angle):
                ir = flow(1, [block([op("rx", 0, angles=[angle])])], 0)
                source = l.export(ir, "qasm")
                self.assertEqual(l.kernel(read(source, "qasm"), "bind"), l.kernel(ir, "bind"))
                [param] = qasm3.loads(source.decode()).data[0].operation.params
                self.assertTrue(math.isclose(param, value, rel_tol=1e-14, abs_tol=1e-323), param)

    def test_digit_separators_force_real_division(self):
        from qiskit import qasm3
        for angle in ("1_0/4", "2_5/1_0", "-1_0/4", "pi/2+1_0/4"):
            with self.subTest(angle=angle):
                ir = flow(1, [block([op("rx", 0, angles=[angle]), op("measure", 0)], [0])], 1)
                source = l.export(ir, "qasm", consumer="ibm-composer-v1")
                self.assertIn(b".0/", source)
                self.assertEqual(l.run(read(source, "qasm"), [.8]), l.run(ir, [.8]))
                if angle == "1_0/4":
                    self.assertEqual(qasm3.loads(source.decode()).data[0].operation.params, [2.5])

    def test_qasm_register_budgets_and_indices(self):
        from unittest.mock import patch
        with patch("llvqm.qiskit_io.MAX_WIDTH", 8):
            for text in ("qubit[5] q; qubit[4] r;", "qubit[5] q; bit[4] c;", "bit[9] c;"):
                with self.assertRaisesRegex(l.Error, "declared width"):
                    read(("OPENQASM 3.0; "+text).encode(), "qasm")
        with patch("llvqm.qasm_static.EXPANSION_LIMIT", 8):
            for text in ("reset q;", "barrier;", "barrier q;", "measure q;"):
                with self.assertRaisesRegex(l.Error, "expansion limit"):
                    read(("OPENQASM 3.0; qubit[9] q; "+text).encode(), "qasm")
        with self.assertRaisesRegex(l.Error, "unsupported reference"):
            read(b"OPENQASM 3.0; qubit q; bit c; c = measure q; if (c[0][0]) { x q; }", "qasm")
        with self.assertRaisesRegex(l.Error, "pragma"):
            check_physical('OPENQASM 3.0;\ninclude "stdgates.inc";\nbit[1] llvqm_out;\n'
                           'pragma foo\nllvqm_out[0] = 1;', TARGET)

    def test_invalid_qasm_and_lazy_qpy_errors(self):
        from qiskit.circuit.exceptions import CircuitError
        from unittest.mock import patch
        for source in (b"", b"// comment", b"OPENQASM 3.0;",
                       b"OPENQASM 3.0; qubit q; bit c; c = foo q;"):
            with self.subTest(source=source), self.assertRaises(l.Error):
                read(source, "qasm")
        payload = l.export(flow(1, [block([op("x", 0)])], 0), "qpy")
        from llvqm.qpy import _decode
        with patch("llvqm.qpy._convert", side_effect=CircuitError("invalid if_else width")):
            with self.assertRaisesRegex(l.Error, "invalid QPY"):
                _decode(payload, "private", "public")

    def test_native_qpy_writer(self):
        from qiskit import qpy
        from llvqm.core import DRIVER
        from test_control_export import swap, arithmetic, count_up

        for ir in (all_gates(), feedback_chain(5), swap(), arithmetic(), count_up()):
            control = ir["format"] == "llvqm.ir/2"
            args = ["--input-bits", "64"] if control else []
            cmd = [DRIVER, "export", "-", "--from", "llqir", "--to", "qpy", *args]
            with self.subTest(control=control, blocks=len(ir["blocks"])):
                p = subprocess.run(cmd, input=json.dumps(ir).encode(), capture_output=True, timeout=30)
                self.assertEqual(p.returncode, 0, p.stderr)
                actual, = qpy.load(io.BytesIO(p.stdout))
                ref, = qpy.load(io.BytesIO(l.export(ir, "qpy", input_bits=64 if control else None)))
                self.assertEqual(actual.metadata, ref.metadata)
                if not control:
                    self.assertEqual(actual, ref)
                    continue
                inputs = {"n": "5"} if ir["inputs"] else {}
                expected = l.run(ir, inputs=inputs)
                decoded = l.import_control(p.stdout, "qpy")
                got = l.run(decoded, inputs=inputs, max_steps=2000)
                for key in ("bits", "status", "draws"):
                    self.assertEqual(got.get(key), expected.get(key))

    def test_native_qpy_reader(self):
        from qiskit import qpy
        from llvqm.core import DRIVER

        samples = [("qpy", l.export(all_gates(), "qpy")),
                   ("qpy", l.export(feedback_chain(5), "qpy")),
                   ("qpy-ir2", l.export(json.loads((ROOT/"examples/parity-v2.llcir").read_text()),
                                       "qpy", input_bits=64))]
        for fmt, payload in samples:
            circuit, = qpy.load(io.BytesIO(payload))
            cmd = [DRIVER, "compile", "-", "--from", fmt]
            for version in sorted({13, qpy.common.QPY_VERSION}):
                with self.subTest(version=version, fmt=fmt):
                    data = io.BytesIO()
                    qpy.dump(circuit, data, version=version)
                    src = data.getvalue()
                    expected = l.import_control(src, "qpy") if fmt == "qpy-ir2" else l.kernel(read(src, fmt))
                    proc = subprocess.run(cmd, input=src, capture_output=True, timeout=30)
                    self.assertEqual(proc.returncode, 0, proc.stderr)
                    self.assertEqual(json.loads(proc.stdout), expected)
                    bad = subprocess.run(cmd, input=src[:-1], capture_output=True, timeout=30)
                    self.assertEqual((bad.returncode, bad.stdout), (1, b""))
                    self.assertIn(b"QPY", bad.stderr)

    def test_qpy_worker(self):
        from unittest.mock import patch
        from llvqm.qpy import _decode, _isolated, _limit_memory
        import resource

        ir = feedback_chain(2)
        payload = l.export(ir, "qpy")
        self.assertEqual(_isolated(payload, "llvqm_internal", "llvqm_out"),
                         _decode(payload, "llvqm_internal", "llvqm_out"))
        with patch("llvqm.qpy.subprocess.run") as run:
            run.return_value.returncode = -9
            with self.assertRaisesRegex(l.Error, "QPY reader.*memory"):
                _isolated(payload, "private", "public")
        unlimited = resource.RLIM_INFINITY
        with patch.object(resource, "getrlimit", return_value=(unlimited, unlimited)), \
                patch.object(resource, "setrlimit") as limit:
            _limit_memory()
            limit.assert_called_once_with(resource.RLIMIT_AS, (1024**3, unlimited))
        with patch.object(resource, "getrlimit", return_value=(512*1024**2, unlimited)), \
                patch.object(resource, "setrlimit") as limit:
            _limit_memory()
            limit.assert_not_called()

    def test_multi_bit_conditions(self):
        prefix = "OPENQASM 3.0; bit[2] c; c[0] = measure $0; c[1] = measure $1;\n"
        for n in (1, 2):
            src = prefix + f"if (c == {n}) {{ x $2; }}"
            report = check_physical(src, TARGET)
            self.assertEqual(report["status"], 3)
            self.assertTrue(any(f["line"] == 2 and "multi-bit" in f["message"]
                                for f in report["findings"]))
            self.assertEqual(check_physical(src + " rzz(-pi/4) $1, $2;", TARGET)["status"], 1)
        prefix = "OPENQASM 3.0; qubit[2] q; bit[2] c; bit[2] d; c = measure q;\n"
        for stmt in ("if (c == 2) { x q[0]; }", "if (c == 1) { x q[0]; }", "d = c;"):
            with self.assertRaisesRegex(l.Error, "line 2: expected a one-bit comparison"):
                read((prefix + stmt).encode(), "qasm")

    def test_qpy_registers_and_header(self):
        from qiskit import qpy
        from qiskit_aer import AerSimulator
        from unittest.mock import patch
        ops = [op("x", 0), op("measure", 0, slot=9), op("measure", 1, slot=17)]
        ir = flow(2, [block(ops, [17, 9])], 2)
        payload = l.export(ir, "qpy")
        qc, = qpy.load(io.BytesIO(payload))
        self.assertEqual([(r.name, len(r)) for r in qc.cregs], [("llvqm_out", 2)])
        self.assertNotIn("store", qc.count_ops())
        result = AerSimulator().run(qc, shots=8).result()
        self.assertTrue(result.results[0].metadata["measure_sampling"])
        self.assertEqual(result.get_counts(), {"10": 8})
        self.assertEqual(l.run(read(payload, "qpy"), [.2, .2])["bits"], [False, True])
        fallback = flow(2, [block(ops, [9, 9, -1])], 3)
        with patch("llvqm.qiskit_io.MAX_WIDTH", 7):
            fallback_data = l.export(fallback, "qpy")
        qc, = qpy.load(io.BytesIO(fallback_data))
        self.assertEqual(qc.num_clbits, 5)
        self.assertEqual(qc.count_ops()["store"], 3)
        self.assertEqual(l.run(read(fallback_data, "qpy"), [.2, .2])["bits"], [True, True, False])
        with patch("llvqm.qiskit_io.MAX_WIDTH", 3), self.assertRaisesRegex(l.Error, "width limit"):
            l.export(ir, "qpy")
        with patch("llvqm.qpy.MAX_WIDTH", 3), patch.object(qpy, "load", side_effect=AssertionError):
            with self.assertRaisesRegex(l.Error, "width limit"):
                read(payload, "qpy")
        for bad in (b"", b"garbage", payload[:20]):
            with self.assertRaisesRegex(l.Error, "QPY"):
                read(bad, "qpy")

    def test_qasm_pi_in_parameter_names(self):
        from qiskit import qasm3

        params = ["πtheta", "pitheta", "thetaπ", "aπb"]
        ops = [op("rx", 0, angles=["πtheta"]),
               op("ry", 0, angles=["pitheta+-thetaπ+2*aπb/3+π/4"]),
               op("rz", 0, angles=["-π+πtheta"])]
        source = l.export(flow(1, [block(ops)], 0, params=params), "qasm")
        circuit = qasm3.loads(source.decode())
        self.assertEqual({p.name for p in circuit.parameters}, set(params))
        restored = l.kernel(read(source, "qasm"))
        self.assertEqual(restored["params"], params)
        self.assertEqual([gate["angles"] for gate in restored["blocks"][0]["ops"]],
                         [["πtheta"], ["pitheta+-thetaπ+2*aπb/3+pi/4"], ["-pi+πtheta"]])

    def test_qasm_pi_in_decomposed_gates(self):
        for name in ("U", "u3"):
            with self.subTest(name=name):
                gate = op(name, 0, angles=["π+π2", "3*π/4", "-π2"])
                ir = flow(1, [block([gate])], 0, params=["π2"])
                source = l.export(ir, "qasm").decode()
                self.assertIn("ry(pi+π2)", source)
                phase = "rz" if name == "u3" else "p"
                self.assertIn(f"{phase}(3*pi/4)", source)
                self.assertIn(f"{phase}(-π2)", source)
                if name == "u3":
                    self.assertIn("p(-(pi+π2))", source)

    def assert_u_matrix(self, ir, expected):
        import numpy as np
        from qiskit import qasm3, qpy
        from qiskit.quantum_info import Operator

        def load_qpy(data):
            circuit, = qpy.load(io.BytesIO(data))
            return circuit

        for fmt in ("qpy", "qasm"):
            with self.subTest(fmt=fmt):
                data = l.export(ir, fmt)
                direct = load_qpy(data) if fmt == "qpy" else qasm3.loads(data.decode())
                restored = load_qpy(l.export(read(data, fmt), "qpy"))
                for circuit in (direct, restored):
                    np.testing.assert_allclose(Operator(circuit).data, expected, atol=1e-12, rtol=0)

    def test_qasm_u3_integer_phase(self):
        import cmath
        from qiskit.circuit.library import UGate

        large = 2**1023
        for angles, phase in [([1, 0, 0], -.5), ([0, -2, -1], 1.5), ([large, large, 0], -large)]:
            with self.subTest(angles=angles):
                ir = flow(1, [block([op("u3", 0, angles=map(str, angles))])], 0)
                self.assert_u_matrix(ir, cmath.exp(1j*phase) * UGate(*angles).to_matrix())

    def test_u3_phase_convention(self):
        import numpy as np
        from qiskit import qasm3
        from qiskit.quantum_info import Operator

        # The two gates give identical probabilities but different matrices.
        for gate, factor in [("U", 1), ("u3", -1j)]:
            ir = flow(1, [block([op(gate, 0, angles=["pi", "0", "0"])])], 0)
            expected = factor * np.array([[0, -1], [1, 0]])
            self.assert_u_matrix(ir, expected)
            target = qasm3.loads(l.export(ir, "qasm", target=TARGET).decode())
            np.testing.assert_allclose(Operator(target).data, expected, atol=1e-12, rtol=0)

    def test_qasm_parameter_names_with_direct_measurement(self):
        from qiskit import qasm3

        params = ["q", "q_1", "llvqm_out", "llvqm_out_1"]
        ops = [op("rx", 0, angles=["+".join(params)]), op("measure", 0)]
        ir = flow(1, [block(ops, [0])], 1, params=params)
        source = l.export(ir, "qasm", consumer="ibm-composer-v1")
        circuit = qasm3.loads(source.decode())
        self.assertEqual({p.name for p in circuit.parameters}, set(params))
        restored = l.kernel(read(source, "qasm"))
        self.assertEqual(restored["params"], params)
        self.assertEqual(restored["blocks"], ir["blocks"])

    def test_qasm_parameter_names_with_feedback(self):
        import openqasm3
        from openqasm3 import ast

        params = ["q", "q_1", "llvqm_internal", "llvqm_internal_1", "llvqm_out", "llvqm_out_1"]
        ir = flow(2, [
            block([op("cx", 0, 1), op("measure", 1, slot=1)], [0, 1]),
            block([op("reset", 1), op("measure", 1, slot=2)], [0, 2]),
            block([op("rx", 0, angles=["+".join(params)]), op("barrier", 0, 1),
                   op("measure", 0)], test=0, one=0, zero=1),
        ], 2, params=params)
        for consumer in ("standard", "ibm-composer-v1"):
            with self.subTest(consumer=consumer):
                source = l.export(ir, "qasm", consumer=consumer)
                names = []
                for stmt in openqasm3.parse(source.decode()).statements:
                    if isinstance(stmt, ast.QubitDeclaration):
                        names.append(stmt.qubit.name)
                    elif isinstance(stmt, (ast.ClassicalDeclaration, ast.IODeclaration)):
                        names.append(stmt.identifier.name)
                self.assertEqual(len(set(names)), len(params) + 3)
                restored = l.kernel(read(source, "qasm"))
                self.assertEqual(restored["params"], params)
                self.assertEqual(restored["blocks"], ir["blocks"])
                self.assertEqual(restored["registers"], ir["registers"])
                stripped = b"\n".join(line for line in source.splitlines() if not line.startswith(b"//"))
                self.assertEqual(l.kernel(read(stripped, "qasm"))["blocks"], ir["blocks"])

    def test_qasm_unrelated_suffixed_register_is_public(self):
        source = b"""OPENQASM 3.0;
        input float[64] llvqm_internal;
        qubit q;
        bit[1] llvqm_internal_1;
        rx(llvqm_internal) q;
        llvqm_internal_1[0] = measure q;"""
        restored = l.kernel(read(source, "qasm"))
        self.assertEqual(restored["registers"], [dict(name="llvqm_internal_1", width=1)])

    def test_verify_and_check_isa(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/"isa.json"
            path.write_text(json.dumps(dict(llvqm_isa=1, name="test", qubits=3, instructions=[
                dict(name="rzz", arity=2, parameters=1, bounds=[["0","pi/2"]], operands=[[1,2]])])))
            for source, options, status in [
                ("rzz(pi/2) $1, $2;", ["--isa", path], 0),
                ("rzz(pi/2) $2, $1;", ["--isa", path], 1),
                ("rzz(-pi/4) $1, $2;", ["--target", TARGET], 1),
                ("rzz(pi/4) $1, $2;", ["--target", TARGET], 3),
                ("qubit q; x q;", ["--target", TARGET], 3),
            ]:
                with self.subTest(source=source):
                    results = []
                    for cmd in ("verify", "check-isa"):
                        flags = ["--from", "qasm"] if cmd == "check-isa" else []
                        proc = subprocess.run([ROOT/"bin/llvqm", cmd, "-", *flags, *options],
                                              input="OPENQASM 3.0;\n" + source, capture_output=True, text=True)
                        self.assertEqual(proc.returncode, status, proc.stderr)
                        results.append(json.loads(proc.stdout))
                    self.assertEqual(results[0], results[1])
                    self.assertEqual(results[0]["status"], status)

    def test_isa_exact(self):
        src = "OPENQASM 3.0;\nrzz(-pi/4) $1, $2;"
        result = check_physical(src,TARGET)
        self.assertEqual(result["violations"],1)
        self.assertEqual(result["findings"][0]["line"],2)
        self.assertEqual(check_physical(src.replace("-pi","pi"),TARGET)["status"],3)
        isa = dict(llvqm_isa=1,name="test",qubits=3,instructions=[
            dict(name="rzz",arity=2,parameters=1,bounds=[["0","pi/2"]],operands=[[1,2]])])
        self.assertEqual(check_physical(src.replace("-pi/4","pi/2"),isa)["status"],0)
        self.assertEqual(check_physical(src.replace("-pi/4","1.570796326794896619231"),isa)["status"],3)
        self.assertEqual(check_physical(src.replace("-pi/4","1.57079632679489661924"),isa)["status"],1)

    def test_all_gates(self):
        ir = all_gates()
        for fmt,target in [("qpy",None),("qasm",None),("qasm",TARGET)]:
            with self.subTest(fmt=fmt,target=target):
                restored = l.kernel(read(l.export(ir,fmt,target=target),fmt))
                self.assertEqual(restored["registers"],ir["registers"])
                for seed in range(5):
                    self.assertEqual(l.run(ir,seed=seed)["bits"],l.run(restored,seed=seed)["bits"])

    def test_kingston_full_matrices(self):
        import numpy as np
        from qiskit import qasm3, qpy
        from qiskit.quantum_info import Operator

        # Permuted operands and a spectator wire catch addressing errors.
        # Compare full matrices so a spurious scalar phase cannot pass.
        wires = [2, 0, 3]
        angles = ["theta+17*pi/3", "-2*theta/3+-pi/4", "1/7+3*pi", "-5*theta/2"]
        bindings = [["theta", "2/5+-pi/6"]]
        for gate in all_gates()["blocks"][0]["ops"]:
            if gate["name"] == "measure":
                continue
            with self.subTest(gate=gate["name"]):
                instruction = op(gate["name"], *wires[:len(gate["wires"])],
                                 angles=angles[:len(gate["angles"])])
                ir = flow(4, [block([instruction])], 0, params=["theta"])
                reference, = qpy.load(io.BytesIO(l.export(ir, "qpy", bindings)))
                lowered = qasm3.loads(l.export(ir, "qasm", bindings, target=TARGET).decode())
                np.testing.assert_allclose(Operator(lowered).data, Operator(reference).data,
                                           atol=1e-12, rtol=0)

    def test_kingston_paths(self):
        ir = flow(3, [
            block([op("cu", 0, 1, angles=["theta", "pi/4", "-pi/6", "theta/3"]),
                   op("measure", 1, slot=1)], [0, 1, 0, -2]),
            block([op("reset", 2), op("cswap", 0, 1, 2)], test=-2),
            block([op("ch", 2, 1)], test=-2),
            block([op("h", 0), op("x", 2), op("measure", 0)], test=0, one=1, zero=2),
        ], 4, params=["theta"])
        bindings = [["theta", "17*pi/3"]]
        lowered = l.kernel(ir, "kingston", bindings=bindings)
        self.assertEqual(lowered["params"], [])
        self.assertEqual(lowered["registers"], ir["registers"])
        for samples in ([.25, .1, .1], [.25, .9, .9], [.75, .1], [.75, .9]):
            self.assertEqual(l.run(lowered, samples), l.run(ir, samples, bindings=bindings))
        with self.assertRaisesRegex(l.Error, "requires a wire"):
            l.kernel(flow(0, [block([op("gphase", angles=["pi"])])], 0), "kingston")

    def test_kingston_barrier_scope(self):
        from llvqm.metrics import metrics

        explicit = op("barrier", 3, 2, 0)
        ir = flow(4, [block([explicit, op("cswap", 2, 0, 1), op("cx", 3, 1)])], 0)
        lowered = l.kernel(ir, "kingston")["blocks"][0]["ops"]
        self.assertEqual(lowered[0], explicit)
        self.assertEqual(lowered[-1], op("cx", 3, 1))
        for prev, curr in zip(lowered, lowered[1:]):
            if prev["name"] == "cx":
                self.assertEqual(curr, op("barrier", *prev["wires"]))
        # A long independent chain should overlap the complete CP decomposition.
        ir = flow(3, [block([op("x", 2)] * 8 + [op("cp", 0, 1, angles=["pi/3"])])], 0)
        self.assertEqual(metrics(l.kernel(ir, "kingston"))["path_depth_bound"], 8)

    def test_controlled_angle_reduction(self):
        ir = flow(2,[block([op("cp",0,1,angles=["18014398509481985*pi/8"])])],0)
        q = l.export(ir,"qasm",target=TARGET,version="3.1")
        self.assertEqual(q.count(b"barrier"),2)
        self.assertIn(b"pi/16",q)
        self.assertNotIn(b"180143",q)

    def test_static(self):
        src = b"""OPENQASM 3.0;
        include "stdgates.inc";
        const int n = 3;
        gate flip a { x a; }
        qubit[n] q;
        for int i in [0:n-2] { inv @ flip q[i]; }
        ctrl(2) @ x q[0],q[1],q[2];
        pow(2) @ x q[1];
        negctrl @ x q[2],q[0];
        bit[n] data = measure q;
        output bit[2] value;
        value[0] = data[2];
        value[1] = data[0];"""
        ir = l.kernel(read(src,"qasm"))
        self.assertEqual(l.run(ir,seed=2)["bits"],[True,True])
        self.assertEqual(ir["registers"],[dict(name="value",width=2)])

    def test_qpy_u2_phase(self):
        import numpy as np
        from qiskit import QuantumCircuit, qpy
        from qiskit.circuit.library import U2Gate
        from qiskit.quantum_info import Operator

        for phi, lam in [(0, 0), (.25, -.5)]:
            with self.subTest(phi=phi, lam=lam):
                circuit = QuantumCircuit(1)
                circuit.append(U2Gate(phi, lam), [0])
                buf = io.BytesIO()
                qpy.dump(circuit, buf)
                ir = l.kernel(read(buf.getvalue(), "qpy"))
                restored, = qpy.load(io.BytesIO(l.export(ir, "qpy")))
                # Operator.equiv would ignore a spurious global phase.
                np.testing.assert_allclose(Operator(restored).data, Operator(circuit).data,
                                           atol=1e-12, rtol=0)

    def test_qpy_u3_phase_overflow(self):
        from qiskit import qpy

        large = 2**1023
        gate = op("u3", 0, angles=[str(large), str(large), "1"])
        data = l.export(flow(1, [block([gate])], 0), "qpy")
        circuit, = qpy.load(io.BytesIO(data))
        phases = [row.operation.params[0] for row in circuit.data
                  if row.operation.name == "global_phase"]
        self.assertEqual(phases, [-large/2, -large/2, -.5])
        restored = l.kernel(read(data, "qpy"), "lower")
        self.assertEqual([float(g["angles"][0]) for g in restored["blocks"][0]["ops"]
                          if g["name"] == "gphase"], phases)

    def test_large_u_matrices(self):
        import cmath
        import numpy as np

        for phi, lam in [(10**16, 1), (2**1023, 2**1023)]:
            phase = cmath.exp(1j*phi) * cmath.exp(1j*lam)
            factor = cmath.exp(-.5j*phi) * cmath.exp(-.5j*lam)
            gamma = cmath.exp(.25j)
            for name, diagonal in [("U", [1, phase]), ("u3", [factor, factor*phase]),
                                   ("cu", [1, gamma, 1, gamma*phase])]:
                with self.subTest(name=name, phi=phi, lam=lam):
                    angles = ["0", str(phi), str(lam)]
                    if name == "cu":
                        angles.append("1/4")
                    n = 2 if name == "cu" else 1
                    gate = op(name, *range(n), angles=angles)
                    self.assert_u_matrix(flow(n, [block([gate])], 0), np.diag(diagonal))

    def test_qpy_missing_metadata(self):
        from qiskit import qpy
        qc, = qpy.load(io.BytesIO(l.export(all_gates(),"qpy")))
        qc.metadata = {}
        buf = io.BytesIO()
        qpy.dump(qc,buf)
        rebuilt = l.kernel(read(buf.getvalue(),"qpy"))
        self.assertEqual(l.run(rebuilt,seed=4)["bits"],l.run(all_gates(),seed=4)["bits"])

    def test_qasm_arithmetic(self):
        ir = read(b"qubit q; rx(1/2*pi) q; rz(1.0/2*tau) q;","qasm")
        self.assertEqual([op["angles"] for op in ir["blocks"][0]["ops"]],[["0"],["pi"]])


class Backend(unittest.TestCase):
    def test_long_feedback_qir(self):
        from llvqm.qir import render
        ir = feedback_chain(1000)
        self.assertEqual(l.kernel(parse(render(ir)))["blocks"], ir["blocks"])

    def test_result_expansion_charges_copied_operations(self):
        from llvqm.qir import _ResultRead, _resolve_results
        from unittest.mock import patch
        shared = block([op("x", 0)] * 10 + [_ResultRead(1)], [10])
        arm = block([op("measure", 1, slot=1)], test=-2)
        start = block([op("measure", 0), _ResultRead(0)], test=1, one=1, zero=2)
        nodes = [shared, arm, arm, start]
        with patch("llvqm.qir.RESULT_EXPANSION_LIMIT", 25):
            with self.assertRaisesRegex(l.Error, "expansion limit"):
                _resolve_results(nodes, rename=True)
        graph = _resolve_results(nodes, rename=True)
        self.assertEqual({b["output"][0] for b in graph if b["test"] == -1}, {1, 2})

    def test_result_address_snapshot_budget(self):
        from llvqm.qir import _resolve_results
        nodes = [block([]), block([op("measure", 0)], test=-2, one=0, zero=0)]
        # Two units for the measurement, then one address at each lookup.
        expected = _resolve_results(nodes, rename=False, room=2)
        self.assertEqual(_resolve_results(nodes, rename=True, room=4), expected)
        for room in (2, 3):
            with self.assertRaisesRegex(l.Error, "expansion limit"):
                _resolve_results(nodes, rename=True, room=room)

    def test_result_expansion_charges_wires_and_angles(self):
        from llvqm.qir import _ResultRead, _resolve_results
        for wide in (op("barrier", *range(3000)), op("rz", 0, angles=["1"*3000])):
            # Two writes of one result copy the tail for every path.
            nodes = [block([wide, _ResultRead(1)], [1])]
            for slot in range(12):
                nodes += [block([op("measure", 1, slot=1)], test=-2, one=len(nodes)-1, zero=len(nodes)-1)] * 2
                nodes.append(block([op("measure", 0), _ResultRead(0)], test=1, one=len(nodes)-2, zero=len(nodes)-1))
            with self.subTest(gate=wide["name"]), self.assertRaisesRegex(l.Error, "expansion limit"):
                _resolve_results(nodes, rename=True)

    @staticmethod
    def result_qir(body):
        return """define i64 @main() #0 {
entry:
""" + body + """}
declare void @__quantum__qis__x__body(ptr)
declare void @__quantum__qis__mz__body(ptr, ptr)
declare i1 @__quantum__rt__read_result(ptr)
declare void @__quantum__rt__bool_record_output(i1, ptr)
declare void @__quantum__rt__result_record_output(ptr, ptr)
attributes #0 = { "entry_point" "qir_profiles"="adaptive_profile" "required_num_qubits"="1" "required_num_results"="1" }
!llvm.module.flags = !{!0}
!0 = !{i32 1, !"qir_major_version", i32 2}
"""

    def test_qir_double_round_trip(self):
        import struct
        import sys
        from fractions import Fraction

        values = [float(2**80), -0.1, -float(2**80), 5e-324, sys.float_info.max]
        ir = flow(1, [block([op("rx", 0, angles=[str(2**80)]), op("measure", 0)], [0])], 1)
        source = l.export(ir, "ll").decode()
        decimal = format(values[0], ".17e")
        self.assertIn("double " + decimal, source)
        for value in values:
            for literal in (format(value, ".17e"), "0x" + struct.pack(">d", value).hex()):
                with self.subTest(literal=literal):
                    restored = l.kernel(parse(source.replace(decimal, literal)))
                    angle, = restored["blocks"][0]["ops"][0]["angles"]
                    self.assertEqual(Fraction(angle), Fraction.from_float(value))
                    if value == values[0]:
                        for sample, expected in [(.1, True), (.5, False)]:
                            self.assertEqual(l.run(restored, [sample])["bits"], [expected])

    def test_qir_rejects_extra_definitions(self):
        ir = flow(1, [block([op("x", 0)])], 0)
        text = l.export(ir, "ll").decode()
        for extra in ["define void @f() {\n", "  define void @f() { ret void }\n"]:
            with self.assertRaisesRegex(l.Error, "expected one QIR entry"):
                parse(text + extra*20)
        with self.assertRaisesRegex(l.Error, "unterminated QIR entry"):
            parse(text.replace("\n}", "\n"))

    def test_qir_invalid_double(self):
        ir = flow(1, [block([op("rz", 0, angles=["1"])])], 0)
        source = l.export(ir, "ll").decode()
        for literal in ("0x1234", "0x7FF0000000000000", "0x7FF8000000000000", "1.0e+999", "1/2"):
            with self.subTest(literal=literal), self.assertRaises(l.Error):
                parse(source.replace(format(1., ".17e"), literal))

    def test_qir_read_survives_result_reuse(self):
        # Both measurements write r0. The SSA values must retain opposite bits.
        source = self.result_qir("""
  call void @__quantum__qis__x__body(ptr null)
  call void @__quantum__qis__mz__body(ptr null, ptr null)
  %first = call i1 @__quantum__rt__read_result(ptr null)
  call void @__quantum__qis__x__body(ptr null)
  call void @__quantum__qis__mz__body(ptr null, ptr null)
  %second = call i1 @__quantum__rt__read_result(ptr null)
  br i1 %first, label %yes, label %no
yes:
  call void @__quantum__rt__bool_record_output(i1 true, ptr null)
  ret i64 0
no:
  call void @__quantum__rt__bool_record_output(i1 false, ptr null)
  ret i64 0
""")
        for name, expected in (("first", True), ("second", False)):
            with self.subTest(name=name):
                ir = l.kernel(parse(source.replace("br i1 %first", f"br i1 %{name}")))
                for jit in (False, True):
                    shot = l.run(ir, [.25,.75], jit=jit)
                    self.assertEqual(shot["measurements"], [[0, True], [1, False]])
                    self.assertEqual(shot["bits"], [expected])

    def test_qir_output_survives_result_reuse(self):
        source = self.result_qir("""
  call void @__quantum__qis__mz__body(ptr null, ptr null)
  call void @__quantum__rt__result_record_output(ptr null, ptr null)
  call void @__quantum__qis__x__body(ptr null)
  call void @__quantum__qis__mz__body(ptr null, ptr null)
  call void @__quantum__rt__result_record_output(ptr null, ptr null)
  ret i64 0
""")
        ir = l.kernel(parse(source))
        for jit in (False, True):
            self.assertEqual(l.run(ir, [.25, .75], jit=jit)["bits"], [False, True])

    def test_qir_read_before_write(self):
        source = self.result_qir("""
  %early = call i1 @__quantum__rt__read_result(ptr null)
  call void @__quantum__qis__mz__body(ptr null, ptr null)
  ret i64 0
""")
        with self.assertRaisesRegex(l.Error, "uninitialized QIR result 0"):
            parse(source)

    def test_qir_shared_successors(self):
        # Count comparisons at the shared leaf instead of timing the verifier.
        class Slot(int):
            comparisons = 0
            __hash__ = int.__hash__

            def __eq__(self, other):
                self.comparisons += 1
                return super().__eq__(other)

        slot = Slot(0)
        blocks = [block([], [slot])]
        for i in range(12):
            blocks.append(block([], test=0, one=i, zero=i))
        blocks[-1]["ops"] = [op("measure", 0)]
        ir = flow(1, blocks, 1)
        verify_generated(ir, l.export(ir, "ll").decode())
        self.assertLessEqual(slot.comparisons, len(blocks))

    def test_qir_reject_changed_successors(self):
        from unittest.mock import patch

        ir = flow(1, [block([op("x", 0)], [-2]), block([], [-1]),
                      block([op("measure", 0)], test=0, one=0, zero=1)], 1)
        source = l.export(ir, "ll").decode()
        swapped = parse(source)
        entry = swapped["blocks"][-1]
        entry["one"], entry["zero"] = entry["zero"], entry["one"]
        altered = parse(source.replace("x__body", "z__body"))
        # Simulate a translation error while keeping the original text intact.
        for changed in (swapped, altered):
            with patch("llvqm.qir.parse", return_value=changed):
                with self.assertRaisesRegex(l.Error, "QIR check failed"):
                    verify_generated(ir, source)

    def test_orc(self):
        ir = all_gates()
        self.assertEqual(l.run(ir,seed=3)["bits"],l.run(ir,seed=3,jit=True)["bits"])

    def test_reject_changed(self):
        ir = flow(1,[block([op("x",0),op("measure",0)],[0])],1)
        source = l.export(ir,"ll").decode()
        verify_generated(ir,source)
        with self.assertRaises(l.Error):
            verify_generated(ir,source.replace("x__body","z__body"))
        for changed in [source.replace("base_profile","bad_profile"),
                        source.replace("label %measurements","label %missing"),
                        source.replace("i64 @main()","i64 @main(i1 %x)")]:
            with self.assertRaises(l.Error):
                parse(changed)

    def test_join(self):
        ir = flow(2,[block([op("measure",1,slot=1)],[1,0]),block([op("x",1)],test=-2),
                     block([op("z",1)],test=-2),block([op("h",0),op("measure",0)],test=0,one=2,zero=1)],2)
        for samples,bits in [([.25,.2],[False,True]),([.75,.2],[True,False])]:
            self.assertEqual(l.run(ir,samples,jit=True)["bits"],bits)
            self.assertEqual(l.run(ir,samples)["bits"],bits)
