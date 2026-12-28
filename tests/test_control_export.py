"""Export the checked graph itself, including back edges and live measurements."""
import io
import json
import operator
from pathlib import Path
import subprocess
import tempfile
import unittest

import llvqm
from llvqm.core import ROOT, check
from test_control_ir import CLI, HIT, PARITY, graph
from test_control_feedback import gate, measure, single

MAX = 2**64 - 1
WANT = {"want": True}


def compute(op, name, *args):
    def arg(x):
        if type(x) is bool:
            return dict(bool=x)
        if isinstance(x, int):
            return dict(nat=str(x))
        return dict(ref=x)
    return dict(op=op, out=name, args=list(map(arg, args)))


def arithmetic():
    return single(compute("sub", "s", 1, MAX), compute("eq", "zero", "s", 0),
                  compute("lt", "small", 8, MAX), compute("mul", "m", 2, 3),
                  compute("add", "sum", "m", 1), compute("select", "k", "small", "sum", 0),
                  compute("eq", "seven", "k", 7), compute("and", "a", "zero", "seven"),
                  compute("or", "b", False, "a"), compute("xor", "c", True, "b"),
                  compute("select", "ok", "c", False, "small"), bits=["ok", "c"], width=0)


def swap():
    ir = graph(term=dict(op="jump", edge=dict(target=5, args=[dict(bool=True), dict(bool=False)])))
    ir["registers"] = [dict(name="pair", width=2)]
    params = [dict(name=name, type="Bool") for name in ("a", "b")]
    a, b = dict(ref="a"), dict(ref="b")
    ir["blocks"].extend([
        dict(id=5, params=params, ops=[], term=dict(
            op="br", cond=a, one=dict(target=5, args=[b, a]), zero=dict(target=1, args=[a, b]))),
        dict(id=1, params=params, ops=[], term=dict(op="return", bits=[a, b]))])
    return ir


def count_up():
    """The body swaps the two operands before incrementing the index."""
    n, i, limit = dict(ref="n"), dict(ref="i"), dict(ref="limit")
    p = graph(term=dict(op="jump", edge=dict(target=1, args=[dict(nat="0"), n])))
    p["inputs"] = p["blocks"][0]["params"] = [dict(name="n", type="Nat")]
    p["registers"] = [dict(name="out", width=1)]
    ps = [dict(name=x, type="Nat") for x in ("i", "limit")]
    p["blocks"].extend([
        dict(id=1, params=ps, ops=[compute("lt", "more", "i", "limit")],
             term=dict(op="br", cond=dict(ref="more"), one=dict(target=2, args=[limit, i]),
                       zero=dict(target=3, args=[i, limit]))),
        dict(id=2, params=ps, ops=[compute("add", "next", "limit", 1)],
             term=dict(op="jump", edge=dict(target=1, args=[dict(ref="next"), i]))),
        dict(id=3, params=ps, ops=[compute("eq", "equal", "i", "limit")],
             term=dict(op="return", bits=[dict(ref="equal")]))])
    return p


def guarded_add():
    n = dict(ref="n")
    p = graph(compute("lt", "safe", "n", MAX), term=dict(
        op="br", cond=dict(ref="safe"), one=dict(target=1, args=[n]),
        zero=dict(target=2, args=[])))
    p["inputs"] = p["blocks"][0]["params"] = [dict(name="n", type="Nat")]
    p["registers"] = [dict(name="out", width=1)]
    p["blocks"].extend([
        dict(id=1, params=[dict(name="x", type="Nat")],
             ops=[compute("add", "next", "x", 1), compute("eq", "last", "next", MAX)],
             term=dict(op="return", bits=[dict(ref="last")])),
        dict(id=2, params=[], ops=[], term=dict(op="return", bits=[dict(bool=False)]))])
    return p


class ControlExport(unittest.TestCase):
    def test_many_acyclic_predecessors_keep_exact_maximum(self):
        from llvqm.control_device import validate
        for reverse in (False, True):
            ir = single(bits=["b"])
            blocks = []
            for i in range(12):
                one = dict(target=2, args=[dict(nat=str(12-i if reverse else i+1))])
                zero = dict(target=101+i, args=[]) if i < 11 else dict(target=2, args=[dict(nat="0")])
                blocks.append(dict(id=100+i, params=[], ops=[gate("h", 0), measure("m")],
                                   term=dict(op="br", cond=dict(ref="m"), one=one, zero=zero)))
            join = dict(id=2, params=[dict(name="v", type="Nat")],
                        ops=[compute("add", "w", "v", 2), compute("lt", "b", "w", 4)],
                        term=dict(op="return", bits=[dict(ref="b")]))
            ir.update(entry=100, blocks=[join, *reversed(blocks)])
            self.assertEqual(dict(validate(ir)["record"]["ranges"])[2], [12])
            self.assertIn(b"uint[64]", llvqm.export(ir, "qasm"))
            self.assertIn(b"add i64", llvqm.export(ir, "qir"))
            join["ops"][0] = compute("add", "w", "v", MAX-11)
            with self.assertRaisesRegex(llvqm.Error, "cannot prove Nat"):
                llvqm.export(ir, "qasm")

    def test_guarded_increment_and_induction(self):
        for ir in [guarded_add(), count_up()]:
            for fmt in ("qasm", "qpy", "qir", "cudaq"):
                req = dict(program=ir, inputs={"n": str(MAX)} if fmt == "qir" else {},
                           inputBits=64, bindings=[], target=fmt)
                self.assertEqual(check(req, "--plan2")["format"], fmt)
            self.assertIn(b"uint[64]", llvqm.export(ir, "qasm", input_bits=64))
            self.assertIn(b"uint64_t", llvqm.export(ir, "cudaq", input_bits=64))
            self.assertIn(b"icmp ult i64", llvqm.export(ir, "qir", inputs={"n": str(MAX)}))
        for n in (0, 3, 16):
            self.assertEqual(llvqm.run(count_up(), inputs={"n": str(n)})["bits"], [True])
        ir = guarded_add()
        term = ir["blocks"][0]["term"]
        term["zero"] = term["one"]
        ir["blocks"].pop()
        with self.assertRaisesRegex(llvqm.Error, "block 1, instruction 0.*next.*uint"):
            llvqm.export(ir, "qasm", input_bits=64)
        # The false arm of MAX-1 < n gives n ≤ MAX-1.
        ir = guarded_add()
        b = ir["blocks"][0]
        b["ops"] = [compute("lt", "safe", MAX-1, "n")]
        t = b["term"]
        t["one"], t["zero"] = t["zero"], t["one"]
        self.assertTrue(llvqm.export(ir, "qasm", input_bits=64))

    def test_only_certified_plans_reach_the_writers(self):
        req = dict(program=arithmetic(), inputs={}, inputBits=None, bindings=[])
        for fmt, sub, select, xor in [("qasm", "guardSub", "choose", "different"),
                                      ("cudaq", "guardSub", "choose", "different"),
                                      ("qpy", "guardSub", "choose", "different"),
                                      ("qir", "minSub", "mux", "xor")]:
            plan = check(dict(req, target=fmt), "--plan2")
            self.assertEqual(plan["format"], fmt)
            ops = plan["blocks"][0]["ops"]
            self.assertEqual((ops[0]["op"], ops[5]["op"], ops[9]["op"]), (sub, select, xor))
            retry = check(dict(req, target=fmt, inputs=WANT, program=json.loads(HIT.read_text())),
                          "--plan2")
            branch = retry["blocks"][1]["term"]
            self.assertEqual([branch[x]["via"] for x in ("one", "zero")],
                             ["one", "zero"] if fmt == "qir" else ["scratch"] * 2)
            self.assertEqual([branch[x]["target"] for x in ("one", "zero")], [2, 1])
            for bad, message in [(graph(compute("add", "v", MAX, 1)), "block 7, instruction 0"),
                                 (graph(compute("not", "v", 0)), "invalid arguments")]:
                with self.assertRaisesRegex(llvqm.Error, message):
                    check(dict(req, target=fmt, program=bad), "--plan2")

    def test_retry(self):
        ir = json.loads(HIT.read_text())
        text = llvqm.export(ir, "qasm").decode()
        self.assertIn("input bool port0;", text)
        self.assertEqual(text.count("measure q[0]"), 1)
        self.assertLess(text.index("while ("), text.index("measure q[0]"))
        self.assertNotIn("input bool", llvqm.export(ir, "qasm", inputs=WANT).decode())
        with self.assertRaisesRegex(llvqm.Error, "want.*QIR entry"):
            llvqm.export(ir, "qir")
        qir = llvqm.export(ir, "qir", inputs=WANT)
        self.assertEqual(llvqm.export(ir, "ll", inputs=WANT), qir)
        self.assertIn(b'"backwards_branching", i2 3', qir)
        self.assertIn(b'"required_num_results"="1"', qir)
        self.assertIn(b"%zero1 ]", qir)
        self.assertEqual(qir.count(b"call void @__quantum__qis__mz"), 1)
        self.assertIn(b"call i1 @__quantum__rt__read_result", qir)

    def test_inputs_and_ranges(self):
        ir = json.loads(PARITY.read_text())
        self.assertIn(b"input uint[16] port0", llvqm.export(ir, "qasm", input_bits=16))
        self.assertIn(b"uint[64]", llvqm.export(ir, "qasm", input_bits=64))
        for val, error in [({}, "unbounded Nat"), ({"n": 1}, "decimal string"),
                           ({"n": False}, "expected Nat"), ({"n": "01"}, "noncanonical"),
                           ({"n": "1", "x": True}, "unknown input"),
                           ({"n": str(MAX+1)}, "input 'n'.*uint")]:
            with self.assertRaisesRegex(llvqm.Error, error):
                llvqm.export(ir, "qasm", inputs=val)
        for bits in (0, 65, True, 1.5):
            with self.assertRaisesRegex(llvqm.Error, "input bits"):
                llvqm.export(ir, "qasm", input_bits=bits)
        ir["blocks"].reverse()
        qir = llvqm.export(ir, "qir", inputs={"n": str(MAX)})
        self.assertIn(str(MAX).encode(), qir)
        self.assertIn(b"icmp ult i64", qir)
        self.assertIn(b"select i1", qir)
        ir["blocks"][-1]["term"]["edge"]["args"][0] = dict(nat=str(MAX+1))
        with self.assertRaisesRegex(llvqm.Error, "block 0, edge to 1"):
            llvqm.export(ir, "qasm", input_bits=8)

    def test_overflow(self):
        for op in (compute("add", "x", MAX, 1), compute("mul", "x", 2**32, 2**32),
                   compute("lt", "x", MAX+1, 0), compute("select", "x", True, 0, MAX+1)):
            for fmt in ("qasm", "qpy", "qir", "cudaq"):
                with self.assertRaisesRegex(llvqm.Error, "block 7, instruction 0.*x.*uint"):
                    llvqm.export(graph(op), fmt)
        ir = json.loads(PARITY.read_text())
        ir["blocks"][2]["ops"][0]["op"] = "add"
        for fmt in ("qasm", "qpy", "qir", "cudaq"):
            with self.assertRaisesRegex(llvqm.Error, "block 2, instruction 0.*next.*uint"):
                llvqm.export(ir, fmt, inputs={"n": "1"})
        ir["blocks"][2]["ops"][0]["op"] = "sub"
        ir["blocks"][0]["ops"] = [compute("add", "plus", "n", 1)]
        self.assertIn(b" + ", llvqm.export(ir, "qasm", input_bits=63))
        with self.assertRaisesRegex(llvqm.Error, "block 0, instruction 0.*plus"):
            llvqm.export(ir, "qasm", input_bits=64)

    def test_parallel_and_same_destination(self):
        ir = swap()
        text = llvqm.export(ir, "qasm").decode()
        self.assertIn("t1_0 = v1_1; t1_1 = v1_0; v1_0 = t1_0;", " ".join(text.split()))
        term = ir["blocks"][1]["term"]
        term["one"]["target"] = term["zero"]["target"]
        qir = llvqm.export(ir, "qir")
        self.assertIn(b"phi i1 [ %v1_1, %one1 ], [ %v1_0, %zero1 ]", qir)
        self.assertIn(b'"backwards_branching", i2 0', qir)

    def test_refusals(self):
        p = graph(term=dict(op="fail", message="stopped"))
        for fmt in ("qasm", "qpy", "cudaq"):
            with self.assertRaisesRegex(llvqm.Error, "block 7, terminator: .*fail"):
                llvqm.export(p, fmt)
        self.assertIn(b"ret i64 1", llvqm.export(p, "qir"))
        mixed = graph(term=dict(op="br", cond=dict(bool=False), one=dict(target=1, args=[]),
                                zero=dict(target=2, args=[])))
        mixed["blocks"] += [dict(graph()["blocks"][0], id=1), dict(p["blocks"][0], id=2)]
        qir = llvqm.export(mixed, "qir")
        self.assertIn(b'"multiple_return_points", i1 true', qir)
        self.assertIn(b"ptr @out)\n  ret i64 0", qir)
        self.assertIn(b"cudaq::run(", llvqm.export(json.loads(HIT.read_text()), "cudaq", inputs=WANT))
        for opts in (dict(consumer="ibm-composer-v1"), dict(target="ibm-kingston-composer-v1")):
            with self.assertRaisesRegex(llvqm.Error, "version 2"):
                llvqm.export(p, "qasm", **opts)
        with tempfile.TemporaryDirectory() as d:
            for src in (HIT, json.loads(HIT.read_text())):
                report = llvqm.build(src, output_dir=d)
                self.assertFalse(report["files"])
                self.assertIn("entry block 0", report["diagnostics"][0]["message"])

    def test_angles(self):
        ir = single(gate("rx", 0, angles=["theta"]), measure("x"), bits=["x"])
        ir["params"] = ["theta"]
        text = llvqm.export(ir, "qasm").decode()
        self.assertIn("input float[64] angle_0;", text)
        self.assertIn("angle_0", text.split("rx(")[1])
        with self.assertRaisesRegex(llvqm.Error, "block 7, instruction 0.*theta"):
            llvqm.export(ir, "qir")
        qir = llvqm.export(ir, "qir", bindings={"theta": "pi/2"})
        self.assertIn(b"__quantum__qis__rx__body(double 1.57", qir)

    def test_cli(self):
        def export(path, *args, code=0):
            p = subprocess.run([CLI, "export", path, *args], capture_output=True, timeout=40)
            self.assertEqual(p.returncode, code, p.stderr)
            if code:
                self.assertEqual(p.stdout, b"")
                return p.stderr
            return p.stdout
        self.assertIn(b"phi i1", export(HIT.with_suffix(".llq"), "--to", "qir",
                                       "--inputs", '{"want":true}'))
        self.assertIn(b"input uint[8]", export(PARITY, "--to", "qasm", "--input-bits", "8"))
        self.assertIn(b"duplicate", export(HIT, "--to", "qasm", "--inputs",
                                           '{"want":true,"want":false}', code=1))
        with tempfile.TemporaryDirectory() as d:
            dst = Path(d) / "output.qasm"
            dst.write_bytes(b"keep")
            for src, error in [(PARITY, b"unbounded Nat"), (HIT.parent/"host-v2.llc", b"host-only")]:
                self.assertIn(error, export(src, "--to", "qasm", "-o", dst, code=1))
                self.assertEqual(dst.read_bytes(), b"keep")


class Interop(unittest.TestCase):
    def test_openqasm(self):
        import openqasm3
        for ir, bits in [(json.loads(HIT.read_text()), None), (json.loads(PARITY.read_text()), 8),
                         (arithmetic(), None), (swap(), None)]:
            for version in ("3.0", "3.1"):
                source = llvqm.export(ir, "qasm", input_bits=bits, version=version).decode()
                tree = openqasm3.parse(source)
                self.assertEqual(tree.version, version)
                self.assertIsInstance(tree.statements[-1], openqasm3.ast.WhileLoop)

    def test_qpy(self):
        from qiskit import qpy

        def walk(qc):
            for inst in qc.data:
                yield inst.operation.name
                for sub in getattr(inst.operation, "blocks", ()):
                    yield from walk(sub)

        hit = json.loads(HIT.read_text())
        parity = json.loads(PARITY.read_text())
        for ir, opts, ports in [(hit, {}, {"port0": "want"}), (hit, dict(inputs=WANT), {}),
                                (parity, dict(input_bits=12), {"port0": "n"}),
                                (guarded_add(), dict(input_bits=64), {"port0": "n"}),
                                (count_up(), dict(input_bits=64), {"port0": "n"}),
                                (arithmetic(), {}, {}), (swap(), {}, {})]:
            qc, = qpy.load(io.BytesIO(llvqm.export(ir, "qpy", **opts)))
            self.assertEqual(qc.metadata["llvqm_registers"], ir["registers"])
            self.assertEqual(qc.metadata["llvqm_inputs"], ports)
            self.assertEqual({v.name for v in qc.iter_input_vars()}, set(ports))
            if ir is parity:
                self.assertEqual(next(iter(qc.iter_input_vars())).type.width, 12)
            names = list(walk(qc))
            self.assertEqual(names.count("while_loop"), 1)
            self.assertGreaterEqual(names.count("if_else"), len(ir["blocks"]))
            self.assertIn("store", names)
            self.assertEqual(names.count("measure"), int(ir is hit))
            if ir is hit:
                self.assertLess(names.index("while_loop"), names.index("measure"))
                self.assertLess(names.index("measure"), names.index("if_else", names.index("measure")))

    def test_qpy_changed_on_readback(self):
        from unittest.mock import patch
        from qiskit import QuantumCircuit
        with patch("qiskit.qpy.load", return_value=[QuantumCircuit(1)]):
            with self.assertRaisesRegex(llvqm.Error, "readback"):
                llvqm.export(swap(), "qpy")

    def test_qpy_feedback(self):
        """Execute the classical part of the reloaded QPY on scripted measurements."""
        from qiskit import qpy
        from qiskit.circuit.classical import expr

        binary = dict(LESS=operator.lt, EQUAL=operator.eq, NOT_EQUAL=operator.ne,
                      LOGIC_AND=operator.and_, LOGIC_OR=operator.or_,
                      ADD=operator.add, SUB=operator.sub, MUL=operator.mul)

        def value(x):
            if isinstance(x, expr.Value):
                return x.value
            if isinstance(x, expr.Var):
                return state[x.var]
            if isinstance(x, expr.Unary):
                self.assertEqual(x.op.name, "LOGIC_NOT")
                return not value(x.operand)
            return binary[x.op.name](value(x.left), value(x.right))

        def execute(block):
            for item in block.data:
                op = item.operation
                if op.name == "while_loop":
                    for _ in range(64):
                        if not value(op.condition):
                            break
                        execute(op.blocks[0])
                    else:
                        self.fail("unexpected live QPY loop")
                elif op.name == "if_else":
                    branch = 0 if value(op.condition) else 1
                    if branch < len(op.blocks):
                        execute(op.blocks[branch])
                elif op.name == "store":
                    state[op.lvalue.var] = value(op.rvalue)
                elif op.name == "measure":
                    state[item.clbits[0]] = next(measurements)
                else:
                    self.assertEqual(op.name, "h")

        hit = json.loads(HIT.read_text())
        for ir, inputs, row in [(hit, WANT, [.75, .25]), (hit, WANT, [.25]),
                                (hit, {"want": False}, [.25, .25, .75]),
                                (swap(), {}, []), (arithmetic(), {}, []),
                                (json.loads(PARITY.read_text()), {"n": "7"}, [])]:
            qc, = qpy.load(io.BytesIO(llvqm.export(ir, "qpy", inputs=inputs)))
            expected = llvqm.run(ir, row, inputs=inputs)
            state = {}
            # In first-hit each H prepares equal outcome probabilities.
            measurements = iter(x < .5 for x in row)
            execute(qc)
            self.assertEqual(list(measurements), [])
            output = next(r for r in qc.cregs if r.name == "llvqm_out")
            self.assertEqual([state[b] for b in output], expected["bits"])


class ImportControl(unittest.TestCase):
    def test_dynamic_roundtrips(self):
        same = swap()
        same["blocks"][1]["term"]["one"]["target"] = 1
        same["registers"] = [dict(name="right", width=1), dict(name="left", width=1)]
        hit = json.loads(HIT.read_text())
        hit["blocks"][1]["ops"].append(dict(op="reset", wire=0))
        for fmt in ("qasm", "qpy", "qir"):
            for p, inputs, row in [(hit, WANT, [.75, .25, .25, .75]), (swap(), {}, []),
                                   (same, {}, []), (arithmetic(), {}, []),
                                   (count_up(), {"n": "7"}, []), (guarded_add(), {"n": str(MAX)}, []),
                                   (json.loads(PARITY.read_text()), {"n": "5"}, [])]:
                with self.subTest(fmt=fmt, inputs=inputs, bits=p["registers"]):
                    opts = dict(inputs=inputs) if fmt == "qir" else dict(input_bits=64)
                    q = llvqm.import_control(llvqm.export(p, fmt, **opts), fmt)
                    self.assertEqual(q["registers"], p["registers"])
                    expected = llvqm.run(p, row, inputs=inputs)
                    actual = llvqm.run(q, row, inputs={} if fmt == "qir" else inputs, max_steps=2000)
                    for field in ("bits", "status", "draws"):
                        self.assertEqual(actual.get(field), expected.get(field))

    def test_external_qasm_and_cli(self):
        src = """OPENQASM 3.0;
input uint[8] n;
output bit a;
output bit b;
bool again = true;
while (again) {
  a = bit(n < uint[64](7));
  again = false;
}
b = !a;
"""
        q = llvqm.import_control(src, "qasm")
        self.assertEqual([r["name"] for r in q["registers"]], ["a", "b"])
        self.assertEqual(llvqm.run(q, inputs={"n": "6"})["bits"], [True, False])
        self.assertEqual(llvqm.run(q, inputs={"n": "256"})["status"], "failed")
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)/"out.llcir"
            cmd = [CLI, "compile", "-", "--from", "qasm-ir2", "-o", path]
            ok = subprocess.run(cmd, input=src, text=True, capture_output=True)
            self.assertEqual(ok.returncode, 0, ok.stderr)
            self.assertEqual(json.loads(path.read_text()), q)
            saved = path.read_bytes()
            bad = subprocess.run(cmd, input=src.replace("!a", "n - 2"), text=True, capture_output=True)
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("line", bad.stderr)
            self.assertEqual(path.read_bytes(), saved)
        for rhs in ["uint[64](n) - uint[64](7)", "uint[64](18446744073709551615) + uint[64](1)"]:
            with self.assertRaisesRegex(llvqm.Error, "underflow|cannot prove"):
                llvqm.import_control(src.replace("n < uint[64](7)", f"{rhs} < uint[64](9)"), "qasm")

    def test_external_qpy(self):
        from qiskit import QuantumCircuit, qpy
        c = QuantumCircuit(1, 1)
        again = c.add_var("again", True)
        with c.while_loop(again):
            c.x(0)
            c.measure(0, 0)
            c.store(again, False)
        f = io.BytesIO()
        qpy.dump(c, f)
        p = llvqm.import_control(f.getvalue(), "qpy")
        self.assertEqual(llvqm.run(p, [.4], max_steps=100)["bits"], [True])
        with self.assertRaisesRegex(llvqm.Error, "QPY"):
            llvqm.import_control(f.getvalue()[:10], "qpy")

    def test_external_phi_and_failure(self):
        src = """define i64 @main() #0 {
start:
  br label %test
test:
  %again = phi i1 [ true, %start ], [ false, %test ]
  br i1 %again, label %test, label %stop
stop:
  ret i64 1
}
attributes #0 = { "entry_point" "qir_profiles"="adaptive_profile" "required_num_qubits"="0" "required_num_results"="0" }
!0 = !{i32 1, !"qir_major_version", i32 2}
"""
        q = llvqm.import_control(src, "qir")
        self.assertEqual(llvqm.run(q, max_steps=20)["status"], "failed")
        for bad in [src.replace("%start", "%unknown"), src.replace("%again = phi", "%again = load"),
                    src.replace("ret i64 1", "call void @unsupported()\n  ret i64 0"),
                    src.replace("ret i64 1", "%z = sub i64 0, 1\n  ret i64 1")]:
            with self.assertRaisesRegex(llvqm.Error, "block .*line"):
                llvqm.import_control(bad, "qir")


class Native(unittest.TestCase):
    def test_verify(self):
        from llvqm.qir import assemble, disassemble
        spin = graph(term=dict(op="jump", edge=dict(target=7, args=[])))
        failed = graph(term=dict(op="fail", message="abort"))
        both = swap()
        both["blocks"][1]["term"]["one"]["target"] = 1
        for program in (spin, failed, both, arithmetic(), graph()):
            text = llvqm.export(program, "qir").decode()
            self.assertIn("define i64 @main()", disassemble(assemble(text)))

    def test_against_interpreter(self):
        feedback = llvqm.load(HIT.parent/"feedback-v2.llq", verify_only=True)
        for ir, inputs, rows in [
            (json.loads(HIT.read_text()), WANT, [[.25], [.75, .25], [.75]*1000 + [.25]]),
            (feedback, {"rounds": "2"}, [[.25, .75, .25], [.25, .25, .75]]),
            (json.loads(PARITY.read_text()), {"n": "7"}, [[]]),
            (swap(), {}, [[]]), (arithmetic(), {}, [[]]),
        ]:
            with self.subTest(inputs=inputs):
                self.assertEqual(list(llvqm.run_samples(ir, rows, inputs=inputs, jit=True)),
                                 list(llvqm.run_samples(ir, rows, inputs=inputs)))
