"""Structural validation of LLQIR 2 and its LLCIR 2 refinement."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

import llvqm
from llvqm.core import CHECKER, ROOT, flow, block

CLI = ROOT / "bin/llvqm"
PARITY = ROOT / "examples/parity-v2.llcir"
HIT = ROOT / "examples/first-hit-v2.llqir"
B = {"bool": True}
N = {"nat": "1"}


def graph(*ops, term=None):
    return dict(format="llvqm.ir/2", qubits=0, params=[], inputs=[], entry=7, registers=[],
                coefficients=flow(0, [], 0)["coefficients"],
                blocks=[dict(id=7, params=[], ops=list(ops),
                             term=term or dict(op="return", bits=[]))])


class ControlIR(unittest.TestCase):
    def invoke(self, args, data="", error=None):
        text = data if isinstance(data, str) else json.dumps(data)
        p = subprocess.run(args, input=text, text=True, capture_output=True, timeout=30)
        if error is None:
            self.assertEqual((p.returncode, p.stderr), (0, ""), p.stderr)
        else:
            self.assertEqual((p.returncode, p.stdout), (1, ""))
            self.assertIn(error, p.stderr)
        return p.stdout

    def check(self, ir, error=None, classical=False):
        out = self.invoke([CHECKER, "--llcir2" if classical else "--llqir2"], ir, error)
        if error is None:
            self.assertEqual(json.loads(out), ir)

    def test_examples(self):
        for path in (HIT, PARITY):
            ir = json.loads(path.read_text())
            self.check(ir)
            self.assertEqual(llvqm.load(path, verify_only=True), ir)
            self.assertIn("valid:", self.invoke([CLI, "verify", path]))
            self.invoke([CLI, "verify", "-", "--from", "llqir"], ir)
            with self.assertRaisesRegex(llvqm.Error, "verify_only=True"):
                llvqm.load(path)
        self.invoke([CLI, "verify", PARITY, "--from", "llqir"])
        self.invoke([CLI, "verify", HIT, "--from", "llcir"], error="LLCIR 2")
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "quantum.llcir"
            f.write_bytes(HIT.read_bytes())
            self.invoke([CLI, "verify", f, "--from", "llqir"], error="LLCIR 2")
        self.invoke([CLI, "run", HIT], error="missing input")

    def test_version_isolation(self):
        self.check(flow(0, [block([])], 0), "expected llvqm.ir/2")
        self.check(dict(graph(), format="llvqm.ir/3"), "expected llvqm.ir/2")
        with self.assertRaises(llvqm.Error):
            llvqm.kernel(graph())
        self.invoke([CLI, "verify", "-", "--from", "llcir"],
                    '{"entry":0,' + json.dumps(graph())[1:], "duplicate")
        self.invoke([CLI, "verify", "-", "--from", "llqir"],
                    '{"format":"llvqm.ir/2",' + json.dumps(flow(0, [block([])], 0))[1:], "duplicate")
        self.check('{"entry":0,' + json.dumps(graph())[1:], "duplicate")

    def test_integer_tokens_and_quoted_values(self):
        ir = graph(term=dict(op="fail", message='π "1.2" \\ 3E+4 ' + '9'*30 + '\\'))
        ir["entry"] = ir["blocks"][0]["id"] = 10**20 - 1
        for classical in (False, True):
            self.check(ir, classical=classical)
            for token in ("7.0", "7e0", "7E+0", "7E-1", "1"*21):
                with self.subTest(token=token, classical=classical):
                    text = json.dumps(graph()).replace('"entry": 7', '"entry": ' + token)
                    self.check(text, "JSON integer", classical=classical)
        # The outer decoder must check before it normalizes the nested program.
        for mode in ("--device2", "--plan2", "--export2"):
            self.invoke([CHECKER, mode], '{"program":{"entry":7e0}}', "JSON integer")

    def test_cycles_and_joins(self):
        spin = graph(term=dict(op="jump", edge=dict(target=7, args=[])))
        self.check(spin, classical=True)
        spin["blocks"].append(dict(spin["blocks"][0], id=0))
        self.check(spin, "unreachable block 0")
        spin["blocks"][1]["id"] = 7
        self.check(spin, "duplicate block 7")
        self.check(dict(graph(), entry=3), "missing entry")
        self.check(graph(term=dict(op="fail", message="user error")), classical=True)
        p = json.loads(PARITY.read_text())
        p["blocks"].reverse()
        self.check(p, classical=True)
        p["inputs"][0]["name"] = "other"
        self.check(p, "entry parameters")

    def test_bad_edges(self):
        p = json.loads(PARITY.read_text())
        branch = p["blocks"][1]["term"]
        branch["cond"] = {"ref": "k"}
        self.check(p, "branch condition")
        branch["cond"] = B
        branch["zero"]["args"].reverse()
        self.check(p, "zero: edge to 2, parameter 'k'")
        branch["zero"]["args"].pop()
        self.check(p, "argument count mismatch (expected 2, got 1)")
        branch["zero"]["target"] = 4
        self.check(p, "unknown target 4")

    def test_conditional_measurement_join(self):
        p = graph(term=dict(op="br", cond=B, one=dict(target=1, args=[]), zero=dict(target=2, args=[])))
        p.update(qubits=1, registers=[dict(name="out", width=1)])
        p["blocks"].extend([
            dict(id=1, params=[], ops=[dict(op="measure", out="m", wire=0)],
                 term=dict(op="jump", edge=dict(target=3, args=[dict(ref="m")]))),
            dict(id=2, params=[], ops=[], term=dict(op="jump", edge=dict(target=3, args=[B]))),
            dict(id=3, params=[dict(name="b", type="Bool")], ops=[],
                 term=dict(op="return", bits=[dict(ref="b")]))])
        self.check(p)
        p["blocks"][2]["term"]["edge"]["args"] = [dict(ref="m")]
        self.check(p, "block 2: edge to 3, parameter 'b': undefined local 'm'")
        p["blocks"][2]["term"]["edge"]["args"] = []
        self.check(p, "argument count mismatch (expected 1, got 0)")

    def test_header_and_limits(self):
        p = graph()
        self.check(dict(p, params=["theta", "theta"]), "duplicate or invalid parameter")
        self.check(dict(p, registers=[dict(name="x", width=0)] * 2), "invalid output register")
        self.check(dict(p, registers=[dict(name="x", width=100001)]), "width exceeds")
        ports = [dict(name="a", type="Nat")] * 2
        p["inputs"] = p["blocks"][0]["params"] = ports
        self.check(p, "duplicate local 'a'")
        ports[0]["type"] = "String"
        self.check(p, "expected Bool or Nat")

    def test_local_scope_and_output(self):
        p = json.loads(HIT.read_text())
        ops = p["blocks"][1]["ops"]
        ops[1]["out"] = "prev"
        self.check(p, "block 1: instruction 1: duplicate local")
        ops[1]["out"] = "bit"
        ops.reverse()
        self.check(p, "undefined local 'bit'")
        ops.reverse()
        bits = p["blocks"][2]["term"]["bits"]
        bits[0] = {"ref": "bit"}
        self.check(p, "block 2: output 0: undefined local")
        bits[0] = N
        self.check(p, "expected Bool, got Nat")
        bits.clear()
        self.check(p, "expected 1 output bits")
        self.check(graph(dict(op="not", out="x", args=[dict(ref="x")])), "undefined local")
        self.check(graph(dict(op="not", out="1x", args=[B])), "invalid local")

    def test_primitives(self):
        signatures = dict.fromkeys(("and", "or", "xor"), [B, B])
        signatures.update(dict.fromkeys(("add", "mul", "sub", "lt", "eq"), [N, N]))
        signatures.update({"not": [B], "select": [B, N, N]})
        for op, args in signatures.items():
            with self.subTest(op=op):
                self.check(graph(dict(op=op, out="x", args=args)), classical=True)
                self.check(graph(dict(op=op, out="x", args=args[:-1])), "invalid arguments")
                wrong = args[:-1] + [N if args[-1] == B else B]
                self.check(graph(dict(op=op, out="x", args=wrong)), "invalid arguments")

    def test_natural_literals(self):
        for value in ("0", str(2**100), "9" * 4096):
            self.check(graph(dict(op="add", args=[N, {"nat": value}], out="sum")))
        for bad in ("", "-1", "00", "+1", "1.5", "1" * 4097, 1, True):
            self.check(graph(dict(op="add", args=[N, {"nat": bad}], out="x")), "instruction 0")

    def test_closed_schema(self):
        self.check(dict(graph(), extra=True), "unknown field")
        self.check(graph(dict(op="host", name="callback")), "unknown instruction")
        self.check(graph(term=dict(op="call")), "unknown terminator")
        p = json.loads(HIT.read_text())
        b = p["blocks"][1]
        for obj in (b, b["params"][0], b["ops"][0], b["term"], b["term"]["one"],
                    b["term"]["cond"], p["registers"][0], p["coefficients"]):
            obj["extra"] = True
            self.check(p, "")
            del obj["extra"]
        del b["ops"][0]["angles"]
        self.check(p, "instruction 0")

    def test_classical_refinement(self):
        phase = dict(op="gate", name="gphase", angles=["pi"], wires=[])
        for p in (graph(phase), dict(graph(), qubits=1), dict(graph(), params=["theta"]),
                  json.loads(HIT.read_text())):
            self.check(p)
            self.check(p, "LLCIR 2", classical=True)
        p = graph()
        p["coefficients"]["name"] = "custom"
        self.check(p)
        self.check(p, "LLCIR 2", classical=True)

    def test_shared_gate_checks(self):
        p = json.loads(HIT.read_text())
        ops = p["blocks"][1]["ops"]
        ops[1]["wire"] = 1
        self.check(p, "block 1, instruction 1: measure: operand 1")
        ops[1]["wire"] = 0
        ops.insert(0, ops.pop(2))
        ops[1] = dict(op="gate", name="cx", wires=[0, 0], angles=[])
        self.check(p, "instruction 1: cx: repeated operand")
        ops[1] = dict(op="gate", name="rz", wires=[0], angles=["theta"])
        self.check(p, "invalid or undeclared angle")
        p["params"] = ["theta"]
        self.check(p)
        p["coefficients"].update(name="llvqm.dyadic/3", features=["phase", "cyclotomic", "half"])
        self.check(p, "expected the dyadic Hadamard")
        p["coefficients"]["equations"] = [
            dict(vars=0, lhs=["h", "star"], rhs=["h"]),
            dict(vars=0, lhs=["2", "h", "*", "h", "*"], rhs=["1"]),
        ]
        self.check(p)
        ops[1]["angles"] = ["pi/32"]
        self.check(p, "unsupported angle in dyadic stage 3")

    def test_long_cycle(self):
        p = graph()
        p["entry"] = 0
        p["blocks"] = [dict(id=i, params=[], ops=[], term=dict(
            op="jump", edge=dict(target=(i + 1) % 4096, args=[]))) for i in range(4096)]
        self.check(p, classical=True)
        self.check(dict(p, qubits=100001), "width exceeds")
