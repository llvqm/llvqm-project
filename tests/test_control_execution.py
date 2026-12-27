"""Execution and live resumption of checked classical version 2 IR."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

import llvqm
from llvqm.core import DRIVER, block, flow
from test_control_ir import CLI, HIT, PARITY, graph


def ref(name):
    return dict(ref=name)


def nat(n):
    return dict(nat=str(n))


def op(name, out, *args):
    return dict(op=name, out=out, args=list(args))


def edge(target, *args):
    return dict(target=target, args=list(args))


def branch(cond, one, zero):
    return dict(op="br", cond=cond, one=one, zero=zero)


def ret(*bits):
    return dict(op="return", bits=list(bits))


def returned(bits, steps):
    return dict(status="returned", steps=steps, bits=bits)


class ClassicalExecution(unittest.TestCase):
    def cli(self, *args, source="", code=0):
        p = subprocess.run([CLI, "run", *args], input=source, text=True,
                           capture_output=True, timeout=30)
        self.assertEqual(p.returncode, code, p.stdout + p.stderr)
        if code == 0:
            self.assertEqual(p.stderr, "")
            return p.stdout.strip()
        self.assertEqual(p.stdout, "")
        self.assertTrue(p.stderr)
        return p.stderr.strip()

    def test_inputs_and_long_run(self):
        for n in (0, 6, 7, 100000):
            with self.subTest(n=n):
                inputs = json.dumps(dict(n=str(n)))
                result = self.cli(PARITY, "--inputs", inputs, "--json")
                self.assertEqual(json.loads(result), returned([bool(n % 2)], 5*n + 4))
        for fmt in ("llcir", "llqir"):
            self.assertEqual(self.cli("-", "--from", fmt, "--inputs", '{"n":"7"}',
                                      source=PARITY.read_text()), "1")

    def test_budget_at_return(self):
        args = [PARITY, "--inputs", '{"n":"7"}', "--json", "--max-steps"]
        for steps, location in [(0, (0, 0)), (4, (2, 1)), (38, (3, 0))]:
            error = json.loads(self.cli(*args, str(steps), code=3))
            self.assertEqual(error, dict(status="step_limit", steps=steps,
                                         block=location[0], instruction=location[1]))
        for steps in (39, 40):
            self.assertEqual(json.loads(self.cli(*args, str(steps))), returned([True], 39))
        with tempfile.TemporaryDirectory() as d:
            dst = Path(d)/"previous"
            dst.write_text("keep")
            self.cli(*args, "38", "-o", dst, code=3)
            self.assertEqual(dst.read_text(), "keep")
            self.cli(*args, "39", "-o", dst)
            self.assertEqual(json.loads(dst.read_text()), returned([True], 39))

    def test_cli_session(self):
        lines = self.cli(PARITY, "--inputs", '{"n":"7"}', "--session", source="0\n5\n33\n1\n")
        self.assertEqual([json.loads(s) for s in lines.splitlines()], [
            dict(status="running", steps=0, block=0, instruction=0),
            dict(status="running", steps=5, block=2, instruction=2),
            dict(status="running", steps=38, block=3, instruction=0),
            returned([True], 39)])
        self.cli(PARITY, "--inputs", '{"n":"7"}', "--session", source="-1\n", code=2)

    def test_live_state_and_isolation(self):
        inputs = dict(n="6")
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)/"loop.llcir"
            path.write_bytes(PARITY.read_bytes())
            with llvqm.ClassicalSession(path, inputs) as a, llvqm.ClassicalSession(PARITY, {"n": "7"}) as b:
                path.write_text("no longer a program")
                inputs["n"] = "5"
                for n in range(34):
                    state = a.advance(1)
                    self.assertEqual(state["steps"], n + 1)
                    self.assertEqual(a.advance(0), state)
                    self.assertEqual(state["status"], "running" if n < 33 else "returned")
                self.assertEqual(state, returned([False], 34))
                state["bits"][0] = True
                self.assertEqual(a.advance(100), returned([False], 34))
                self.assertEqual(b.advance(0)["steps"], 0)
                self.assertEqual(b.run(), returned([True], 39))
            with self.assertRaisesRegex(llvqm.Error, "closed"):
                a.advance(1)

    def test_all_primitives_and_large_naturals(self):
        a, b = dict(bool=True), dict(bool=False)
        big = 2**100 + 3
        p = graph(op("mul", "m", nat(big), nat(big)),
                  op("add", "x", ref("m"), nat(1)),
                  op("eq", "same", ref("x"), nat(big*big+1)),
                  op("sub", "z", nat(1), nat(big)),
                  op("lt", "lt", ref("z"), nat(1)),
                  op("not", "no", ref("lt")),
                  op("or", "yes", b, ref("lt")),
                  op("and", "both", ref("yes"), ref("same")),
                  op("xor", "flag", a, ref("both")),
                  op("select", "chosen", ref("flag"), nat(1), ref("z")),
                  op("eq", "zero", ref("chosen"), nat(0)),
                  op("select", "last", ref("both"), b, a),
                  term=ret(ref("zero"), ref("last"), ref("zero"), ref("no"), a, ref("flag")))
        p["registers"] = [dict(name="a", width=2), dict(name="b", width=4)]
        with llvqm.ClassicalSession(p) as s:
            self.assertEqual(s.run(), returned([True, False, True, False, True, False], 13))

    def test_named_ports_and_unselected_failure(self):
        p = graph(op("eq", "match", ref("n"), nat(2**100)),
                  term=branch(ref("ok"), edge(1, ref("match")), edge(2)))
        p["inputs"] = p["blocks"][0]["params"] = [
            dict(name="ok", type="Bool"), dict(name="n", type="Nat")]
        p["registers"] = [dict(name="result", width=1)]
        p["blocks"].extend([
            dict(id=1, params=[dict(name="b", type="Bool")], ops=[], term=ret(ref("b"))),
            dict(id=2, params=[], ops=[], term=dict(op="fail", message="disabled"))])
        with llvqm.ClassicalSession(p, {"n": str(2**100), "ok": True}) as session:
            self.assertEqual(session.advance(3), returned([True], 3))
        with llvqm.ClassicalSession(p, {"ok": False, "n": "0"}) as session:
            self.assertEqual(session.run(), dict(status="failed", block=2, instruction=0,
                                                  message="disabled", steps=3))

    def test_continue_and_break(self):
        # A zero counter continues with one. The next iteration breaks,
        # skipping the failure arm and returning the value carried on exit.
        k = [dict(name="k", type="Nat")]
        p = graph(term=dict(op="jump", edge=edge(1, nat(0))))
        p["registers"] = [dict(name="out", width=1)]
        p["blocks"].extend([
            dict(id=1, params=k, ops=[op("lt", "ok", ref("k"), nat(2))],
                 term=branch(ref("ok"), edge(2, ref("k")), edge(9))),
            dict(id=2, params=k, ops=[op("eq", "first", ref("k"), nat(0)),
                                      op("add", "next", ref("k"), nat(1))],
                 term=branch(ref("first"), edge(1, ref("next")), edge(3, ref("k")))),
            dict(id=3, params=k, ops=[op("eq", "one", ref("k"), nat(1))], term=ret(ref("one"))),
            dict(id=9, params=[], ops=[], term=dict(op="fail", message="missed break"))])
        with llvqm.ClassicalSession(p) as s:
            self.assertEqual(s.advance(6), dict(status="running", block=1, instruction=0, steps=6))
            self.assertEqual(s.advance(7), returned([True], 13))

    def test_self_loop_and_failure(self):
        with llvqm.ClassicalSession(graph(term=dict(op="jump", edge=edge(7)))) as s:
            for invalid in (-1, True, "5", 0.25):
                with self.assertRaises(llvqm.Error):
                    s.advance(invalid)
            for n, total in ((0, 0), (1, 1), (1000000, 1000001)):
                self.assertEqual(s.advance(n), dict(status="running", steps=total, block=7, instruction=0))
        failed = graph(term=dict(op="fail", message="abort"))
        with llvqm.ClassicalSession(failed) as s:
            first = s.advance(1)
            self.assertEqual(first, dict(status="failed", steps=1, block=7, instruction=0, message="abort"))
            self.assertEqual(s.run(), first)
        self.assertEqual(json.loads(self.cli("-", "--from", "llcir", "--json",
                                             code=1, source=json.dumps(failed))), first)
        with llvqm.ClassicalSession(graph()) as s:
            self.assertEqual(s.run(), returned([], 1))

    def test_inputs_and_options_rejected(self):
        for inputs, reason in [('{}', "missing input"), ('{"n":"0","x":true}', "unknown input"),
                               ('{"n":"01"}', "noncanonical"), ('{"n":true}', "expected Nat"),
                               ('{"n":7}', "decimal string"), ('{"n":"1","n":"2"}', "duplicate")]:
            self.assertIn(reason, self.cli(PARITY, "--inputs", inputs, code=1))
        for args in (["--max-steps", "-1"], ["--shots", "1"], ["--samples", ".25"],
                     ["--counts"], ["--max-qubits", "20"], ["--bind", "a=1"]):
            self.cli(PARITY, *args, code=2)
        self.cli("-", "--from", "llcir", source=json.dumps(flow(0, [block([])], 0)), code=2)
        result = self.cli("-", "--from", "llqir", "--max-steps", "1", "--json",
                          source=json.dumps(flow(0, [block([])], 0)))
        self.assertEqual(json.loads(result), dict(returned([], 1), path=[0], measurements=[], draws=0, shot=0))
        self.assertIn("missing input", self.cli(HIT, code=1))
        self.assertIn("QIR entry requires --inputs", self.cli(PARITY, "--jit", code=1))

    def test_native_session_checks_data_again(self):
        for data, msg in [(HIT.read_text(), "LLCIR 2"), (PARITY.read_text(), "duplicate")]:
            stream = json.dumps(json.loads(data)) + '\n{"n":"1","n":"2"}\n'
            p = subprocess.run([DRIVER, "--control-session"], input=stream,
                               capture_output=True, text=True, timeout=10)
            self.assertEqual((p.returncode, p.stdout), (1, ""))
            self.assertIn(msg, p.stderr)
