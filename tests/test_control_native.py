"""Direct execution of checked LLVQM control graphs on the local LLVM backend."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import llvqm
from llvqm import qir
from test_control_export import MAX, WANT, arithmetic, compute, count_up, guarded_add, swap
from test_control_feedback import gate, measure, single
from test_control_ir import CLI, HIT, PARITY, graph


class ControlJIT(unittest.TestCase):
    def test_guarded_uint64(self):
        for ir, n, budget in [(guarded_add(), MAX-1, 10), (guarded_add(), MAX, 10),
                              (count_up(), MAX, 40), (count_up(), 17, 100)]:
            opts = dict(inputs={"n": str(n)}, max_steps=budget, trace_limit=budget)
            self.assertEqual(llvqm.run(ir, jit=True, **opts), llvqm.run(ir, **opts))

    def test_live_loop(self):
        args = dict(inputs=WANT, samples=[.75, .25], trace_limit=20)
        with llvqm.ControlSession(HIT, jit=True, **args) as native, llvqm.ControlSession(HIT, **args) as ref:
            child = native._child
            for n in [0] + [1]*12 + [100]:
                self.assertEqual(native.advance(n), ref.advance(n))
                self.assertEqual(native.snapshot(1, 1), ref.snapshot(1, 1))
            with self.assertRaisesRegex(llvqm.Error, "offset"):
                native.snapshot(2)
            for samples in ([.75], [.75, -1], [.75, 1], [.25, 2]):
                self.assertEqual(native.restart(samples=samples), ref.restart(samples=samples))
                self.assertEqual(native.advance(7), ref.advance(7))
                state = native.snapshot()
                self.assertEqual(native.run(), ref.run())
                self.assertEqual(native.snapshot(), state)
            self.assertIs(native._child, child)
        self.assertEqual(child.poll(), 0)

    def test_alu_and_failure(self):
        for p in [arithmetic(), swap(), graph(), graph(term=dict(op="fail", message="halt α"))]:
            self.assertEqual(llvqm.run(p, jit=True, trace_limit=40), llvqm.run(p, trace_limit=40))
        with llvqm.ClassicalSession(PARITY, {"n": str(MAX)}, jit=True) as s:
            with self.assertRaisesRegex(llvqm.Error, "no quantum state"):
                s.snapshot()
            self.assertEqual(s.advance(19), llvqm.run(PARITY, inputs={"n": str(MAX)}, max_steps=19))
        spin = graph(term=dict(op="jump", edge=dict(target=7, args=[])))
        with llvqm.ClassicalSession(spin, jit=True) as s:
            self.assertEqual(s.advance(0)["steps"], 0)
            self.assertEqual(s.advance(100000)["steps"], 100000)
            self.assertEqual(s.advance(1)["steps"], 100001)
            with self.assertRaisesRegex(llvqm.Error, "running shot"):
                s.restart()

    def test_seed_reset_and_reuse(self):
        p = single(gate("h", 0), gate("cx", 0, 1), dict(op="barrier", wires=[1, 0]),
                   dict(op="reset", wire=0), measure("x"), measure("other", 1),
                   bits=["other", "x"], width=2)
        opts = dict(seed=MAX, shot=MAX, trace_limit=6)
        with llvqm.ControlSession(p, jit=True, **opts) as j, llvqm.ControlSession(p, **opts) as ref:
            for _ in range(4):
                self.assertEqual(j.run(), ref.run())
                self.assertEqual(j.snapshot(), ref.snapshot())
                self.assertEqual(j.restart(), ref.restart())
        self.assertEqual(list(llvqm.run_shots(HIT, 32, inputs=WANT, seed=0, jit=True)),
                         list(llvqm.run_shots(HIT, 32, inputs=WANT, seed=0)))
        opts = dict(inputs=WANT, samples=[.75]*20000 + [.25], trace_limit=4)
        self.assertEqual(llvqm.run(HIT, jit=True, **opts), llvqm.run(HIT, **opts))

    def test_gates(self):
        p = single(gate("ry", 0, angles=["theta"]), gate("gphase", angles=["pi/4"]),
                   measure("m"), bits=["m"])
        p["params"] = ["theta"]
        opts = dict(bindings={"theta": "pi/2"}, samples=[.75], trace_limit=4)
        with llvqm.ControlSession(p, jit=True, **opts) as j, llvqm.ControlSession(p, **opts) as ref:
            self.assertEqual(j.advance(2), ref.advance(2))
            for left, right in zip(j.snapshot()["amplitudes"], ref.snapshot()["amplitudes"]):
                self.assertAlmostEqual(complex(*left), complex(*right))
            self.assertEqual(j.run(), ref.run())
        self.assertNotIn(b"llvqm_tick", llvqm.export(p, "qir", bindings=opts["bindings"]))

    def test_gate_set(self):
        from test_cudaq import check
        ops = check.vocabulary()["blocks"][0]["ops"]
        ir = single(*(gate(op["name"], *op["wires"], angles=op["angles"]) for op in ops), width=3)
        with llvqm.ControlSession(ir, jit=True) as j, llvqm.ControlSession(ir) as ref:
            self.assertEqual(j.run(), ref.run())
            for a, b in zip(j.snapshot()["amplitudes"], ref.snapshot()["amplitudes"], strict=True):
                self.assertAlmostEqual(complex(*a), complex(*b), places=12)
        self.assertIn(b"r1<cudaq::ctrl>", llvqm.export(ir, "cudaq"))

    def test_untaken_branch(self):
        one = dict(target=1, args=[])
        zero = dict(target=2, args=[])
        program = graph(term=dict(op="br", cond=dict(bool=False), one=one, zero=zero))
        program["qubits"] = 1
        program["blocks"] += [
            dict(id=1, params=[], ops=[measure("skip")], term=dict(op="jump", edge=one)),
            dict(id=2, params=[], ops=[], term=dict(op="return", bits=[]))]
        # An unchosen infinite loop must consume neither steps nor draws.
        result = llvqm.run(program, [], jit=True, max_steps=4, trace_limit=4)
        self.assertEqual(result, llvqm.run(program, [], max_steps=4, trace_limit=4))
        self.assertEqual((result["steps"], result["draws"], result["bits"]), (2, 0, []))
        program["blocks"][1]["ops"].append(compute("add", "overflow", MAX, 1))
        with self.assertRaisesRegex(llvqm.Error, "block 1, instruction 1"):
            llvqm.run(program, [], jit=True, max_steps=4)

    def test_before_llvm(self):
        growing = json.loads(PARITY.read_text())
        growing["blocks"][2]["ops"][0]["op"] = "add"
        with patch.object(qir, "llvm", side_effect=AssertionError("unexpected LLVM call")):
            for p, opts, reason in [
                (growing, dict(inputs={"n": "1"}), "block 2, instruction 0"),
                (graph(compute("add", "v", MAX, 1)), {}, "block 7, instruction 0"),
                (single(gate("x", 1)), {}, "operand 1 out of range"),
                (single(width=25), dict(max_qubits=26), "hard limit"),
                (HIT.parent/"host-v2.llc", {}, "host-only"),
            ]:
                with self.subTest(reason=reason), self.assertRaisesRegex(llvqm.Error, reason):
                    llvqm.run(p, jit=True, max_steps=0, **opts)

    def cli(self, *args, stdin="", code=0):
        proc = subprocess.run([CLI, *args], input=stdin, text=True, capture_output=True, timeout=60)
        self.assertEqual(proc.returncode, code, proc.stderr)
        return proc

    def test_cli(self):
        args = ["run", HIT, "--inputs", json.dumps(WANT), "--jit", "--samples", ".75,.25"]
        rows = self.cli(*args, "--session", stdin="3\n8\n1\n")
        states = [json.loads(line) for line in rows.stdout.splitlines()]
        self.assertEqual([s["steps"] for s in states], [3, 11, 12])
        self.assertEqual(states[-1]["bits"], [False])
        limited = self.cli(*args, "--max-steps", "11", "--json", code=3)
        self.assertEqual(json.loads(limited.stderr), dict(states[1], status="step_limit"))
        self.assertEqual(self.cli("run", PARITY.with_suffix(".llc"), "--inputs", '{"n":"7"}',
                                  "--jit").stdout.strip(), "1")
        batch = self.cli("qjit", HIT.with_suffix(".llq"), "--samples", ".75,.25",
                         stdin='{"want":false}\n{}\n{"want":true}\n', code=1)
        first, bad, second = map(json.loads, batch.stdout.splitlines())
        self.assertEqual(first["schema"], "llvqm.qjit/2")
        self.assertEqual(first["orc"]["engine"], "llvm-orc")
        self.assertIn("want", bad["error"])
        self.assertNotEqual(first["orc"]["bitcodeSha256"], second["orc"]["bitcodeSha256"])
        self.assertEqual((first["decoded"], second["decoded"]), ([True], [False]))
        batch = self.cli("qjit", HIT, "--request", json.dumps(WANT), "--counts", "--seed", "0",
                         "--shots", "6")
        self.assertEqual([v["count"] for v in json.loads(batch.stdout)["counts"]], [1, 5])
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)/"old"
            path.write_text("unchanged")
            self.cli(*args, "--max-steps", "1", "-o", path, code=3)
            self.assertEqual(path.read_text(), "unchanged")


# Exercise the generated C++ dispatch and return conventions with scripted
# outcomes. This is not a quantum simulator. ci/check_cudaq.py uses the SDK.
SCRIPTED = r"""
#include <vector>
#include <cstddef>
#define __qpu__
namespace cudaq {
struct wire { bool value = false; };
using qvector = std::vector<wire>;
static int cursor;
template<class F, class... Args>
auto run(std::size_t n, F f, Args... args) {
  std::vector<std::vector<bool>> result;
  while (n--) {
    cursor = 0;
    result.push_back(f(args...));
  }
  return result;
}
}
void h(cudaq::wire &q) { q.value = cudaq::cursor++ % 2; }
void x(cudaq::wire &q) { q.value = !q.value; }
void reset(cudaq::wire &q) { q.value = false; }
bool mz(cudaq::wire &q) { return q.value; }
"""


class CudaqDispatch(unittest.TestCase):
    def test_compiled_dispatch(self):
        ir = json.loads(HIT.read_text())
        parity = json.loads(PARITY.read_text())
        feedback = llvqm.load(HIT.parent/"feedback-v2.llq", verify_only=True)
        reset = single(gate("x", 0), measure("before"), dict(op="reset", wire=0), measure("after"),
                       bits=["before", "after", "before"])
        cases = [(ir, {}, ["true"], "0"), (ir, {"inputs": WANT}, [], "0"),
                 (parity, {"input_bits": 5}, ["31"], "1"),
                 (feedback, {"inputs": {"rounds": "2"}}, [], "11"),
                 (swap(), {}, [], "01"), (arithmetic(), {}, [], "10"), (reset, {}, [], "101")]
        with tempfile.TemporaryDirectory() as d:
            p = Path(d)
            (p/"cudaq.h").write_text(SCRIPTED)
            for graph_ir, opts, args, expected in cases:
                with self.subTest(args=args, expected=expected):
                    (p/"test.cpp").write_bytes(llvqm.export(graph_ir, "cudaq", **opts))
                    proc = subprocess.run(["c++", "-std=c++20", "-I.", "test.cpp", "-o", "test"],
                                          capture_output=True, text=True, cwd=d, timeout=60)
                    self.assertEqual(proc.returncode, 0, proc.stderr)

                    def invoke(*argv):
                        return subprocess.run([p/"test", *argv], capture_output=True, text=True, timeout=5)

                    output = invoke(*args)
                    self.assertEqual(output.returncode, 0, output.stderr)
                    self.assertEqual(output.stdout, f"sample {expected} 1024\n")
                    if graph_ir is parity:
                        for invalid in ("32", "01", "-1", "9x", str(MAX+1)):
                            self.assertNotEqual(invoke(invalid).returncode, 0)
                    elif args:
                        self.assertEqual(invoke("false").stdout, "sample 1 1024\n")
                        self.assertNotEqual(invoke("invalid").returncode, 0)
