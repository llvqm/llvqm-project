"""Live measurement feedback and compatibility of the two reference paths."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

import llvqm
from test_control_ir import CLI, HIT, PARITY, graph

WANT = {"want": True}
ROW = [.75, .25, .75]
ARGS = [HIT, "--inputs", '{"want":true}']


def gate(name, *wires, angles=()):
    return dict(op="gate", name=name, wires=list(wires), angles=list(angles))


def measure(name, wire=0):
    return dict(op="measure", out=name, wire=wire)


def single(*ops, bits=(), width=1):
    p = graph(*ops, term=dict(op="return", bits=[dict(ref=b) for b in bits]))
    return dict(p, qubits=width, registers=[dict(name="out", width=len(bits))] if bits else [])


class Checkpoint(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.path = Path(d.name)/"shot.json"

    def resume_at(self, ir, cut, inputs=None, **opts):
        with llvqm.ControlSession(ir, inputs, trace_limit=100, **opts) as first:
            before = first.advance(cut)
            state = first.snapshot() if "draws" in before else None
            first.save_checkpoint(self.path)
            expected = first.advance(500)
            final = first.snapshot() if state else None
        with llvqm.ControlSession.restore(ir, self.path, trace_limit=100) as second:
            restored = second.advance(0)
            self.assertEqual(restored, dict(before, events=[]))
            if state:
                self.assertEqual(second.snapshot(), state)
            result = second.advance(500)
            self.assertEqual(result, dict(expected, events=expected["events"][cut:]))
            if state:
                self.assertEqual(second.snapshot(), final)
            self.assertEqual(result["status"], "returned")

    def test_entanglement_and_collapse(self):
        for action in (dict(op="reset", wire=0), measure("first")):
            p = single(gate("h", 0), gate("s", 0), gate("cx", 0, 1), action,
                       measure("a"), measure("b", 1), bits=["a", "b"], width=2)
            for cut in (3, 4):
                self.resume_at(p, cut, samples=[.25, .75, .1])
                self.resume_at(p, cut, seed=53, shot=7)
        # More than one transfer chunk, including the sign of an imaginary component.
        self.resume_at(single(gate("h", 12), gate("s", 12), measure("m", 12), bits=["m"], width=13),
                       2, seed=1)

    def test_loop_carried_and_structured(self):
        for opts in [dict(samples=ROW), dict(seed=0)]:
            for cut in (2, 3, 6):
                self.resume_at(HIT, cut, WANT, **opts)
        self.resume_at(PARITY, 6, {"n": "17"})
        p = llvqm.compile_source("""llc 2
control def loopData (n : Nat) : Bool := do
  let mut x : Int := -12
  let mut i := 0
  while i < n do
    x := x + 2
    i := i + 1
  return x == 0
#run loopData (input Nat "n")
""")
        self.resume_at(p, 10, {"n": "6"})

    def test_restore_bindings_and_restart(self):
        p = single(gate("rx", 0, angles=["theta"]), measure("m"), bits=["m"])
        p["params"] = ["theta"]
        with llvqm.ControlSession(p, bindings={"theta": "pi/2"}, samples=[.25]) as s:
            s.run()
            s.restart(samples=[.75])
            s.advance(1)
            s.save_checkpoint(self.path)
            result = s.run()
        with llvqm.ControlSession.restore(p, self.path) as s:
            self.assertEqual(s.run(), result)
            self.assertEqual(s.restart(samples=[.25])["shot"], 2)

    def test_optimized_cli_keeps_checkpoint_bindings(self):
        program = single(gate("h", 0), gate("h", 0), gate("rx", 0, angles=["theta"]),
                         measure("m"), bits=["m"])
        program["params"] = ["theta"]
        src = self.path.with_suffix(".llqir")
        src.write_text(json.dumps(program))

        def cli(*args):
            p = subprocess.run([CLI, "run", src, "--json", *args], capture_output=True, text=True, timeout=30)
            self.assertEqual(p.returncode, 0, p.stderr)
            return json.loads(p.stdout)

        for option, other in (("-O0", "-O2"), ("-O2", "-O0")):
            with self.subTest(option=option):
                start = [option, "--bind", "theta=pi/2", "--samples", ".25"]
                restore = [option, "--restore-checkpoint", self.path]
                save = ["--save-checkpoint", self.path]
                expected = cli(*start)
                cli(*start, "--max-steps", "0", *save)
                self.assertEqual(cli(*restore, "--max-steps", "1", *save)["steps"], 1)
                self.assertEqual(cli(*restore), expected)
                data = json.loads(self.path.read_text())
                self.assertEqual(data["specialization"], [["theta", "pi/2"]])
                self.assertEqual(data["bindings"], [])
                conflict = subprocess.run([CLI, "run", src, *restore, "--bind", "theta=pi"],
                                          capture_output=True, text=True, timeout=30)
                self.assertNotEqual(conflict.returncode, 0)
                self.assertIn("checkpoint already supplies", conflict.stderr)

                # Cancelling the pair of H gates changes the graph and the cursor.
                wrong = subprocess.run([CLI, "run", src, other, "--restore-checkpoint", self.path],
                                       capture_output=True, text=True, timeout=30)
                self.assertNotEqual(wrong.returncode, 0)
                self.assertIn("checkpoint program mismatch", wrong.stderr)

    def test_two_cli_processes(self):
        def cli(*args):
            return subprocess.run([CLI, "run", *args, "--json"], capture_output=True, text=True, timeout=45)
        for path, inputs, extra in [(HIT, WANT, ["--seed", "0"]), (HIT, WANT, ["--samples", ".75,.25"]),
                                    (PARITY, {"n": "5"}, [])]:
            args = [path, "--inputs", json.dumps(inputs), *extra]
            first = cli(*args, "--max-steps", "6", "--save-checkpoint", self.path)
            self.assertEqual(first.returncode, 0, first.stderr)
            self.assertEqual(json.loads(first.stdout)["steps"], 6)
            last = cli(path, "--restore-checkpoint", self.path)
            self.assertEqual(last.returncode, 0, last.stderr)
            self.assertEqual(last.stdout, cli(*args).stdout)
            saved = self.path.read_bytes()
            fail = cli(*args, "--max-steps", "200", "--save-checkpoint", self.path)
            self.assertNotEqual(fail.returncode, 0)
            self.assertEqual(saved, self.path.read_bytes())

    def test_atomic_write_and_unsupported_modes(self):
        from unittest.mock import patch
        with llvqm.ControlSession(HIT, WANT, seed=0) as s:
            s.advance(2)
            s.save_checkpoint(self.path)
            good = self.path.read_bytes()
            s.advance(1)
            with patch("llvqm.checkpoint.os.replace", side_effect=OSError("interrupted")):
                with self.assertRaisesRegex(OSError, "interrupted"):
                    s.save_checkpoint(self.path)
            self.assertEqual(list(self.path.parent.iterdir()), [self.path])
            self.assertEqual(self.path.read_bytes(), good)
            self.assertEqual(s.run()["status"], "returned")
        for path, inputs in [(HIT.parent/"host-v2.llc", {"n": "4"}), (HIT.parent/"bell.llq", {})]:
            with llvqm.ControlSession(path, inputs) as s:
                with self.assertRaisesRegex(llvqm.Error, "portable IR 2"):
                    s.save_checkpoint(self.path)
        r = subprocess.run([CLI, "run", HIT, "--restore-checkpoint", self.path, "--jit"],
                           capture_output=True, text=True, timeout=30)
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("interpreter shot", r.stderr)
        self.assertEqual(self.path.read_bytes(), good)

    def test_reject_bad_state(self):
        from llvqm.core import digest
        with llvqm.ControlSession(HIT, WANT, samples=ROW) as s:
            s.advance(3)
            s.save_checkpoint(self.path)
        saved = self.path.read_bytes()
        for p, opts, match in [(PARITY, {}, "program mismatch"), (HIT, {"max_qubits": 0}, "qubit"),
                               (HIT, {"jit": True}, "qJIT")]:
            with self.assertRaisesRegex(llvqm.Error, match):
                with llvqm.ControlSession.restore(p, self.path, **opts):
                    self.fail("unexpected restore")
        with self.assertRaisesRegex(llvqm.Error, "JSON"):
            self.path.write_bytes(saved[:-10])
            llvqm.ControlSession.restore(HIT, self.path)
        for patch in [dict(block=7), dict(instruction=99), dict(draws=3), dict(frame={}),
                      dict(frame=dict(bit="1", prev=False, w=True)), dict(qubits=0)]:
            data = json.loads(saved)
            del data["checksum"]
            data["cursor"].update(patch)
            data["checksum"] = digest(data)
            self.path.write_text(json.dumps(data))
            with self.assertRaisesRegex(llvqm.Error, "checkpoint"):
                with llvqm.ControlSession.restore(HIT, self.path):
                    self.fail("accepted malformed frame")
        for key, val in [("format", "llvqm.checkpoint/2"), ("encoding", "other"), ("state", ""),
                         ("state", "A"*43 + "="), ("unexpected", 1), ("specialization", [["theta"]])]:
            data = json.loads(saved)
            del data["checksum"]
            data[key] = val
            data["checksum"] = digest(data)
            self.path.write_text(json.dumps(data))
            with self.assertRaisesRegex(llvqm.Error, "checkpoint"):
                llvqm.ControlSession.restore(HIT, self.path)


class Feedback(unittest.TestCase):
    def cli(self, *args, stdin="", code=0):
        p = subprocess.run([CLI, "run", *args], input=stdin, text=True,
                           capture_output=True, timeout=30)
        self.assertEqual(p.returncode, code, p.stdout + p.stderr)
        if code:
            self.assertEqual(p.stdout, "")
            return p.stderr.strip()
        self.assertEqual(p.stderr, "")
        return p.stdout.strip()

    def test_replay(self):
        for program in (HIT, HIT.with_suffix(".llq"), json.loads(HIT.read_text())):
            for want, bit, draws, steps in [(False, True, 1, 7), (True, False, 2, 12)]:
                result = llvqm.run(program, ROW, inputs={"want": want})
                self.assertEqual(result, dict(status="returned", shot=0, draws=draws,
                                              steps=steps, bits=[bit]))
        self.assertEqual([r["bits"] for r in llvqm.run_samples(HIT, [ROW, [.25]], inputs=WANT)],
                         [[False], [True]])
        with self.assertRaisesRegex(llvqm.Error, "invalid draw 1"):
            list(llvqm.run_samples(HIT, [[.25], [.75]], inputs=WANT))

    def test_every_cut(self):
        expected = llvqm.run(HIT, ROW, inputs=WANT, trace_limit=12)
        self.assertFalse(expected["truncated"])
        events = expected["events"]
        self.assertEqual([e["index"] for e in events], list(range(12)))
        self.assertEqual([(e["index"], e["block"], e["instruction"], e["draws"], e["bit"])
                          for e in events if e["kind"] == "measure"],
                         [(2, 1, 1, 0, False), (7, 1, 1, 1, True)])
        for cut in range(13):
            with llvqm.ControlSession(HIT, WANT, samples=ROW, trace_limit=12) as s:
                paused = s.advance(cut)
                self.assertEqual(paused["events"], events[:cut])
                if cut < 12:
                    self.assertNotIn("bits", paused)
                    for field in ("block", "instruction", "draws", "shot"):
                        self.assertEqual(paused[field], events[cut][field])
                self.assertEqual(s.advance(0), paused)
                self.assertEqual(s.advance(12-cut), expected)
                self.assertEqual(s.advance(1000), expected)

    def test_snapshot_and_fresh_shot(self):
        with llvqm.ControlSession(HIT, WANT, samples=ROW, trace_limit=8) as s:
            initial = s.snapshot()
            self.assertEqual(initial["amplitudes"], [[1, 0], [0, 0]])
            with self.assertRaisesRegex(llvqm.Error, "running"):
                s.restart(samples=[])
            s.advance(2)
            self.assertAlmostEqual(s.snapshot(1, 1)["amplitudes"][0][0], 2**-.5)
            with self.assertRaisesRegex(llvqm.Error, "offset"):
                s.snapshot(2)
            self.assertEqual(s.advance(1)["draws"], 1)
            collapsed = s.snapshot()
            self.assertEqual(collapsed["amplitudes"], initial["amplitudes"])
            s.advance(3)
            self.assertEqual(s.snapshot(), collapsed)
            self.assertEqual(s.advance(5)["status"], "running")
            final = s.snapshot()
            self.assertEqual(final["amplitudes"], [[0, 0], [1, 0]])
            self.assertEqual(s.advance(1)["bits"], [False])
            self.assertEqual(s.snapshot(), final)
            r = s.restart(samples=[.25])
            self.assertEqual((r["shot"], r["steps"], r["draws"], r["events"]), (1, 0, 0, []))
            self.assertEqual(s.snapshot(), initial)
            self.assertEqual(s.run()["bits"], [True])
        with self.assertRaisesRegex(llvqm.Error, "closed"):
            s.snapshot()

    def test_conditional_gate_across_loop_edges(self):
        p = llvqm.load(HIT.parent/"feedback-v2.llq", verify_only=True)
        old = llvqm.load(HIT.parent/"feedback.llq")
        for row in ([.75, .1], [.25, .9]):
            r = llvqm.run(p, row, inputs={"rounds": "1"})
            self.assertEqual(r["bits"], llvqm.run(old, row)["bits"])
        empty = llvqm.run(p, [.1], inputs={"rounds": "0"})
        self.assertEqual((empty["draws"], empty["bits"]), (1, [False, False]))
        with llvqm.ControlSession(p, {"rounds": "2"}, samples=[.25, .75, .25], trace_limit=30) as s:
            self.assertEqual(s.advance(5)["draws"], 1)
            self.assertEqual(s.snapshot()["amplitudes"][1], [1, 0])
            s.advance(2)
            self.assertEqual(s.snapshot()["amplitudes"][3], [1, 0])
            # Second H acts on |1>, so the two nonzero entries have opposite signs.
            s.advance(7)
            before = s.snapshot()["amplitudes"]
            self.assertAlmostEqual(before[2][0], 2**-.5)
            self.assertAlmostEqual(before[3][0], -(2**-.5))
            r = s.run()
            self.assertEqual((r["draws"], r["bits"]), (3, [True, True]))
            self.assertEqual([e["name"] for e in r["events"] if e["kind"] == "gate"], ["h", "x", "h"])
            s.restart(samples=[.25, .25, .25])
            self.assertEqual(s.run()["bits"], [False, False])

    def test_spectator_interference(self):
        p = json.loads(HIT.read_text())
        p["qubits"] = 2
        entry, _, done = p["blocks"]
        entry["ops"] = [gate("h", 1)]
        done["ops"] = [gate("h", 1), measure("spectator", 1)]
        done["term"]["bits"] = [dict(ref="spectator")]
        with llvqm.ControlSession(p, WANT, samples=ROW[:2]+[.25]) as s:
            self.assertEqual(s.advance(7)["draws"], 1)
            # First wire collapsed to 0. The other is still coherent.
            for i, (re, im) in enumerate(s.snapshot()["amplitudes"]):
                self.assertAlmostEqual(re, 0 if i % 2 else 2**-.5)
                self.assertEqual(im, 0)
            self.assertEqual(s.advance(5)["draws"], 2)
            r = s.run()
            self.assertEqual((r["bits"], r["draws"]), ([False], 3))

    def test_reset_entangled_and_skipped(self):
        p = single(gate("h", 0), gate("cx", 0, 1), dict(op="reset", wire=0),
                   dict(op="barrier", wires=[0, 1]), measure("a"), measure("b", 1),
                   bits=["a", "b"], width=2)
        with llvqm.ControlSession(p, samples=[.25, .5, .9], trace_limit=20) as s:
            self.assertEqual(s.advance(2)["draws"], 0)
            self.assertEqual(s.advance(1)["draws"], 1)
            self.assertAlmostEqual(s.snapshot()["amplitudes"][2][0], 1)
            r = s.run()
            self.assertEqual((r["bits"], r["draws"]), ([False, True], 3))
            self.assertEqual(r["events"][2]["kind"], "reset")
            self.assertIsNone(r["events"][2]["out"])
        p = json.loads(HIT.read_text())
        p["blocks"][0]["term"] = dict(op="br", cond=dict(ref="want"),
                                      one=p["blocks"][0]["term"]["edge"],
                                      zero=dict(target=2, args=[dict(bool=True)]))
        p["blocks"][1]["ops"].insert(0, dict(op="reset", wire=0))
        r = llvqm.run(p, [], inputs={"want": False})
        self.assertEqual((r["bits"], r["draws"]), ([True], 0))
        self.assertEqual(llvqm.run(p, [.2, .2], inputs=WANT)["draws"], 2)

    def test_invalid_draw_does_not_collapse(self):
        for row in ([.75], [.75, -0.5], [.75, 1.0]):
            with llvqm.ControlSession(HIT, WANT, samples=row, trace_limit=9) as s:
                s.advance(7)
                state = s.snapshot()
                r = s.run()
                self.assertNotIn("bits", r)
                self.assertEqual((r["status"], r["block"], r["instruction"], r["draws"], r["steps"]),
                                 ("failed", 1, 1, 1, 8))
                self.assertEqual(r["events"][-1]["kind"], "fail")
                self.assertEqual(s.snapshot(), state)
                self.assertEqual(s.advance(1), r)
                s.restart(samples=[.25, 1.0])
                self.assertEqual(s.run()["draws"], 1)

    def test_long_retry(self):
        p = json.loads(HIT.read_text())
        with llvqm.ControlSession(p, WANT, samples=[.75]*1000 + [.25], trace_limit=3) as s:
            r = s.advance(5001)
            self.assertEqual((r["block"], r["instruction"], r["draws"]), (1, 0, 1000))
            self.assertTrue(r["truncated"])
            self.assertEqual(len(r["events"]), 3)
            r = s.advance(6)
            self.assertEqual((r["bits"], r["steps"], r["draws"]), ([True], 5007, 1001))
        self.assertEqual(len(p["blocks"]), 3)

    def test_unbounded_run_crosses_driver_slices(self):
        r = llvqm.run(HIT, [.75]*20000 + [.25], inputs=WANT, trace_limit=4)
        self.assertEqual((r["steps"], r["draws"], r["bits"]), (100007, 20001, [True]))
        self.assertEqual(len(r["events"]), 4)
        self.assertTrue(r["truncated"])

    def test_seed_stream(self):
        p = single(*(measure(f"m{i}") for i in range(3)))
        vectors = [(0, 0, [.8833108082136426, .43152799704850997, .026433771592597743]),
                   (0, 1, [.3632318716765004, .709589115738425, .5496243776563204]),
                   (2**64-1, 2, [.06726886661839682, .4871089909903149, .18562658578425995])]
        for seed, shot, expected in vectors:
            with llvqm.ControlSession(p, seed=seed, shot=shot, trace_limit=3) as s:
                s.advance(2)
                self.assertEqual([e["sample"] for e in s.run()["events"]], expected)
        shots = list(llvqm.run_shots(HIT, 6, inputs=WANT, seed=0))
        self.assertEqual([r["draws"] for r in shots], [2, 1, 1, 1, 1, 1])
        with llvqm.ControlSession(HIT, WANT, seed=0, shot=1) as s:
            self.assertEqual(s.run(), shots[1])
        self.assertEqual([json.loads(line) for line in
                          self.cli(*ARGS, "--seed", "0", "--shots", "6", "--json").splitlines()], shots)

    def test_binding_and_capacity(self):
        p = single(gate("ry", 0, angles=["theta"]), measure("b"), bits=["b"])
        p["params"] = ["theta"]
        self.assertEqual(llvqm.run(p, [.75], bindings={"theta": "pi"})["bits"], [True])
        with self.assertRaisesRegex(llvqm.Error, "unbound angle"):
            llvqm.run(p, [.25], max_steps=0)
        with self.assertRaisesRegex(llvqm.Error, "capacity"):
            llvqm.run(HIT, ROW, inputs=WANT, max_qubits=0)
        p = json.loads(HIT.read_text())
        p["params"] = ["theta"]
        p["coefficients"].update(name="llvqm.dyadic/3", features=["phase", "cyclotomic", "half"],
                                 equations=[dict(vars=0, lhs=["h", "star"], rhs=["h"]),
                                            dict(vars=0, lhs=["2", "h", "*", "h", "*"], rhs=["1"])])
        p["blocks"][2]["ops"] = [gate("rz", 0, angles=["theta"])]
        with self.assertRaisesRegex(llvqm.Error, "block 2, instruction 0.*stage 4"):
            llvqm.run(p, [], inputs=WANT, bindings={"theta": "pi/4"}, max_steps=0)
        self.assertEqual(llvqm.run(p, ROW, inputs=WANT, bindings={"theta": "pi/2"})["draws"], 2)
        phase = graph(gate("gphase", angles=["pi"]))
        with llvqm.ControlSession(phase, samples=[]) as s:
            self.assertEqual(s.run()["draws"], 0)
            self.assertAlmostEqual(s.snapshot()["amplitudes"][0][0], -1)

    def test_cli_limits(self):
        args = [*ARGS, "--samples", ".75,.25,.75"]
        rows = [json.loads(line) for line in self.cli(*args, "--session", stdin="3\n8\n1\n").splitlines()]
        self.assertEqual([r["steps"] for r in rows], [3, 11, 12])
        self.assertEqual(rows[-1], json.loads(self.cli(*args, "--json", "--max-steps", "12")))
        self.assertEqual(dict(rows[1], status="step_limit"),
                         json.loads(self.cli(*args, "--json", "--max-steps", "11", code=3)))
        self.assertEqual(json.loads(self.cli(*ARGS, "--samples", ".75", "--json", code=1))["draws"], 1)
        # First shot returns in seven steps, second shot exceeds the limit.
        with tempfile.TemporaryDirectory() as d:
            out = Path(d)/"results"
            out.write_text("keep")
            error = self.cli(HIT, "--inputs", '{"want":false}', "--seed", "0", "--shots", "2",
                             "--counts", "--max-steps", "7", "--json", "-o", out, code=3)
            self.assertEqual(json.loads(error)["shot"], 1)
            self.assertEqual(out.read_text(), "keep")
        self.cli(HIT, "--jit", "--samples-file", "missing", code=2)

    def test_classical_boundary(self):
        with self.assertRaisesRegex(llvqm.Error, "LLCIR 2"):
            with llvqm.ClassicalSession(HIT, WANT):
                self.fail()
        with llvqm.ControlSession(PARITY, {"n": "7"}) as s:
            with self.assertRaisesRegex(llvqm.Error, "no quantum state"):
                s.snapshot()
            self.assertEqual(s.run()["bits"], [True])

    def test_legacy_source_and_ir(self):
        path = HIT.parent/"adaptive.llq"
        ir = llvqm.load(path)
        for row in ([.25, .25, .25], [.25, .75, .25, .75]):
            expected = llvqm.run(ir, row)
            with llvqm.ControlSession(ir, samples=row) as s:
                self.assertEqual(s.advance(4)["draws"], 1)
                state = s.snapshot()
                self.assertEqual(s.advance(0)["steps"], 4)
                self.assertEqual(state, s.snapshot())
                r = s.run()
                self.assertEqual({k: r[k] for k in expected}, expected)
        rows = list(llvqm.run_shots(ir, 20, seed=9))
        with llvqm.ControlSession(path, seed=9) as s:
            for i, row in enumerate(rows):
                if i:
                    s.restart()
                r = s.run()
                self.assertEqual({k: r[k] for k in row}, row)
        with tempfile.TemporaryDirectory() as d:
            circuit = Path(d)/"adaptive.llqir"
            circuit.write_text(json.dumps(ir))
            args = [circuit, "--samples", ".25,.75,.25,.75"]
            ordinary = json.loads(self.cli(*args, "--json"))
            paused, done = map(json.loads, self.cli(*args, "--session", stdin="4\n100\n").splitlines())
            self.assertNotIn("bits", paused)
            self.assertEqual(paused["draws"], 1)
            self.assertEqual({k: done[k] for k in ordinary}, ordinary)
            result = Path(d)/"result.llcir"
            result.write_text(json.dumps(llvqm.load(HIT.parent/"parity.llc")))
            obs = self.cli(result, "--session", stdin="0\n1\n").splitlines()
            self.assertEqual(json.loads(obs[0])["status"], "running")
            self.assertEqual(json.loads(obs[1])["bits"], [True])
