"""LLC 2 and LLQ 2 share control lowering. Lean callbacks stay in the source process."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import llvqm
from test_classical import EX, CLI, QUANTUM, lean_env

PARITY = EX / "parity-v2.llc"
HIT = EX / "first-hit-v2.llq"
HOST = EX / "host-v2.llc"
SIMPLE = """control def main (x : Bool) : Bool := do
  return x

#run main (input Bool "x")
"""


def compile_body(body, **options):
    return llvqm.compile_source("llc 2\n" + body, filename="case.llc", **options)


class ControlSource(unittest.TestCase):
    def cli_result(self, *args, text=None):
        return subprocess.run([CLI, *args], input=text, text=True, capture_output=True, timeout=60)

    def cli(self, *args, text=None, code=0):
        p = self.cli_result(*args, text=text)
        self.assertEqual(p.returncode, code, p.stderr)
        if code:
            self.assertEqual(p.stdout, "")
            return p.stderr
        return p.stdout.strip()

    def test_structured_rows(self):
        src = """llc 2

structure Reading where
  good : Bool
  count : Int

structure Packet where
  reading : Reading
  valid : Bool

control def checkReading (p : Packet) (samples : Vector Int 2) (i : Nat) : Bool := do
  let item := samples[i]?
  let ok := match item with
    | none => false
    | some k => k == p.reading.count
  return ok && p.reading.good && p.valid

control def checkSigned (n : Nat) : Bool × Bool × Bool := do
  let recd : Reading := { good := true, count := -4 }
  let packet : Packet := { reading := recd, valid := true }
  let vs : Array Int := #[-4, 7]
  let valid ← checkReading packet vs n
  let mut v : Int := -3
  let mut i := 0
  while i < 3 do
    v := v + 1
    i := i + 1
  let z : Int8 := -128
  let test := narrow Int8 (z - 1)
  let overflow := match test with
    | none => true
    | some x => false
  return (valid, v == 0, overflow)

#run checkSigned (input Nat "n")
"""
        p = llvqm.compile_source(src)
        self.assertEqual(p, llvqm.compile_source(src.replace("llc 2", "llq 2")))
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)/"samples.llcir"
            path.write_text(json.dumps(p))
            self.assertEqual(llvqm.load(path, verify_only=True), p)
            for n in (0, 1, 2):
                with llvqm.ClassicalSession(path, {"n": str(n)}) as s:
                    self.assertEqual(s.advance(18)["status"], "running")
                    self.assertEqual(s.run()["bits"], [n == 0, True, True])

    def test_variant_after_measurement(self):
        src = """llq 2
control def decide (v : Sum Int UInt8) : Bool := do
  let ok := match v with
    | .inl x => x < 0
    | .inr y => y == 255
  return ok
control def shot : Bool × Bool := do
  let q ← qubit
  gate .h q
  let bit ← measure q
  let mut v : Sum Int UInt8 := .inl (-17)
  if bit then v := .inr 255
  let ok ← decide v
  return (bit, ok)
#run shot
"""
        p = llvqm.compile_source(src)
        for sample in [.25, .75]:
            with llvqm.ControlSession(p, samples=[sample]) as s:
                self.assertEqual(s.advance(3)["status"], "running")
                result = s.run()
                self.assertEqual(result["bits"], [sample < .5, True])
                self.assertEqual(result["draws"], 1)
        with self.assertRaisesRegex(llvqm.Error, "both inl/inr"):
            llvqm.compile_source(src.replace("| .inr y", "| .inl y"))
        # A tag on a portable join is a checked Bool lane.
        tag = next(b for b in p["blocks"] if b["params"] and len(b["params"]) >= 4)
        tag["params"][1]["type"] = "Nat"
        with self.assertRaises(llvqm.Error):
            llvqm.run(p, [.25])

    def test_integer_boundaries_and_empty_array(self):
        body = """control def limits (x : Int64) : Bool × Bool × Bool × Bool := do
  let y : UInt64 := 18446744073709551615
  let empty : Array Int := #[]
  let missing := match empty[0]? with
    | none => true
    | some v => false
  let safe := match narrow UInt64 (y + 1) with
    | some v => false
    | none => true
  return (x * y < -18446744073709551616, -x == 9223372036854775808, missing, safe)
#run limits (-9223372036854775808)
"""
        p = compile_body(body)
        with llvqm.ClassicalSession(p) as s:
            self.assertEqual(s.run()["bits"], [True]*4)
        for before, after, msg in [("-9223372036854775808", "-9223372036854775809", "outside Int64"),
                                   ("18446744073709551615", "-1", "outside UInt64"),
                                   ("Array Int := #[]", "Array Int := #[true]", "type mismatch")]:
            with self.assertRaisesRegex(llvqm.Error, msg):
                compile_body(body.replace(before, after))

    def test_same_graph_and_live_session(self):
        source = PARITY.read_text()
        ir = llvqm.compile_source(source)
        self.assertEqual(ir, llvqm.compile_source(source.replace("llc 2", "llq 2")))
        self.assertEqual((ir["format"], len(ir["blocks"])), ("llvqm.ir/2", 4))
        self.assertEqual([len(b["params"]) for b in ir["blocks"]], [1, 2, 2, 1])
        with llvqm.ClassicalSession(PARITY, {"n": "7"}) as session:
            self.assertEqual(session.advance(38), dict(status="running", block=3, instruction=0, steps=38))
            self.assertEqual(session.advance(1), dict(status="returned", bits=[True], steps=39))
        for n in (0, 6, 7):
            with llvqm.ClassicalSession(ir, {"n": str(n)}) as session:
                self.assertEqual(session.run(), dict(status="returned", bits=[bool(n % 2)], steps=5*n+4))

    def test_ordinary_lean_and_bit_layout(self):
        p = compile_body("""namespace Demo
def choose (f : Nat → Nat) := f 3
def twice (n : Nat) := n * 2
control def collect (x : Nat) (b : Bool) : Unit × Vector Bool 3 × Option Bool := do
  let bits := #v[b, x == 6, b]
  if b then return ((), bits, some false)
  return ((), bits, none)
#run collect (choose twice) (input Bool "enabled")
end Demo
""")
        for b in [True, False]:
            with llvqm.ClassicalSession(p, {"enabled": b}) as session:
                self.assertEqual(session.run()["bits"], [b, True, b, b, False])

    def test_helper_return_and_loop_scope(self):
        p = compile_body("""control def nextValue (n : Nat) : Nat := do
  if n == 0 then return 1
  return n + 1
control def count (n : Nat) : Bool × Bool := do
  let mut k : Nat := 0
  let mut odd := false
  while k < n do
    let j ← nextValue k
    k := j
    if k == 1 then continue
    repeat
      odd := !odd
      break
    if k == 4 then break
  return (odd, k == 4)
#run count (input Nat "n")
""")
        for n in range(8):
            with llvqm.ClassicalSession(p, {"n": str(n)}) as session:
                self.assertEqual(session.advance(200)["bits"], [n == 2 or n >= 4, n >= 4])

    def test_tail_call_without_a_return(self):
        p = compile_body("""control def waitForBit (x : Bool) : Bool := do
  if x then fail "stopped"
  repeat
    continue
control def forward (x : Bool) : Bool := do
  return waitForBit x
#run forward (input Bool "v0")
""")
        for x in [True, False]:
            with llvqm.ClassicalSession(p, {"v0": x}) as s:
                result = s.advance(100)
                self.assertEqual(result["status"], "failed" if x else "running")
                if x:
                    self.assertEqual(result["message"], "stopped")

    def test_repeat_failure_and_select(self):
        p = compile_body("""control def decideBit (x y : Bool) : Bool := do
  if x then
    if y then fail "stop"
    return select y false x
  else if y then return x || y
  else
    repeat
      continue
#run decideBit (input Bool "x") (input Bool "y")
""")
        for x, y, status in [(True, True, "failed"), (False, False, "running"),
                             (True, False, "returned"), (False, True, "returned")]:
            with llvqm.ClassicalSession(p, {"x": x, "y": y}) as s:
                r = s.advance(100)
                self.assertEqual(r["status"], status)
                if status == "returned":
                    self.assertEqual(r["bits"], [True])
                else:
                    self.assertNotIn("bits", r)

    def test_wire_helpers_and_static_lists(self):
        src = (EX/"qfor-v2.llq").read_text()
        ir = llvqm.compile_source(src)
        self.assertEqual(ir["qubits"], 4)
        self.assertEqual([p["name"] for p in ir["inputs"]], ["one"])
        gates = [op["wires"] for b in ir["blocks"] for op in b["ops"] if op.get("name") == "cx"]
        self.assertEqual(gates, [[0, 3], [1, 3], [1, 3], [2, 3]])
        for one in (False, True):
            result = llvqm.run(ir, [.25, .75, .25, .75], inputs={"one": one})
            self.assertEqual((result["bits"], result["draws"]), ([one, False], 4))

    def test_static_ranges_are_scoped_and_acyclic(self):
        ir = llvqm.compile_source("""llq 2
control def sample : Bool × Bool := do
  let a ← qubit
  let b ← qubit
  let mut total := 0
  let i := 7
  qfor static i in [1:4] do
    let k := i
    total := total + k
    qfor static a in [a, b] do
      gate .x a
  qfor static _ in [:0] do
    total := 100
    let unused ← measure b
  qfor static q in [] do
    reset q
  let bit ← measure b
  return (bit, total + i == 13)
#run sample
""")
        self.assertEqual((ir["qubits"], len(ir["blocks"])), (2, 1))
        ops = ir["blocks"][0]["ops"]
        self.assertEqual([op["wires"] for op in ops if op["op"] == "gate"], [[0], [1]]*3)
        self.assertEqual(llvqm.run(ir, [.25])["bits"], [True, True])

    def test_static_wire_errors(self):
        src = """llq 2
control def pair (x y : Qubit) : Unit := do
  cx x y
  return ()
control def test (n : Nat) : Unit := do
  let q ← qubit
  BODY
  return ()
#run test 2
"""
        for body, reason in [
                ("pair q q", "duplicate wire"), ("pair q n", "static wire"),
                ("let x ← host Nat.succ q", "wire is not a classical value"),
                ("qfor static i in [:n] do reset q", "literal bound"),
                ("qfor static i in [:0] do reset n", "static wire"),
                ("qfor static i in [:0] do cx q q", "distinct|duplicate|repeated"),
                ("qfor static i in [:2] do let a ← qubit", "allocation must be static"),
                ("qfor static i in [:2] do break", "break"),
                ("qfor static i in [:100001] do reset q", "size budget")]:
            with self.subTest(body=body), self.assertRaisesRegex(llvqm.Error, reason):
                llvqm.compile_source(src.replace("BODY", body))
        with self.assertRaisesRegex(llvqm.Error, "cannot be an entry"):
            llvqm.compile_source(src.replace("BODY", "reset q").replace("#run test 2", "#run pair 0 1"))
        with self.assertRaisesRegex(llvqm.Error, "LLC 2"):
            compile_body("control def a : Unit := do\n  qfor static i in [:0] do return ()\n  return ()\n#run a")

    def test_scoped_loops_match_ordinary_loops(self):
        src = (EX/"qrepeat-v2.llq").read_text()
        ordinary = src.replace("qwhile k < rounds using [coin, data]", "while k < rounds")
        ordinary = ordinary.replace("qrepeat using [coin]", "repeat")
        ir = llvqm.compile_source(src)
        self.assertEqual(ir, llvqm.compile_source(ordinary))
        for rounds, draws, expected in [(0, [.25], False), (1, [.25, .75, .25, .25, .25], True),
                                        (2, [.25]*5, False)]:
            with self.subTest(rounds=rounds):
                result = llvqm.run(ir, draws, inputs={"rounds": str(rounds)})
                self.assertEqual((result["bits"], result["draws"]), ([expected], len(draws)))

    def test_scoped_loop_continue_and_wire_aliases(self):
        src = """llq 2
control def go : Bool × Bool := do
  let a ← qubit
  let b ← qubit
  let mut i := 0
  qwhile i < 2 using [a, b] do
    i := i + 1
    if i == 1 then continue
    qfor static w in [a] do
      qrepeat using [w]
        gate .h w
        let hit ← measure w
        if !hit then continue
        break
    gate .x b
  let first ← measure a
  let second ← measure b
  return (first, second)
#run go
"""
        ir = llvqm.compile_source(src)
        result = llvqm.run(ir, [.75, .25, .25, .25])
        self.assertEqual((result["bits"], result["draws"]), ([True, True], 4))

    def test_scoped_loop_errors(self):
        src = """llq 2
control def touch (q : Qubit) : Unit := do
  gate .x q
  return ()
control def go (n : Nat) : Unit := do
  let a ← qubit
  let b ← qubit
  BODY
  return ()
#run go 1
"""
        for body, reason in [
                ("qwhile a using [a] do break", "wire is not a classical value"),
                ("qwhile n using [a] do break", "expected Bool"),
                ("qrepeat using [a, a] break", "duplicate wire"),
                ("qrepeat using [n] break", "static wire"),
                ("qwhile false using [a] do touch b", "outside.*using"),
                ("qrepeat using [a]\n    let bit ← measure b\n    break", "outside.*using"),
                ("qrepeat using [a]\n    qwhile false using [b] do break\n    break", "outside.*using"),
                ("qwhile false using [a] do\n    qfor static a in [b] do reset a", "outside.*using"),
                ("qrepeat using [a]\n    let bit ← measure a\n  until bit", "unexpected token"),
                ("repeat\n    let bit ← measure a\n  until bit", "unsupported control statement")]:
            with self.subTest(body=body), self.assertRaisesRegex(llvqm.Error, reason):
                llvqm.compile_source(src.replace("BODY", body))
        for loop in ("qwhile true using [] do", "qrepeat using []"):
            with self.subTest(loop=loop), self.assertRaisesRegex(llvqm.Error, "require LLQ 2"):
                compile_body(f"control def go : Unit := do\n  {loop}\n    break\n  return ()\n#run go")

    def test_retry_graph(self):
        p = json.loads(self.cli("compile", HIT))
        self.assertEqual((p["qubits"], len(p["blocks"])), (1, 3))
        attempt = p["blocks"][1]
        self.assertEqual([i["op"] for i in attempt["ops"]], ["gate", "measure", "not", "eq"])
        self.assertEqual(attempt["term"]["zero"]["target"], attempt["id"])
        self.assertEqual(len(attempt["term"]["one"]["args"]), 1)
        self.assertEqual(self.cli("run", HIT, "--inputs", '{"want":true}', "--samples", ".75,.25"), "0")
        with self.assertRaisesRegex(llvqm.Error, "LLCIR 2"):
            llvqm.export(p, "llcir")
        with self.assertRaisesRegex(llvqm.Error, "LLC 2"):
            compile_body(HIT.read_text().partition("\n")[2])
        with self.assertRaisesRegex(llvqm.Error, "static"):
            llvqm.compile_source(HIT.read_text().replace("    gate", "    let anc ← qubit\n    gate"))

    def test_quantum_host_requires_both_capabilities(self):
        src = HIT.read_text().replace(
            "control def", "def decideHit (want bit : Bool) := want == bit\n\ncontrol def"
        ).replace("if bit == want then", "let hit ← host decideHit want bit\n    if hit then")
        info = json.loads(self.cli("inspect", "-", text=src))
        self.assertEqual(info["hosts"], ["firstHit → decideHit"])
        self.assertFalse(info["classical"])
        self.assertEqual((info["blocks"], info["qubits"]), (3, 1))
        self.assertIn("host-only", self.cli("compile", "-", text=src, code=1))
        result = json.loads(self.cli("run", "-", "--inputs", '{"want":true}', "--samples", ".75,.25",
                                     "--trace-limit", "12", text=src))
        self.assertEqual((result["bits"], result["draws"], result["steps"]), ([False], 2, 12))
        self.assertEqual([e["index"] for e in result["events"] if e["kind"] == "host"], [4, 9])
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)/"host.llq"
            path.write_text(src)
            with llvqm.ControlSession(path, {"want": True}, samples=[.75, .25]) as session:
                self.assertEqual(session.advance(4)["draws"], 1)
                before = session.snapshot()
                self.assertEqual(session.advance(1)["steps"], 5)
                self.assertEqual(session.snapshot(), before)
                self.assertEqual(session.run()["bits"], [False])
                session.restart(samples=[.25])
                self.assertEqual(session.run()["bits"], [True])

    def test_wires_and_angles(self):
        p = llvqm.compile_source("""llq 2
control def pair : Bool := do
  let a ← qubit
  let b ← qubit
  applyGate .rz [a] ["pi/2"]
  cx a b
  barrier [a, b]
  reset a
  let bit ← measure b
  return bit
#run pair
""")
        ops = p["blocks"][0]["ops"]
        self.assertEqual([op.get("name", op["op"]) for op in ops], ["rz", "cx", "barrier", "reset", "measure"])
        self.assertEqual(ops[0]["angles"], ["pi/2"])

    def test_angle_parameters(self):
        src = EX/"turn-v2.llq"
        ir = json.loads(self.cli("compile", src))
        self.assertEqual(ir["params"], ["theta"])
        self.assertEqual(ir["inputs"], [])
        bound = json.loads(self.cli("compile", src, "--bind", "theta=pi/3"))
        self.assertEqual(bound["params"], [])
        self.assertEqual(bound["blocks"][0]["ops"][0]["angles"], ["pi/3"])
        self.assertEqual(self.cli("run", src, "--bind", "theta=pi/3", "--samples", ".2"), "1")
        self.assertEqual(self.cli("run", src, "--bind", "theta=0", "--samples", ".2", "-O2"), "0")
        with self.assertRaisesRegex(llvqm.Error, "theta"):
            llvqm.run(ir, [.2])
        self.assertEqual(llvqm.run(ir, [.2], bindings={"theta": "pi/3"})["bits"], [True])

    def test_angle_declaration_constraints(self):
        for decl, reason in [
                ("qparam pi", "invalid angle"),
                ("qparam theta\n  qparam theta", "duplicate angle"),
                ("let q ← qubit\n  qparam theta", "must precede"),
                ("if true then\n    qparam theta", "must precede")]:
            with self.subTest(decl=decl), self.assertRaisesRegex(llvqm.Error, reason):
                llvqm.compile_source(f"llq 2\ncontrol def go : Unit := do\n  {decl}\n  return ()\n#run go")
        with self.assertRaisesRegex(llvqm.Error, "requires LLQ 2"):
            compile_body("control def go : Unit := do\n  qparam theta\n  return ()\n#run go")

    def test_compiled_runtime_preserves_host_shots(self):
        from llvqm.control_runtime import runtime_options
        src = """llq 2
def same (b : Bool) := b
control def test : Bool := do
  let q ← qubit
  gate .h q
  let b ← measure q
  let r ← host same b
  return r
#run test
"""
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)/"Runtime.llq"
            path.write_text(src)
            def shot():
                with llvqm.ControlSession(path, seed=13, trace_limit=16) as session:
                    return session.run()
            self.assertTrue(runtime_options())
            with patch("llvqm.control.runtime_options", wraps=runtime_options) as native:
                result = shot()
                native.assert_called_once()
            with patch("llvqm.control_runtime.BUILD", Path(d)):
                self.assertFalse(runtime_options())
                self.assertEqual(shot(), result)

    def test_host_session_and_chain(self):
        info = json.loads(self.cli("inspect", HOST))
        self.assertEqual(info["mode"], "host-only")
        self.assertEqual(info["hosts"], ["hasFactor → checkFactor → divisible"])
        self.assertNotIn("ir", info)
        self.assertIn("host-only", self.cli("verify", HOST))
        with llvqm.ClassicalSession(HOST, {"n": "25"}) as s:
            before = s.advance(4)
            self.assertEqual(before["instruction"], 0)
            self.assertEqual(s.advance(0), before)
            self.assertEqual(s.advance(1), dict(status="running", block=before["block"], instruction=1, steps=5))
            self.assertEqual(s.run()["bits"], [True])
        source = HOST.read_text().replace("llc 2", "llq 2")
        self.assertEqual(self.cli("run", "-", "--inputs", '{"n":"29"}', text=source), "0")

    def test_host_cli_session_and_budget(self):
        args = ["run", HOST, "--inputs", '{"n":"25"}']
        reply = self.cli(*args, "--session", text="4\n1\n100\n")
        results = [json.loads(row) for row in reply.splitlines()]
        self.assertEqual([r["steps"] for r in results], [4, 5, 32])
        self.assertEqual(results[-1], dict(bits=[True], status="returned", steps=32))
        limited = json.loads(self.cli(*args, "--max-steps", "5", "--json", code=3))
        self.assertEqual(limited, dict(results[1], status="step_limit"))
        self.assertIn("missing input", self.cli("run", HOST, code=1))
        with tempfile.TemporaryDirectory() as d:
            output = Path(d)/"device"
            result = self.cli_result("build", HOST, "--target", "kingston", "--json", "-o", output)
            self.assertEqual(result.returncode, 1)
            manifest = json.loads(result.stdout)
            self.assertEqual(manifest["files"], [])
            self.assertIn("host-only", manifest["diagnostics"][0]["message"])
            self.assertFalse(output.exists())

    def test_host_result_and_static_values(self):
        src = """llc 2
def pickIndex (xs : List Nat) (i : Nat) := xs[i]?.getD 0
def nextIndex (i : Nat) := pickIndex [7, 8, 9] i
control def probe (n : Nat) : Bool := do
  let x : Nat ← host nextIndex n
  return x == nextIndex 1
#run probe (input Nat "n")
"""
        self.assertEqual(self.cli("run", "-", "--from", "llc", "--inputs", '{"n":"1"}', text=src), "1")
        self.assertEqual(self.cli("run", "-", "--from", "llc", "--inputs", '{"n":"0"}', text=src), "0")
        implicit = src.replace("← host nextIndex n", ":= nextIndex n")
        with self.assertRaisesRegex(llvqm.Error, r"example.llc:5:.*host"):
            llvqm.compile_source(implicit, filename="example.llc")

    def test_unselected_host_and_preserved_output(self):
        src = """llc 2
def flipBit (x : Bool) := !x
control def choose (x : Bool) : Bool := do
  if false then
    let b ← host flipBit x
    return b
  return x
#run choose (input Bool "x")
"""
        with tempfile.TemporaryDirectory() as d:
            old = Path(d)/"out.llcir"
            old.write_text("keep")
            for command in ("compile", "export"):
                err = self.cli(command, "-", "--from", "llc", "-o", old, text=src, code=1)
                self.assertIn("choose → flipBit", err)
                self.assertEqual(old.read_text(), "keep")
            self.assertEqual(self.cli("run", "-", "--from", "llc", "--inputs", '{"x":true}', text=src), "1")
            unused = src.partition("#run")[0] + SIMPLE
            self.assertEqual(json.loads(self.cli("inspect", "-", "--from", "llc", text=unused))["mode"], "portable")

    def test_whole_file(self):
        for extra in (QUANTUM, """control def unused : Bool := do
  if false then
    let q ← qubit
    let b ← measure q
    return b
  return true
""", "def unused := if false then qubit else qubit\n", "#eval IO.println 3\n"):
            with self.subTest(extra=extra), self.assertRaises(llvqm.Error):
                compile_body(SIMPLE + extra)

    def test_imported_classical_and_hidden_quantum(self):
        with tempfile.TemporaryDirectory() as d:
            Path(d, "Library.lean").write_text(
                "import LLVQM\ndef pick (x : Bool) := !x\n" + QUANTUM +
                "def hidden (x : Bool) := match unused with | .done y => y | _ => x\n")
            subprocess.run(["lean", "-o", "Library.olean", "Library.lean"], cwd=d, env=lean_env(), check=True)
            src = "llc 2\nimport Library\n" + SIMPLE.replace("return x", "let y ← host pick x\n  return y")
            self.assertEqual(self.cli("run", "-", "--from", "llc", "-I", d, "--inputs", '{"x":true}', text=src), "0")
            with self.assertRaisesRegex(llvqm.Error, "LLC 2"):
                llvqm.compile_source(src.replace("pick", "hidden"), paths=[d])
            with self.assertRaisesRegex(llvqm.Error, "LLC 2"):
                compile_body("import Library\n" + SIMPLE + "def unusedAlias := hidden\n", paths=[d])

    def test_local_host_rule_in_an_import(self):
        with tempfile.TemporaryDirectory() as d:
            Path(d, "Library.lean").write_text("""import LLVQM
def firstId (x : Bool) := x
def secondId (x : Bool) := x
@[local csimp] theorem same : @firstId = @secondId := by sorry
def pick (x : Bool) := firstId x
""")
            subprocess.run(["lean", "-o", "Library.olean", "Library.lean"], cwd=d,
                           env=lean_env(), check=True, capture_output=True)
            for kind in ("llc", "llq"):
                src = kind + " 2\nimport Library\n" + SIMPLE.replace("return x", "let y ← host pick x\n  return y")
                with self.subTest(kind=kind), self.assertRaisesRegex(llvqm.Error, "cannot inspect sorry"):
                    llvqm.compile_source(src, paths=[d])

    def test_typed_host_and_classical_dependencies(self):
        for definition in (
            "def rule (x : Bool) : IO Bool := pure x",
            "unsafe def rule (x : Bool) : Bool := !x",
            "def rule (x : Bool) : Bool := by sorry",
        ):
            with self.subTest(definition=definition), self.assertRaises(llvqm.Error):
                compile_body(definition + "\n" + SIMPLE.replace("return x", "let y ← host rule x\n  return y"))
        bad = SIMPLE.replace("return x", "if x then\n    x := false\n  return x")
        with self.assertRaisesRegex(llvqm.Error, "case.llc:4:5: error: .*immutable"):
            compile_body(bad)

    def test_type_and_scope_errors(self):
        for replacement, reason in [
                ("return Bool.not x", "host"), ("let b ← host Nat.succ x\n  return b", "mismatch"),
                ("let b ← host IO.println x\n  return x", "host arguments"),
                ("x := true\n  return x", "immutable"), ("break", "outside a loop"),
                ("if x then return true", "missing return"), ("return x + 1", "invalid arguments"),
                ("if x then\n    let z := false\n  return z", "z"),
                ("return main x", "recursive")]:
            with self.subTest(replacement=replacement), self.assertRaisesRegex(llvqm.Error, reason):
                compile_body(SIMPLE.replace("return x", replacement))

    def test_headers_ports_and_versions(self):
        for body, reason in [(SIMPLE.replace('Bool "x"', 'Nat "x"'), "expected Bool"),
                             (SIMPLE + "#run main true", "multiple"),
                             (SIMPLE.partition("#run")[0], "missing #run"),
                             ("control def f : Nat := do return 0\n#run f", "bit encoding")]:
            with self.subTest(body=body), self.assertRaisesRegex(llvqm.Error, reason):
                compile_body(body)
        with self.assertRaisesRegex(llvqm.Error, "entry"):
            llvqm.compile_source(PARITY.read_text(), entry="main true")
        with self.assertRaisesRegex(llvqm.Error, "llc 2"):
            llvqm.compile_source(HIT.read_text(), filename="bad.llc")
        with tempfile.TemporaryDirectory() as d:
            dst = Path(d)/"loop.llcir"
            self.cli("compile", PARITY, "-o", dst)
            self.assertEqual(self.cli("run", dst, "--inputs", '{"n":"6"}'), "0")
            self.assertEqual(llvqm.load(dst, verify_only=True), llvqm.load(PARITY, verify_only=True))
            self.assertIn("LLCIR 2", self.cli("compile", HIT, "-o", dst, code=1))
            self.assertEqual(self.cli("run", dst, "--inputs", '{"n":"7"}'), "1")
