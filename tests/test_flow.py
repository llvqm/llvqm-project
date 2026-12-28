from copy import deepcopy
import io
import json
import os
import random
from pathlib import Path
import subprocess
import tempfile
import unittest

import llvqm as l
from llvqm.core import ROOT, block, flow, instruction as op
from llvqm.metrics import check_isa, metrics
from llvqm.corpus import mine, replay_all, rewrite, validate_rule

EX = ROOT / "examples"
CASES = [([.25,.25,.25],"000"), ([.75,.75,.25],"000"),
         ([.75,.25,.75,.25],"100"), ([.25,.75,.25,.75],"111"),
         ([.25,.75,.75,.75],"100"), ([.75,.25,.25,.25],"111")]


def word(result):
    return "".join("1" if x else "0" for x in result["bits"])


def roundtrip(ir, fmt):
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / ("test." + fmt)
        path.write_bytes(l.export(ir, fmt))
        return l.load(path)


class Core(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ir = l.load(EX / "adaptive.llq")
        cls.rot = l.load(EX / "rotations.llq")
        cls.bell = l.load(EX / "bell.llq")

    def test_pass_requirements(self):
        measure = op("measure", 0)
        ir = flow(1, [block([op("x", 0), op("x", 0), measure], [0])], 1)
        ir["coefficients"]["name"] = "bare"
        self.assertEqual(l.kernel(ir, "passes"), ["x", "cx", "ccx", "z", "cz", "swap", "cswap"])
        direct = l.optimize(ir)
        self.assertEqual(direct["blocks"], [block([measure], [0])])
        self.assertEqual(direct, l.optimize(ir, ["x"]))
        result, history = l.trace(ir)
        self.assertEqual(result, direct)
        self.assertEqual(l.replay(ir, history), direct)
        self.assertNotIn("h", history[0]["pass"])
        for name, feature in (("h", "hadamard"), ("ch", "hadamard"), ("merge-rz", "phase"),
                              ("cy", "phase"), ("t", "phase"), ("fold-phase", "cyclotomic"),
                              ("fold-rotations", "cyclotomic")):
            with self.assertRaisesRegex(l.Error, f"pass {name}.*{feature}"):
                l.optimize(ir, ["x", name])
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp)/"c.llqir"
            src.write_text(json.dumps(ir))
            cmd = [ROOT/"bin/llvqm", "opt", src]
            self.assertEqual(json.loads(subprocess.check_output(cmd)), direct)
            failed = subprocess.run([*cmd, "--passes", "x,h"], capture_output=True, text=True)
            self.assertNotEqual(failed.returncode, 0)
            self.assertIn("hadamard", failed.stderr)
            self.assertFalse(failed.stdout)
        ir["blocks"][0]["ops"] = [op("h", 0), op("h", 0), measure]
        with self.assertRaisesRegex(l.Error, "missing .*hadamard"):
            l.optimize(ir)
        ir["coefficients"]["features"] = ["hadamard"]
        self.assertEqual(l.optimize(ir, ["h"])["blocks"], direct["blocks"])
        self.assertEqual(l.optimize(ir, ["x"]), ir)

    def test_u3_stage_checks_the_combined_scalar(self):
        src = """llq 1
def turn (a b c : String) : Circuit Bool := do
  let q ← qubit
  applyGate .u3 [q] [a, b, c]
  measure q
#circuit turn "pi/2" "pi/4" "7*pi/4" with { coefficients := .dyadic 3 }"""
        ir = l.compile_source(src)
        self.assertEqual(ir, roundtrip(ir, "llqir"))
        self.assertEqual(l.run(ir, [.25])["bits"], [True])
        symbolic = l.compile_source(src, 'turn "pi/2" "pi/4" "l" with '
                                    '{ params := ["l"], coefficients := .dyadic 3 }')
        self.assertEqual(l.kernel(ir, "lower"), l.kernel(symbolic, "lower", bindings=[["l", "7*pi/4"]]))
        for value, reason in [("0", "combined scalar"), ("pi/8", "argument 2"), ("1/4", "radian")]:
            with self.subTest(angle=value):
                with self.assertRaisesRegex(l.Error, reason):
                    l.kernel(symbolic, "lower", bindings=[["l", value]])
                with self.assertRaisesRegex(l.Error, reason):
                    l.compile_source(src.replace("7*pi/4", value))
        self.assertEqual(l.compile_source(src.replace("7*pi/4", "0").replace("dyadic 3", "dyadic 4"))
                         ["coefficients"]["name"], "llvqm.dyadic/4")

    def test_finite_stages(self):
        def source(k, gate, angle):
            return f"""llq 1
def body : Circuit Bool := do
  let q ← qubit
  gate .h q
  applyGate .{gate} [q] ["{angle}"]
  measure q
#circuit body with {{ coefficients := LLVQM.Coefficients.dyadic {k} }}"""
        for k in (3, 4):
            ir = l.compile_source(source(k, "p", "pi/4"))
            self.assertEqual(ir["coefficients"]["name"], f"llvqm.dyadic/{k}")
            self.assertEqual(len(ir["coefficients"]["equations"]), 2)
            self.assertEqual(ir, roundtrip(ir, "llqir"))
            self.assertEqual(ir, roundtrip(ir, "llq"))
            self.assertEqual(l.optimize(ir)["coefficients"], ir["coefficients"])
            standard = deepcopy(ir)
            standard["coefficients"] = flow(0, [block([])], 0)["coefficients"]
            for sample in [.25, .75]:
                self.assertEqual(l.run(ir, [sample]), l.run(standard, [sample]))
        with self.assertRaisesRegex(l.Error, r"input.llq:5:\d+: error: rz argument 0 \(pi/4\).*1/16 turns.*stage 4"):
            l.compile_source(source(3, "rz", "pi/4"))
        with self.assertRaisesRegex(l.Error, r"input.llq:5:\d+: error: p argument 0 \(0.3\).*radian.*outside every"):
            l.compile_source(source(3, "p", "0.3"), "body with { coefficients := .dyadic 3 }")
        with self.assertRaisesRegex(l.Error, r"input.llq:5:\d+: error: p argument 0 \(pi/3\).*1/6 turns.*outside every"):
            l.compile_source(source(3, "p", "pi/3"))
        with self.assertRaisesRegex(l.Error, "stage k"):
            l.compile_source(source(2, "p", "pi/4"))
        ir = l.compile_source(source(4, "rz", "pi/4"))
        self.assertIsNone(l.kernel(ir, "lower")["coefficients"]["name"])
        bad = deepcopy(ir)
        bad["coefficients"]["features"].remove("half")
        with self.assertRaisesRegex(l.Error, "inverse of two"):
            l.kernel(bad)
        bad = deepcopy(ir)
        bad["coefficients"]["equations"][0]["rhs"] = ["h", "neg"]
        with self.assertRaisesRegex(l.Error, "involution"):
            l.kernel(bad)
        ir["coefficients"]["name"] = "llvqm.dyadic/1000000000"
        ir["blocks"][0]["ops"][1]["angles"] = ["-pi/1024"]
        self.assertEqual(l.kernel(ir), ir)
        for angle in ["pi/3", "0.125", "pi/8+1/4"]:
            ir["blocks"][0]["ops"][1]["angles"] = [angle]
            with self.assertRaisesRegex(l.Error, "unsupported angle"):
                l.kernel(ir)

    def test_stage_rechecks_exact_bindings(self):
        ir = l.compile_source("""llq 1
def body : Circuit Unit := do
  let q ← qubit
  applyGate .rz [q] ["theta"]
#circuit body with {params := ["theta"], coefficients := LLVQM.Coefficients.dyadic 3}""")
        for action in ("bind", "lower", "expand", "run"):
            with self.subTest(action=action):
                l.kernel(ir, action, bindings=[["theta", "pi/2"]])
                angle = "pi/4" if action == "bind" else "theta"
                with self.assertRaisesRegex(l.Error, rf"block 0, instruction 0: rz argument 0 \({angle}\).*1/16 turns.*stage 4"):
                    l.kernel(ir, action, bindings=[["theta", "pi/4"]])
        with self.assertRaisesRegex(l.Error, "unbound angle"):
            l.kernel(ir, "lower")

        for angle in ("theta", "theta+pi/4"):
            ir["blocks"][0]["ops"][0]["angles"] = [angle]
            with self.assertRaisesRegex(l.Error, "--bind"):
                l.export(ir, "qasm")
        self.assertIn(b"rz(", l.export(ir, "qasm", [["theta", "pi/4"]]))
        ir["blocks"][0]["ops"][0]["angles"] = ["theta"]
        with self.assertRaisesRegex(l.Error, "unsupported angle"):
            l.export(ir, "qasm", [["theta", "pi/4"]])
        self.assertIn(b"rz(", l.export(ir, "qasm", [["theta", "pi/2"]]))
        ir["coefficients"] = self.bell["coefficients"]
        self.assertIn(b"input float[64] theta", l.export(ir, "qasm"))

    def test_optimizer_checks_bindings_on_its_input(self):
        def circuit(second):
            ir = flow(1, [block([op("h", 0), op("p", 0, angles=["theta"]), op("p", 0, angles=[second]),
                                 op("h", 0), op("measure", 0)], [0])], 1, params=["theta"])
            ir["coefficients"] = l.compile_source("""llq 1
def body : Circuit Unit := pure ()
#circuit body with {coefficients := LLVQM.Coefficients.dyadic 3}""")["coefficients"]
            return ir
        with tempfile.TemporaryDirectory() as folder:
            source, saved = Path(folder)/"c.llqir", Path(folder)/"trace.json"
            for second, bad in (("-theta", "0.3"), ("theta", "pi/8")):
                source.write_text(json.dumps(circuit(second)))
                subprocess.run([ROOT/"bin/llvqm", "opt", source, "--trace", saved], check=True, capture_output=True)
                for args in (["opt", source], ["replay", source, "--trace", saved]):
                    with self.subTest(command=args[0], angle=bad):
                        attempt = subprocess.run([ROOT/"bin/llvqm", *args, "--bind", "theta="+bad],
                                                 capture_output=True, text=True)
                        self.assertEqual((attempt.returncode, attempt.stdout), (1, ""))
                        self.assertIn("block 0, instruction 1: p argument 0", attempt.stderr)
                        subprocess.run([ROOT/"bin/llvqm", *args, "--bind", "theta=pi/4"],
                                       check=True, capture_output=True)

    def test_declared_segments_on_both_branches(self):
        ir = flow(2, [
            block([op("x", 1), op("h", 1), op("measure", 1, slot=1)], [1]),
            block([op("reset", 1), op("h", 1), op("measure", 1, slot=2)], [2]),
            block([op("measure", 0)], test=0, one=1, zero=0)], 1)
        ir["coefficients"]["name"] = "declared"
        with self.assertRaisesRegex(l.Error, "block 1, instruction 1: h: missing .*hadamard"):
            l.kernel(ir)
        ir["blocks"][1]["ops"].pop(1)
        with self.assertRaisesRegex(l.Error, "block 0, instruction 1: h: missing .*hadamard"):
            l.kernel(ir)
        ir["coefficients"]["features"] = ["hadamard"]
        self.assertEqual(word(l.run(ir, [.25, .25])), "1")
        self.assertEqual(word(l.run(ir, [.25, .75])), "0")

    def test_readout(self):
        for samples, expected in CASES:
            shot = l.run(self.ir, samples)
            self.assertEqual(word(shot), expected)
            self.assertEqual(len(shot["measurements"]), len(samples))
        with self.assertRaises(l.Error):
            l.run(self.ir, [.25,.75])

    def test_ir_and_dsl(self):
        for fmt in ("llqir", "llq"):
            restored = roundtrip(self.ir, fmt)
            for samples, expected in CASES:
                self.assertEqual(word(l.run(restored, samples)), expected)
        wide = roundtrip(l.load(EX / "wide.llq"), "llq")
        self.assertEqual(len(wide["blocks"]), 1)
        self.assertEqual(wide["blocks"][0]["output"], list(range(32)))

    def test_reordered_terminal_readout(self):
        # Reordering the measurements themselves would change sample consumption.
        ops = [op("measure", i, slot=i) for i in range(17)]
        ir = flow(17, [block(ops, list(reversed(range(17))))], 17)
        self.assertEqual(roundtrip(ir, "llq"), ir)

        # The consecutive measurements span a jump and the public order is cyclic.
        ops = [op("measure", (i + 2) % 129, slot=i) for i in range(129)]
        output = list(range(1, 129)) + [0]
        ir = flow(129, [block(ops[65:], output), block(ops[:65], test=-2)], 129)
        self.assertEqual(roundtrip(ir, "llq")["blocks"], [block(ops, output)])

    def test_projected_terminal_readout(self):
        ops = [op("h", 0), op("h", 1), op("measure", 0, slot=9),
               op("measure", 1, slot=4), op("measure", 0, slot=7)]
        for output in ([4, 9, 4, -1, -2], [-1] * 64 + [9, -2], []):
            with self.subTest(output=output):
                ir = flow(2, [block(ops, output)], len(output))
                restored = roundtrip(ir, "llq")
                self.assertEqual(len(restored["blocks"]), 1)
                samples = [.25, .75, .75]
                expected, actual = (l.run(p, samples) for p in (ir, restored))
                self.assertEqual(actual["bits"], expected["bits"])
                self.assertEqual([b for _, b in actual["measurements"]], [True, False, True])

    def test_recorded_measurement_loops(self):
        source = """llq 1

def rounds (n m : Nat) : Circuit (Vector Bool m) := do
  let q ← qubit
  let _ ← measure q
  let mut bits : Array Bool := #[]
  for _ in [:n] do
    gate .x q
    bits := bits.push (← measure q)
    reset q
    bits := bits.push (← measure q)
  return Vector.ofFn fun i => bits.getD i.val true

def bound : Circuit Bool := do
  let bs ← rounds 1 2
  return bs[0] && !bs[1]

def adaptive : Circuit (Vector Bool 2) := do
  let q ← qubit
  gate .h q
  let mut bits : Array Bool := #[]
  for _ in [:2] do
    if bits.getD 0 false then gate .x q
    bits := bits.push (← measure q)
  return Vector.ofFn fun i => bits.getD i.val false

def inverted : Circuit (Vector Bool 1) := do
  let q ← qubit
  let mut bits : Array Bool := #[]
  for _ in [:1] do
    bits := bits.push (!(← measure q))
  return Vector.ofFn fun i => bits.getD i.val false
"""
        sites = {}
        ir = l.compile_source(source, "rounds 32 65", locations=sites)
        b, = ir["blocks"]
        self.assertEqual(b["output"], [*range(1, 65), -2])
        self.assertEqual([sites[0, k]["line"] for k in range(5)], [5, 8, 9, 10, 11])
        shot = l.run(ir, [.25]*97)
        self.assertEqual(word(shot), "10"*32 + "1")
        self.assertEqual(shot["draws"], 97)
        self.assertEqual(word(l.run(l.compile_source(source, "bound"), [.25]*4)), "1")
        self.assertEqual(word(l.run(l.compile_source(source, "inverted"), [.25])), "1")
        feedback = l.compile_source(source, "adaptive")
        self.assertTrue(any(b["test"] >= 0 for b in feedback["blocks"]))
        self.assertEqual(word(l.run(feedback, [.25]*2)), "10")
        self.assertEqual(word(l.run(feedback, [.75]*2)), "00")

    def test_readout_aliases_and_counter_bounds(self):
        source = """llq 1
abbrev Flag := Bool
abbrev Syndrome (n : Nat) := Vector Flag n
abbrev Buffer := Array Flag

def collect (n : Nat) : Circuit (Syndrome n) := do
  let q ← qubit
  let mut out : Syndrome n := Vector.replicate n false
  for h : i in [0:n] do
    gate .h q
    let b : Flag ← measure q
    out := out.set! i b
  return out

def countBits (n : Nat) : Circuit (Syndrome n) := do
  let qs ← (Vector.range 100).mapM fun _ => qubit
  let mut seen : Buffer := #[]
  let mut i := 0
  for _ in [:n] do
    if h : i < 50 then
      seen := seen.push (← measure qs[i])
    i := i + 1
  return Vector.ofFn fun i => seen.getD i.val false

def feedback : Circuit (Syndrome 2) := do
  let q ← qubit
  let mut seen : Buffer := #[]
  for _ in [:2] do
    gate .h q
    if seen.getD 0 false then gate .x q
    seen := seen.push (← measure q)
  return Vector.ofFn fun i => seen.getD i.val false
"""
        ir = l.compile_source(source, "collect 64")
        ops = [gate for k in range(64) for gate in (op("h", 0), op("measure", 0, slot=k))]
        self.assertEqual(ir, flow(1, [block(ops, list(range(64)))], 64))
        ir = l.compile_source(source, "countBits 60")
        ops = [op("measure", k, slot=k) for k in range(50)]
        self.assertEqual(ir, flow(100, [block(ops, [*range(50), *([-1]*10)])], 60))
        feedback = l.compile_source(source, "feedback")
        self.assertTrue(any(b["test"] >= 0 for b in feedback["blocks"]))

    def test_collected_rounds(self):
        source = """llq 1
def parity (a b s : Qubit) : Circuit Unit := do
  cx a s
  cx b s

def rec (r d : Nat) : Circuit (Vector Bool (r*(d-1))) := do
  let qs ← (Vector.range d).mapM fun _ => qubit
  let s ← qubit
  let mut seen : Array Bool := #[]
  for _ in [:r] do
    for i in [:d-1] do
      if h : i + 1 < d then
        cx qs[i] s
        cx qs[i+1] s
        seen := seen.push (← measure s)
        reset s
  return Vector.ofFn fun i => seen.getD i.val false

def helper (n : Nat) : Circuit (Vector Bool n) := do
  let a ← qubit
  let b ← qubit
  let s ← qubit
  let mut seen : Array Bool := #[]
  for _ in [:n] do
    parity a b s
    seen := seen.push (← measure s)
    reset s
  return Vector.ofFn fun i => seen.getD i.val false

def twice (n : Nat) : Circuit (Vector Bool (2*n)) := do
  let q ← qubit
  let mut seen : Array Bool := #[]
  for _ in [:n] do
    seen := seen.push (← measure q)
  gate .h q
  for _ in [:n] do
    seen := seen.push (← measure q)
  return Vector.ofFn fun i => seen.getD i.val false
"""
        # One continuation for each outcome would exceed the limit from 20 measurements on.
        def rounds(pairs):
            return [o for k, (a, b) in enumerate(pairs)
                    for o in (op("cx", a, 9), op("cx", b, 9), op("measure", 9, slot=k), op("reset", 9))]
        sites = {}
        ir = l.compile_source(source, "rec 8 9", locations=sites)
        ops = rounds([(i, i+1) for _ in range(8) for i in range(8)])
        self.assertEqual(ir, flow(10, [block(ops, list(range(64)))], 64))
        self.assertEqual([sites[0, k]["line"] for k in range(252, 256)], [13, 14, 15, 16])
        self.assertEqual([sites[0, 2][k] for k in ("text", "wireName")],
                         ["        seen := seen.push (← measure s)", "s"])
        ir = l.compile_source(source, "helper 64")
        ops = [dict(o, wires=[2 if w == 9 else w for w in o["wires"]]) for o in rounds([(0, 1)]*64)]
        self.assertEqual(ir, flow(3, [block(ops, list(range(64)))], 64))
        ir = l.compile_source(source, "twice 32")
        ops = [op("measure", 0, slot=k) for k in range(64)]
        self.assertEqual(ir, flow(1, [block(ops[:32] + [op("h", 0)] + ops[32:], list(range(64)))], 64))

    def test_long_loop_body(self):
        source = """llq 1
def rec (n : Nat) : Circuit (Vector Bool n) := do
  let q ← qubit
  let mut seen : Array Bool := #[]
  for _ in [:n] do
""" + "    gate .h q\n"*160 + """    seen := seen.push (← measure q)
  return Vector.ofFn fun i => seen.getD i.val false
"""
        ops = [o for k in range(24) for o in [op("h", 0)]*160 + [op("measure", 0, slot=k)]]
        self.assertEqual(l.compile_source(source, "rec 24"), flow(1, [block(ops, list(range(24)))], 24))

    def test_nested_blocks_are_elaborated_once(self):
        def ticks(depth, wire):
            with tempfile.TemporaryDirectory() as tmp:
                log = Path(tmp)/"log"
                source = f"""llq 1
open Lean Elab Term in
elab "tick% " t:term : term <= type => do
  (← IO.FS.Handle.mk {json.dumps(str(log))} .append).putStrLn "tick"
  elabTerm t type
def c (q : Qubit) : Circuit Unit := do
"""
                for i in range(depth):
                    pad = "    "*i
                    source += f"{pad}  for _ in [:1] do\n{pad}    let _ ← (do\n"
                pad = "    "*depth
                source += f"{pad}  gate .h (tick% {wire}){' : Circuit Unit)'*depth}\n#run do c (← qubit)\n"
                try:
                    l.compile_source(source)
                except l.Error as e:
                    self.assertIn("nope", str(e))
                return log.read_text().count("tick")
        self.assertEqual([ticks(d, "q") for d in (1, 5)], [1, 1])
        # Lean's own elaborator reports the error in a second pass.
        self.assertEqual([ticks(d, "nope") for d in (1, 5)], [2, 2])

    def test_custom_vector_readout(self):
        source = """llq 1
instance inverted : Readout (Vector Bool 1) where
  width := 1
  encode v := v.map (!·)
  decode v := some (v.map (!·))
instance : Readout (Vector Bool 32) where
  width := 32
  encode v := v.map (!·)
  decode v := some (v.map (!·))
instance : Readout (Vector Bool 33) where
  width := 33
  encode := id
  decode := some
  direct := some ⟨rfl, fun _ => rfl⟩

def terminal : Circuit (Vector Bool 1) := do
  let q ← qubit
  gate .x q
  measureAll #v[q]

def bound : Circuit (Vector Bool 1) := do
  let q ← qubit
  gate .x q
  let b ← measure q
  return #v[b]

def wide (n : Nat) : Circuit (Vector Bool n) := do
  measureAll (← (Vector.range n).mapM fun _ => qubit)

def rounds (n m : Nat) : Circuit (Vector Bool m) := do
  let q ← qubit
  let mut seen : Array Bool := #[]
  for _ in [:n] do
    gate .x q
    seen := seen.push (← measure q)
    reset q
  return Vector.ofFn fun i => seen.getD i.val false
"""
        ir = l.compile_source(source, "terminal")
        self.assertEqual(ir, l.compile_source(source, "bound"))
        # The value is one, and this readout publishes its complement.
        self.assertEqual(l.run(ir, [.25])["bits"], [False])
        with self.assertRaisesRegex(l.Error, "custom Readout encodes each outcome of 32 measurements"):
            l.compile_source(source, "(wide 32 : Circuit (Vector Bool 32))")
        ir = l.compile_source(source, "(wide 33 : Circuit (Vector Bool 33))")
        self.assertEqual([b["output"] for b in ir["blocks"]], [list(range(33))])
        # A loop can record more results than the vector holds.
        ir = l.compile_source(source, "(rounds 40 1 : Circuit (Vector Bool 1))")
        self.assertEqual([b["output"] for b in ir["blocks"] if b["test"] < 0], [[-1], [-2]])
        self.assertEqual(l.run(ir, [.25]*80)["bits"], [False])
        with self.assertRaisesRegex(l.Error, "custom Readout encodes each outcome of 32 measurements"):
            l.compile_source(source, "(rounds 40 32 : Circuit (Vector Bool 32))")
        ir = l.compile_source(source, "(rounds 40 33 : Circuit (Vector Bool 33))")
        self.assertEqual([b["output"] for b in ir["blocks"]], [list(range(33))])

    def test_measurement_sharing(self):
        source = """llq 1
def pair : Circuit (Bool × Bool) := do
  let a ← qubit
  let b ← qubit
  gate h a
  cx a b
  let x ← measure a
  let y ← measure b
  return (x, y)

def viaAll : Circuit (Bool × Bool) := do
  let a ← qubit
  let b ← qubit
  gate h a
  cx a b
  let bits ← measureAll #v[a,b]
  return (bits[0], bits[1])

def discardFirst : Circuit Bool := do
  let a ← qubit
  let b ← qubit
  gate h a
  cx a b
  let _ ← measure a
  measure b

def inverted : Circuit (Bool × Bool) := do
  let a ← qubit
  let b ← qubit
  gate h a
  gate h b
  let x ← measure a
  let y ← measure b
  return (!x, y)

#run pair"""
        self.assertEqual(l.compile_source(source), self.bell)
        self.assertEqual(l.compile_source(source, "viaAll"), self.bell)
        dropped = l.compile_source(source, "discardFirst")
        self.assertEqual(len(dropped["blocks"]), 1)
        self.assertEqual(dropped["blocks"][0]["output"], [1])
        self.assertEqual(l.run(dropped, [.25,.75])["draws"], 2)
        inverted = l.compile_source(source, "inverted")
        for a in [.25, .75]:
            for b in [.25, .75]:
                self.assertEqual(l.run(inverted, [a,b])["bits"], [a > .5, b < .5])

    def test_dsl_join_and_sites(self):
        sites = {}
        ir = l.load(EX/"feedback.llq", locations=sites)
        self.assertEqual([b["test"] for b in ir["blocks"]], [-1, -2, 0])
        self.assertEqual(ir["blocks"][0]["output"], [0, 1])
        self.assertIn("measure target", sites[0, 0]["text"])
        for a in [.25, .75]:
            self.assertEqual(l.run(ir, [a,.25])["bits"], [a < .5, a < .5])
        with self.assertRaisesRegex(l.Error, "branch expansion limit"):
            l.load(EX/"feedback.llq", "feedback with { maxBranches := 0 }")

    def test_gate_names_and_patterns(self):
        source = """llq 1
def swapPair : Nat × Nat → Nat × Nat := fun (x, y) => (y, x)
def chain (edges : List (Nat × Nat)) : Circuit (Vector Bool 3) := do
  let qs ← (Vector.range 3).mapM fun _ => qubit
  for (s, t) in edges do
    if h : s < 3 then
      gate .h qs[s]
      if ht : t < 3 then cx qs[s] qs[t]
  measureAll qs
#run chain [(0, 1)]"""
        self.assertEqual(word(l.run(l.compile_source(source), [.25, .25, .25])), "110")

    def test_gate_abbreviations_can_be_shadowed(self):
        names = "h x y z s t sx sdg tdg".split()
        helpers = "".join(f"def {g} (q : Qubit) : Circuit Unit := gate .{g} q\n" for g in names)
        calls = "".join(f"  {g} q\n" for g in names)
        ir = l.compile_source("llq 1\n" + helpers + "def c : Circuit Bool := do\n"
                              "  let q ← qubit\n" + calls + "  measure q\n#run c")
        self.assertEqual([g["name"] for g in ir["blocks"][0]["ops"]], names + ["measure"])

    def test_generic_entry(self):
        self.assertEqual(word(l.run(l.load(EX / "dependent.llq"), [.25])), "0")
        self.assertEqual(word(l.run(l.load(EX / "choose.llq", "choose id"), [.25,.75])), "10")
        with self.assertRaises(l.Error):
            l.load(EX / "choose.llq", "choose 3")

    def test_entry_diagnostics(self):
        path = EX / "family.llq"
        with self.assertRaisesRegex(l.Error, r"--entry: error: .*FamilyV1.*measured.*coherent") as caught:
            l.load(path, "loadV1")
        self.assertNotIn("emitEntry", str(caught.exception))
        with self.assertRaisesRegex(l.Error, r"--entry: error: coherent entries have no public bits.*registers"):
            l.load(path, "loadV1.coherent (request 2 #v[true,false]) with outputConfig 2")
        source = "llq 1\ndef plain : Circuit Unit := pure ()\n#circuit plain\n"
        for override in (None, "plain"):
            with self.assertRaisesRegex(l.Error, "plain.llq:3:.*#circuit.*#run.*with") as caught:
                l.compile_source(source, override, filename="plain.llq")
            self.assertNotIn("#llvqm_entry", str(caught.exception))

    def test_family_metadata_follows_the_emitted_entry(self):
        from llvqm.core import invoke, lean_source

        family = "#run LLVQM.PhaseFamily.measured 1 #v[true]\n"
        plain = "#run (pure false : Circuit Bool)\n"
        info = {}
        with self.assertRaisesRegex(l.Error, "multiple entry points"):
            l.compile_source("llq 1\n" + family + plain, family=info)
        self.assertEqual(info, {})

        # Reuse the metadata destination across two successful emissions.
        # The second program must not inherit the first program's reference.
        with tempfile.TemporaryDirectory() as tmp:
            meta = Path(tmp)/"family.json"
            for name, entry in [("family", family), ("plain", plain)]:
                source, env = lean_source("llq 1\n" + entry, "input.llq", ())
                target = Path(tmp)/(name + ".llqir")
                env.update(LLVQM_OUTPUT=str(target), LLVQM_FAMILY_INFO=str(meta))
                invoke(["lean", "--stdin"], source, env)
                self.assertTrue(target.is_file())
                if name == "family":
                    self.assertEqual(json.loads(meta.read_text()),
                                     dict(entry="measured", status="reference-checked"))
            self.assertFalse(meta.exists())

    def test_family_v1(self):
        path = EX / "family.llq"
        source = path.read_bytes()
        self.assertEqual(word(l.run(l.load(path), [.25])), "1")
        for payload in ("", "1001", "01100100"):
            n = len(payload)
            data = ",".join("true" if b == "1" else "false" for b in payload)
            request = f"(request {n} #v[{data}])"
            with self.subTest(payload=payload):
                ir = l.load(path, f"loadV1.measured {request} with outputConfig {n}")
                self.assertEqual(ir["registers"], [dict(name="bits", width=n)])
                self.assertEqual(ir["qubits"], n)
                self.assertEqual(ir["blocks"][0]["output"], list(range(n)))
                concrete = roundtrip(ir, "llqir")
                self.assertEqual(ir, concrete)
                self.assertEqual(word(l.run(l.optimize(concrete), [.25]*n)), payload)
                body = l.load(path, f"loadV1.coherent {request}")
                self.assertEqual(body["blocks"][0]["ops"],
                                 [o for o in ir["blocks"][0]["ops"] if o["name"] != "measure"])
                self.assertEqual(body["blocks"][0]["output"], [])
        self.assertEqual(path.read_bytes(), source)
        for request in ("request 2 #v[false]", "request 1 #v[2]", "request (-1) #v[]"):
            with self.subTest(request=request), self.assertRaises(l.Error):
                l.load(path, f"loadV1.measured ({request})")
        with self.assertRaisesRegex(l.Error, "--entry: error: readout width mismatch"):
            l.load(path, "loadV1.measured (request 1 #v[true]) with outputConfig 2")
        from llvqm.forte import terminal
        from llvqm.profiles import profile
        empty = l.load(path, "loadV1.measured (request 0 #v[])")
        with self.assertRaisesRegex(l.Error, "Forte register width"):
            terminal(dict(flow=empty, angleUnit="radian", revision=profile("forte")["revision"]))

    def test_projective_boundary(self):
        path = EX / "phase-family.llq"
        for n in (1, 4, 8):
            payload = [True] + [False]*(n-1)
            args = ",".join(str(b).lower() for b in payload)
            ir = l.load(path, f"measured {n} #v[{args}] with stage 3 {n}")
            ir["blocks"][0]["output"].reverse()
            preview = l.kernel(ir, "projectivePreview")
            self.assertEqual((preview["mode"], preview["zeta8Exponent"]), ("projective", n))
            reduced = preview["expanded"]
            self.assertEqual([a["name"] for a in reduced["blocks"][0]["ops"]],
                             ["x"] + ["measure"]*n)
            self.assertEqual(reduced["blocks"][0]["output"], list(reversed(range(n))))
            self.assertEqual(l.run(reduced, [.25]*n)["bits"], payload[::-1])
            self.assertEqual(len(l.optimize(ir)["blocks"][0]["ops"]), 1+7*n)
            del ir["blocks"][0]["ops"][1]
            incomplete = l.kernel(ir, "projectivePreview")
            # A damaged first word cannot erase the valid words on other wires.
            self.assertEqual(incomplete["zeta8Exponent"], n-1)
            expected = deepcopy(ir)
            del expected["blocks"][0]["ops"][9:-n]
            self.assertEqual(incomplete["expanded"], l.kernel(expected, "expand"))
        control = l.load(path, "controlled 4")
        observed = l.kernel(control, "projectivePreview")
        self.assertEqual(observed["zeta8Exponent"], 0)
        self.assertEqual(observed["expanded"], l.kernel(control, "expand"))
        self.assertEqual(word(l.run(observed["expanded"], [.75])), "1")
        m = op("measure", 0)
        for ir in (self.ir, l.load(path, "coherent 1"),
                   flow(1, [block([m, op("x", 0)], [0])], 1),
                   flow(1, [block([op("reset", 0), m], [0])], 1),
                   flow(1, [block([m], [-1])], 1)):
            with self.assertRaisesRegex(l.Error, "public terminal measurement"):
                l.kernel(ir, "projectivePreview")

    def test_projective_scalar_subwords(self):
        def preview(ops):
            ir = flow(3, [block(ops + [op("measure", 0)], [0])], 1)
            p = l.kernel(ir, "projectivePreview")
            return p["zeta8Exponent"], p["expanded"]["blocks"][0]["ops"][:-1]

        # Spectator, reversed support, different preparation, and a non-family word.
        sh = [op("s", 2), op("h", 2)]*3
        zx = [op("z", 0), op("x", 0)]*2
        prefix, suffix = [op("h", 1)], [op("h", 0)]
        self.assertEqual(preview(prefix + sh + zx + suffix), (5, prefix+suffix))
        self.assertEqual(preview([op("sdg", 0), op("s", 0)]), (0, []))
        fenced = zx[:2]+[op("barrier", 0)]+zx[2:]
        self.assertEqual(preview(fenced), (0, fenced))
        split = zx[:2]+[op("z", 1), op("x", 1)]
        self.assertEqual(preview(split), (0, split))

    def test_phase_family(self):
        path = EX / "phase-family.llq"
        for n in (0, 1, 4, 8):
            with self.subTest(n=n):
                payload = [i % 3 == 0 for i in range(n)]
                data = ",".join(str(b).lower() for b in payload)
                ir = l.load(path, f"measured {n} #v[{data}] with stage 3 {n}")
                self.assertEqual(ir["coefficients"]["name"], "llvqm.dyadic/3")
                self.assertEqual(ir["blocks"][0]["output"], list(range(n)))
                self.assertEqual(l.run(l.optimize(ir), [.25]*n)["bits"], payload)
                coherent = l.load(path, f"coherent {n}")
                one = lambda q: [op("t", q), op("t", q), op("h", q)] * 3
                expected = [item for q in range(n) for item in one(q)]
                self.assertEqual(coherent["blocks"], [block(expected)])
                self.assertEqual(ir["blocks"][0]["ops"][sum(payload):sum(payload)+9*n], expected)
        ctrl = l.load(path, "controlled 4")
        self.assertEqual(word(l.run(l.optimize(ctrl), [.75])), "1")
        # Replacing the controlled body by I would invert the result.
        ctrl["blocks"][0]["ops"] = [op("h", 0), op("h", 0), op("measure", 0)]
        self.assertEqual(word(l.run(ctrl, [.75])), "0")
        with self.assertRaisesRegex(l.Error, "differs from the declared program"):
            l.load(path, "{ (coherent 1) with reference := some (fun _ => #[{}]) }")

    def test_bad_source(self):
        cases = ("llq 1\nqubit a\nmeasure a", "llq 2\n", "llq 3\n", "llq 1\n#run (pure 5 : Circuit Nat)",
                 "llq 1\n#run", "llq 1\n#run qubit", "llq 1\nimport Mathlib\n#run qubit",
                 "llq 1\n#run (pure true : Circuit Bool)\n#run (pure false : Circuit Bool)")
        for text in cases:
            with self.subTest(text=text), self.assertRaises(l.Error):
                l.compile_source(text)

    def test_import_chain(self):
        with tempfile.TemporaryDirectory() as d:
            env = dict(os.environ, LEAN_PATH=d, ELAN_TOOLCHAIN=(ROOT/"lean-toolchain").read_text().strip())
            for name, source in (("Helpers", "def pick : Bool := true"), ("Mathlib", "def secret := 1"),
                                 ("Via", "import Mathlib\ndef value := secret")):
                Path(d, name+".lean").write_text(source+"\n")
                subprocess.run(["lean", "-o", name+".olean",name+".lean"], cwd=d, env=env, check=True)
            ir = l.compile_source("llq 1\nimport Helpers\n#run (pure pick : Circuit Bool)", paths=[d])
            self.assertEqual(word(l.run(ir)), "1")
            with self.assertRaisesRegex(l.Error, "Via → Mathlib"):
                l.compile_source("llq 1\nimport Via\n#run (pure true : Circuit Bool)", paths=[d])
            # The same Lean module under its object extension must pass the same preflight.
            obj = Path(d, "Via.olean").rename(Path(d, "Via.oq"))
            self.compile_cli(obj, "--entry", "value", error="Via → Mathlib")
            self.compile_cli("-", "-I", d, source="llq 1\nimport Via", error="Via → Mathlib")

    def compile_cli(self, *args, source="", error=None, command="compile", cwd=None):
        result = subprocess.run([ROOT/"bin/llvqm", command, *args], input=source, cwd=cwd,
                                capture_output=True, text=True)
        if error is None:
            self.assertEqual(result.returncode, 0, result.stderr)
        else:
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, "")
            self.assertIn(error, result.stderr)
            self.assertNotIn("PANIC", result.stderr)
            return result.stderr
        return result.stdout

    def test_compile_only(self):
        with tempfile.TemporaryDirectory() as d:
            def compile_only(*args, error=None):
                return self.compile_cli(*args, command="-c", cwd=d, error=error)

            src = Path(d)/"bell.llq"
            src.write_bytes((EX/"bell.llq").read_bytes())
            self.assertEqual(compile_only("bell.llq"), "")
            obj = Path(d)/"bell.oq"
            self.assertTrue(obj.is_file())
            self.assertFalse((Path(d)/"a.out").exists())
            self.assertEqual(json.loads(self.compile_cli(obj, "--entry", "bell")), self.bell)

            # A named output sets the module name and may depend on an earlier object.
            (Path(d)/"main.llq").write_text("llq 1\nimport bell\ndef pair := bell\n")
            self.assertEqual(compile_only("-o", "build/Quantum/Pair.oq", "main.llq",
                                          "--root", "build", "-I", "."), "")
            self.assertFalse((Path(d)/"main.oq").exists())
            self.assertEqual(l.compile_source("llq 1\nimport Quantum.Pair\n#run pair",
                                              paths=[d, Path(d)/"build"]), self.bell)
            compile_only("bell.oq", error="requires .llq")
            compile_only("bell.llq", "-o", "bell.llq", error=".oq")
            compile_only("bell.llq", "--entry", "bell", error="--entry")
            self.assertEqual(src.read_bytes(), (EX/"bell.llq").read_bytes())

    def test_compile_multiple_objects(self):
        with tempfile.TemporaryDirectory() as d:
            def compile_only(*args, error=None):
                return self.compile_cli(*args, command="-c", cwd=d, error=error)

            root = Path(d)
            (root/"A.llq").write_bytes((EX/"bell.llq").read_bytes())
            (root/"B.llq").write_text("llq 1\nimport A\ndef pair := bell\n")
            (root/"other").mkdir()
            (root/"other/A.llq").write_text("llq 1\ndef other := true\n")
            compile_only("A.llq", "-o", "combined.oq", "B.llq", error="-o with multiple inputs")
            compile_only("A.llq", "B.oq", error="requires .llq")
            compile_only("A.llq", "other/A.llq", error="duplicate output A.oq")
            if (root/"a.llq").exists():  # case-insensitive filesystem
                compile_only("A.llq", "other/a.llq", error="duplicate output a.oq")
            self.assertEqual(list(root.glob("*.oq")), [])

            self.assertEqual(compile_only("A.llq", "B.llq"), "")
            self.assertEqual({p.name for p in root.glob("*.oq")}, {"A.oq", "B.oq"})
            self.assertFalse((root/"a.out").exists())
            self.assertEqual(l.compile_source("llq 1\nimport B\n#run pair", paths=[d]), self.bell)

    def test_compile_import_order(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root/"A.llq").write_text("llq 1\nimport B\ndef result := pair\n#run result\n")
            (root/"B.llq").write_text("llq 1\nimport C\ndef pair := bell\n")
            (root/"C.llq").write_bytes((EX/"bell.llq").read_bytes())
            (root/"C.oq").write_bytes(b"stale object")
            args = ("A.llq", "B.llq", "C.llq", "-I", ".")
            self.assertEqual(self.compile_cli(*args, command="-c", cwd=d), "")
            self.assertEqual(l.compile_source("llq 1\nimport A\n#run result", paths=[d]), self.bell)

            # Detect the cycle before writing even the independent module.
            previous = {p: p.read_bytes() for p in root.glob("*.oq")}
            (root/"C.llq").write_text("llq 1\nimport A\n")
            (root/"D.llq").write_text("llq 1\ndef independent := true\n")
            message = self.compile_cli("D.llq", *args, command="-c", cwd=d, error="cyclic import")
            for name in ("A.llq", "B.llq", "C.llq"):
                self.assertIn(name, message)
            self.assertEqual({p: p.read_bytes() for p in root.glob("*.oq")}, previous)

    def test_emit_ir(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            def emit(*args, error=None):
                return self.compile_cli(*args, command="-S", cwd=d, error=error)

            self.assertEqual(emit(EX/"rotations.llq"), "")
            self.assertEqual(l.load(root/"rotations.llqir"), self.rot)
            emit("-O0", EX/"rotations.llq", "-o", "out/rotate.llqir")
            self.assertEqual(l.load(root/"out/rotate.llqir"), self.rot)
            emit(EX/"bell.llq", EX/"feedback.llq", "--entry", "bell")
            self.assertEqual(l.load(root/"a.llqir"), self.bell)
            self.assertFalse((root/"bell.llqir").exists())
            self.assertFalse((root/"feedback.llqir").exists())
            self.assertFalse((root/"a.out").exists())
            for flag in (["-c"], ["--stage", "prep"], ["--check-abi"], ["--max-qubits", "2"]):
                emit(EX/"bell.llq", *flag, error=flag[0])
            (root/"input.llq").write_bytes((EX/"bell.llq").read_bytes())
            emit("input.llq", "-o", "input.llq", error="overwrite")
            emit("a.llqir", error=".llq or .oq")
            emit(EX/"qlink/Prepare.llq", error="--entry")
            (root/"Twice.llq").write_text((EX/"bell.llq").read_text()+"\n#run bell\n")
            self.assertIn("Twice.llq", emit("Twice.llq", error="--entry"))
            self.assertEqual(json.loads(emit("Twice.llq", "--entry", "bell", "-o", "-")), self.bell)

    def test_emit_ir_per_source(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            def emit(*args, error=None):
                return self.compile_cli(*args, command="-S", cwd=d, error=error)

            # A default entry in an imported module must not collide with the
            # importing file's private definition or supply its configuration.
            source = (EX/"rotations.llq").read_text().replace("def interference", "private def interference")
            record = 'run_cmd IO.FS.withFile "order" .append fun h => h.putStr "{}"\n'
            (root/"A.llq").write_text(source + record.format("A"))
            second = source.replace("theta", "phi").replace("optics", "second")
            (root/"B.llq").write_text(second.replace("llq 1", "llq 1\nimport A") + record.format("B"))
            expected = l.compile_source(second)
            for order in (("B.llq", "A.llq"), ("A.llq", "B.llq")):
                (root/"order").write_text("")
                emit(*order)
                self.assertEqual((root/"order").read_text(), "AB")
                self.assertEqual(l.load(root/"A.llqir"), self.rot)
                self.assertEqual(l.load(root/"B.llqir"), expected)
            (root/"A.llqir").write_bytes(b"previous")
            emit("B.llq", "A.llq", "-o", "A.llqir", error="multiple outputs")
            (root/"B.llq").write_text("llq 1\nimport A\n#run missingCircuit\n")
            emit("A.llq", "B.llq", error="missingCircuit")
            self.assertEqual((root/"A.llqir").read_bytes(), b"previous")
            self.assertEqual(l.load(root/"B.llqir"), expected)
            (root/"Other").mkdir()
            (root/"Other/A.llq").write_text(source)
            emit("A.llq", "Other/A.llq", "--root", ".", error="duplicate output A.llqir")
            self.assertEqual((root/"A.llqir").read_bytes(), b"previous")
            self.assertFalse(list(root.rglob("*.oq")))

    def test_emit_ir_objects(self):
        with tempfile.TemporaryDirectory() as d:
            root, src = Path(d), EX/"qlink"
            def emit(*args, error=None):
                return self.compile_cli(*args, command="-S", cwd=d, error=error)

            self.compile_cli(src/"Prepare.llq", src/"Read.llq", command="-c", cwd=d)
            emit("Prepare.oq", "Read.oq", error="requires --entry")
            emit(src/"Prepare.llq", "Prepare.oq", error="duplicate input module")
            emit(src/"Bell.llq", src/"Prepare.llq", "-o", "pair.llqir")
            self.assertFalse((root/"Prepare.llqir").exists())
            emit("Prepare.oq", src/"Bell.llq")
            self.assertEqual(l.load(root/"Bell.llqir"), l.load(root/"pair.llqir"))
            for lib, read, out in ((src/"Prepare.llq", src/"Read.llq", "source.llqir"),
                                   ("Prepare.oq", "Read.oq", "object.llqir"),
                                   ("Prepare.oq", src/"Read.llq", "mixed.llqir")):
                emit(lib, read, "--entry", "readPair prepare", "-o", out)
            ir = l.load(root/"source.llqir")
            self.assertEqual(ir, l.load(root/"object.llqir"))
            self.assertEqual(ir, l.load(root/"mixed.llqir"))
            self.assertEqual(word(l.run(ir, [.25, .75])), "11")

    def test_object_roundtrip(self):
        with tempfile.TemporaryDirectory() as d:
            src, obj = Path(d)/"original.llq", Path(d)/"Quantum/Bell.oq"
            src.write_bytes((EX/"bell.llq").read_bytes())
            self.assertEqual(self.compile_cli(src, "--root", d, "-o", obj), "")
            src.unlink()
            self.assertFalse(obj.with_suffix(".olean").exists())
            consumer = "llq 1\nimport Quantum.Bell\n#run bell"
            self.assertEqual(l.compile_source(consumer, paths=[d, d]), self.bell)
            direct = self.compile_cli(obj, "--root", d, "--entry", "bell")
            self.assertEqual(json.loads(direct), self.bell)
            self.assertEqual(json.loads(self.compile_cli(obj, "--root", d)), self.bell)
            self.compile_cli(obj, "--root", d, "--entry", "noSuchEntry", error="noSuchEntry")
            self.compile_cli(obj, "--root", Path(d)/"other", "--entry", "bell", error="outside --root")
            # An explicit input is bound to that path, even with other files on -I.
            alt = Path(d)/"alt/Quantum/Bell.oq"
            self.compile_cli("-", "-o", alt, "--root", alt.parents[1],
                             source="llq 1\ndef bell : Circuit Bool := pure true")
            self.assertEqual(json.loads(self.compile_cli(obj, "--root", d, "-I", alt.parents[1],
                                                        "--entry", "bell")), self.bell)
            self.compile_cli("-", "-I", d, "-I", alt.parents[1], source=consumer, error="ambiguous module")
            olean = obj.with_suffix(".olean")
            olean.write_bytes(obj.read_bytes())
            message = self.compile_cli("-", "-I", d, source=consumer, error="ambiguous module")
            for candidate in (obj, olean):
                self.assertIn(candidate.name, message)

    def test_object_entries(self):
        with tempfile.TemporaryDirectory() as d:
            obj = Path(d)/"late-test.oq"
            args = ("-", "--to", "oq", "-o", obj)
            source = 'llq 1\ndef late : Circuit Bool := .fail "deferred failure"\n#run late'
            self.compile_cli(*args, source=source)
            original = obj.read_bytes()
            self.compile_cli("--from", "oq", obj, "--entry", "late", error="deferred failure")
            self.compile_cli("-", "-I", d, source="llq 1\nimport «late-test»\n#run late",
                             error="deferred failure")
            cases = [("#run missingEntry", "missingEntry"),
                     ("#run (pure 5 : Circuit Nat)", "SourceEntry"),
                     ("#circuit (pure true : Circuit Bool) with (3 : Nat)", "Config")]
            for command, error in cases:
                with self.subTest(command=command):
                    self.compile_cli(*args, source="llq 1\n" + command, error=error)
                    self.assertEqual(obj.read_bytes(), original)
            self.compile_cli(*args, "--entry", "late", source=source, error="--entry")
            self.compile_cli("-", "--to", "oq", source=source, error="-o FILE.oq")
            self.compile_cli(obj, "-o", obj, error="requires .llq")

    def test_object_family(self):
        with tempfile.TemporaryDirectory() as d:
            obj = Path(d)/"Family.oq"
            self.compile_cli(EX/"family.llq", "-o", obj)
            for payload in ("1001", "01100100"):
                n = len(payload)
                data = ",".join("true" if b == "1" else "false" for b in payload)
                entry = f"loadV1.measured (request {n} #v[{data}]) with outputConfig {n}"
                ir = json.loads(self.compile_cli(obj, "--entry", entry))
                self.assertEqual(ir["registers"], [dict(name="bits", width=n)])
                self.assertEqual(word(l.run(ir, [.25]*n)), payload)

    def test_object_linked_families(self):
        # The typed composition in examples/Linked.lean, split across builds.
        with tempfile.TemporaryDirectory() as d:
            def build(name, imports, body):
                src = "llq 1\n" + "".join(f"import {dep}\n" for dep in imports)
                src += "open LLVQM LLVQM.QJIT\n" + body
                self.compile_cli("-", "-I", d, "-o", Path(d)/(name+".oq"), source=src)

            build("Shared", [], """def signature : Signature.{1,0,0} where
  Args T n := Vector T n × (T → Bool)
  Output _ n _ := Vector Bool n
  width _ n _ := n
  read _ _ _ qs := measureAll qs
  decode _ _ _ v := .ok v""")
            build("Load", ["Shared"], """def loadBits : Family signature where
  body _ n payload qs := do
    for i in [:n] do
      if h : i < n then
        if payload.2 payload.1[i] then gate .x qs[i]""")
            build("Feedback", ["Shared"], """def feedback : Family signature where
  body _ n _ qs := do
    if h : 1 < n then
      if ← measure qs[0] then gate .x qs[1]""")
            build("Joined", ["Load", "Feedback"], """def joined :=
  (loadBits.link feedback).specialize ⟨Nat, 3, (#v[2,1,1], fun k => k % 2 == 0)⟩""")
            cmd = (Path(d)/"Joined.oq", "-I", d, "--entry", "joined")
            self.assertEqual(word(l.run(json.loads(self.compile_cli(*cmd)), [.25,.75,.25,.75])), "110")
            (Path(d)/"Shared.oq").unlink()
            self.compile_cli(*cmd, error="Joined → Load → Shared")
            self.compile_cli("-", "-I", d, "-o", Path(d)/"Shared.oq",
                             source="llq 1\nimport Load", error="cyclic import")

    def test_bad_graph(self):
        bad = [dict(self.ir, format="junk"), dict(self.ir, registers=[]),
               flow(1,[block([op("cx",0,0)])],0), flow(1,[block([op("x",1)])],0),
               flow(1,[block([],[1])],1), flow(1,[block([],test=-2)],0),
               flow(1,[block([op("measure",0),op("measure",0)])],0),
               flow(1,[block([],[1]),block([op("measure",0,slot=1)],test=-2),
                       block([],test=-2),block([op("measure",0)],test=0,one=1,zero=2)],1)]
        for case in bad:
            with self.assertRaises(l.Error):
                l.kernel(case)

    def test_errors_at_operation(self):
        for invalid, message in [(op("cx", 1, 2), "out of range"),
                                 (op("cx", 0, 0), "repeated operand"),
                                 (op("cnot", 0, 1), "unknown gate"),
                                 (dict(op("x", 0), wires=[-1]), "wires"),
                                 (dict(op("x", 0), wires="0"), "wires"),
                                 (dict(name="x", wires=[0], angles=[]), "slot")]:
            case = flow(2, [block([]), block([op("h", 0), invalid], test=-2)], 0)
            with self.subTest(invalid=invalid), self.assertRaisesRegex(
                    l.Error, "^block 1, instruction 1: .*"+message):
                l.kernel(case)
        with self.assertRaisesRegex(l.Error, "need at least 2 draws.*got 1"):
            l.run(self.bell, [.1])
        with self.assertRaisesRegex(l.Error, "--max-qubits 20"):
            l.run(flow(21, [block([])], 0))
        with self.assertRaisesRegex(l.Error, "--max-qubits 25, hard limit 24"):
            l.run(flow(25, [block([])], 0), jit=True, max_qubits=25)

    def test_errors_at_operation_with_a_stage(self):
        source = """llq 1

def c : Circuit Bool := do
  let a ← qubit
  let b ← qubit
  gate .h a
  applyGate .rz [a, b] ["pi/2"]
  measure b

#circuit c with { coefficients := LLVQM.Coefficients.dyadic 3 }
"""
        with self.assertRaisesRegex(l.Error, "^stage.llq:7:3: error: rz requires 1 wires"):
            l.compile_source(source, filename="stage.llq")
        stage = l.compile_source(source.replace("[a, b]", "[a]"))["coefficients"]
        for invalid, message in [(op("rz", 0, 1, angles=["pi/2"]), "rz requires 1 wires"),
                                 (op("foo", 0, angles=["pi/2"]), "unknown gate foo"),
                                 (op("rz", 0, angles=["pi/2 - pi/4"]), "invalid or undeclared angle")]:
            case = flow(2, [block([op("h", 0)]), block([op("x", 0), invalid], test=-2)], 0)
            case["coefficients"] = stage
            with self.subTest(message=message), self.assertRaisesRegex(
                    l.Error, "^block 1, instruction 1: "+message):
                l.kernel(case)
        case = flow(1, [block([op("x", 0), op("rz", 0, angles=["theta"])])], 0, params=["theta"])
        case["coefficients"] = stage
        with self.assertRaisesRegex(l.Error, "^block 0, instruction 1: unbound angle"):
            l.kernel(case, "lower")

    def test_entry_sites_and_parameters(self):
        source = """llq 1
def wrong : Circuit Bool := do
  let a ← qubit
  applyGate .cx [a]
  measure a
#run wrong"""
        for entry in [None, "wrong"]:
            with self.assertRaisesRegex(l.Error, "^wrong.llq:4:3: error: cx requires"):
                l.compile_source(source, entry, filename="wrong.llq")
        with self.assertRaises(l.Error) as exc:
            l.compile_source(source.replace("applyGate", "noGate"))
        self.assertIn("noGate", str(exc.exception))
        self.assertNotIn("#eval!", str(exc.exception))
        other = l.load(EX/"rotations.llq", 'interference with { params := ["theta"] }')
        self.assertEqual(word(l.run(other, [.75], bindings=[["theta", "pi"]])), "1")

    def test_portable_bindings(self):
        for fmt in ("llq", "llqir", "json", "ir", "ll", "qasm", "qpy"):
            with self.subTest(fmt=fmt), self.assertRaisesRegex(l.Error, "unknown parameter 'x'.*theta"):
                l.export(self.rot, fmt, [["x", "pi"]])
        for fmt in ("llq", "llqir"):
            data = l.export(self.rot, fmt, [["theta", "pi"]])
            ir = json.loads(data) if fmt == "llqir" else l.compile_source(data.decode())
            self.assertEqual(ir["params"], [])
            self.assertEqual(ir["blocks"][0]["ops"][1]["angles"], ["pi/2"])
        case = flow(1, [block([op("rz", 0, angles=["a/3+b"])])], 0, params=["a","b"])
        bound = json.loads(l.export(case, "llqir", [["a", "0.5"]]))
        self.assertEqual(bound["params"], ["b"])
        self.assertEqual(bound["blocks"][0]["ops"][0]["angles"], ["1/6+b"])

    def test_cli_usage(self):
        def invoke(*args, data=""):
            return subprocess.run([ROOT/"bin/llvqm", *args], input=data, capture_output=True, text=True)
        for command in ("build", "report", "debug", "reduce", "reproduce", "verify-build"):
            attempt = invoke("--json", command, "-")
            self.assertEqual((attempt.returncode, attempt.stdout), (2, ""))
        for flags in ["run - --samples x", "run - --samples 2,2", "run - --from xyz",
                      "build - --target forte --from xyz", "opt - --passes foo",
                      "export - --to foo", "debug - --samples 1.5", "debug - --bind theta",
                      "reduce - --bind theta --mode passes", "reduce - --passes typo"]:
            attempt = invoke(*flags.split())
            self.assertEqual(attempt.returncode, 2, (flags, attempt.stderr))
            self.assertIn("usage:", attempt.stderr)
        for cmd in ("compile", "opt", "inspect", "export"):
            self.assertNotIn("--shots", invoke(cmd, "--help").stdout)
        self.assertNotIn("--passes", invoke("run", "--help").stdout)
        data = json.dumps(self.bell)
        self.assertIn("--from llqir", invoke("run", "-", data=data).stderr)
        attempt = invoke("export", "-", "--from", "llqir", "--target", "ibm-kingston-composer-v1", data=data)
        self.assertIn("--to qasm", attempt.stderr)
        info = json.loads(invoke("inspect", "-", "--from", "llqir", data=data).stdout)
        self.assertEqual(info["result_slots"], 2)
        for command in ("compile", "opt", "export", "replay --trace missing.json"):
            attempt = invoke(*command.split(), "missing.llq", "-o", "x.out")
            self.assertEqual(attempt.returncode, 2, command)
            self.assertRegex(attempt.stderr, r"unknown output format 'out' \(from x.out\).*--to.*\.llqir.*\.qasm")
        with tempfile.TemporaryDirectory() as folder:
            target = Path(folder)/"BELL.JSON"
            self.assertEqual(invoke("export", "-", "--from", "llqir", "-o", target, data=data).returncode, 0)
            self.assertEqual(json.loads(target.read_text()), self.bell)
        with tempfile.TemporaryDirectory() as folder:
            file = Path(folder)/"draws"
            file.write_text("2 1 1\n2 .5 .5\n")
            attempt = invoke("run", "-", "--from", "llqir", "--samples-file", file, data=data)
            self.assertIn("expected 2 2 SHOTS", attempt.stderr)

    def test_counts_and_seeds(self):
        from llvqm.core import run_shots
        args = [ROOT/"bin/llvqm", "run", "-", "--from", "llqir", "--shots", "20", "--counts", "--seed", "1"]
        results = list(run_shots(self.bell, 20, seed=1))
        self.assertEqual(results[0], l.run(self.bell, seed=1))
        self.assertNotEqual(results[1:], list(run_shots(self.bell, 19, seed=2)))
        expected = []
        for key in ("00", "11"):
            count = sum(word(r) == key for r in results)
            expected.append(dict(bits=key, count=count, fraction=count/20))
        p = subprocess.run([*args, "--json"], input=json.dumps(self.bell), capture_output=True,
                           text=True, check=True)
        self.assertEqual(json.loads(p.stdout), expected)

    def test_exact(self):
        with self.assertRaisesRegex(l.Error, "unbound angle"):
            l.run(self.rot, [.4])
        merged = l.optimize(self.rot)
        self.assertEqual(merged["blocks"][0]["ops"][1]["angles"], ["theta"])
        self.assertEqual(word(l.run(merged, [.7],bindings=[["theta","pi"]])), "1")
        bad = deepcopy(self.rot)
        bad["coefficients"]["features"] = ["hadamard"]
        with self.assertRaises(l.Error):
            l.kernel(bad)
        with self.assertRaises(l.Error):
            l.run(self.rot, [.2],bindings=[["theta","1/0"]])

    def test_decimal_terms_and_bindings(self):
        def lower(angle, **bindings):
            ir = flow(1, [block([op("rz", 0, angles=[angle])])], 0, params=bindings)
            return l.kernel(ir, "lower", bindings=list(bindings.items()))["blocks"]
        self.assertEqual(lower("0.4670+pi/2"), lower("pi/2+467/1000"))
        self.assertEqual(lower("-0.4670+pi/2"), lower("pi/2+-467/1000"))
        self.assertEqual(lower("theta", theta="0.5"), lower("1/2"))
        self.assertEqual(lower("theta", theta="-0.125+pi/4"), lower("pi/4+-1/8"))
        self.assertEqual(lower("1e+2"), lower("100"))
        for expr, canonical in [("1e+3+pi", "1000+pi"), ("pi+2.5E+0", "pi+5/2"),
                                ("2.5e+0+pi/2", "5/2+pi/2"), ("1e+2*pi", "100*pi"),
                                ("(1/3)*pi", "pi/3"), ("2/3*pi", "2*pi/3"),
                                ("pi*2/3", "2*pi/3"), ("π*0.5", "pi/2"),
                                ("-0.5*pi", "-pi/2"),
                                ("(1e+0/2)*pi", "pi/2"), ("pi*(1e+0/2)", "pi/2"),
                                ("(1e+0)*pi", "pi"), ("(-1E+1/3)*π+1e+1", "-10*pi/3+10"),
                                ("1.5/3", "1/2"), ("(1/3)", "1/3"), ("-(1/3)*pi", "-pi/3"),
                                ("pi*-(1e+0/3)", "-pi/3"), ("-(-1/3)*pi", "pi/3")]:
            with self.subTest(expr=expr):
                self.assertEqual(lower(expr), lower(canonical))
                self.assertEqual(lower("theta", theta=expr), lower(canonical))
        self.assertEqual(lower("e+3+rate", e="1", rate="2"), lower("6"))
        self.assertEqual(lower("(1e+1)*e+3+rate*(1e+1/4)", e="1", rate="2"), lower("18"))
        self.assertEqual(lower("0.5*t+t*1/2", t="pi"), lower("pi"))
        for expr in ("pi*theta", "1/0*pi", "1e++3", "1e+2e+3", "pi*", "(1e+2*pi", "(e+3)*pi", "1/2.5"):
            with self.subTest(expr=expr), self.assertRaisesRegex(l.Error, r"write each term as in .*\(1/3\)\*pi"):
                lower(expr, theta="pi", e="1")
        for expr in ("theta", "(-1/3)*theta"):
            with self.assertRaisesRegex(l.Error, "declared parameters: phi"):
                lower(expr, phi="1")
        with self.assertRaisesRegex(l.Error, r"pi/2\+-pi/4"):
            lower("pi/2 - pi/4")

    def test_ir_width_and_qasm_literal_limits(self):
        with self.assertRaisesRegex(l.Error, "width"):
            l.kernel(flow(100001, [block([])], 0))
        with self.assertRaisesRegex(l.Error, "measurement ID"):
            l.kernel(flow(1, [block([op("measure", 0, slot=2**62)])], 0))
        l.kernel(flow(100000, [block([op("measure", 99999, slot=99999)])], 0))
        def export(angle):
            return l.export(flow(1, [block([op("rx", 0, angles=[angle])])], 0, params=["theta"]), "qasm").decode()
        for angle in ("1e400", "1e4096", "1e308*pi", "-1e308*pi", "1e308+1e308*theta+1e308", "1e400*theta"):
            with self.subTest(angle=angle), self.assertRaisesRegex(l.Error, "finite binary64 range"):
                export(angle)
        for angle, text in [("1e-309", "1e-309"), ("1e-320*pi+-theta/2", "1e-320*pi-theta/2"),
                            ("5e307*pi", "5"+"0"*307+"*pi"), ("1/3+pi/4", "1.0/3+pi/4")]:
            self.assertIn(f"rx({text}) ", export(angle))
        with self.assertRaisesRegex(l.Error, "more than 2048 decimal digits"):
            export("1e-4096")

    def test_bad_import_has_no_panic(self):
        with self.assertRaisesRegex(l.Error, "invalid import header") as ctx:
            l.compile_source("llq 1\nimport\n")
        self.assertNotIn("PANIC", str(ctx.exception))

    def test_numeric_lowering_is_idempotent(self):
        from fractions import Fraction
        import sys

        angles = [str(2**80), str(-2**80), "1/10", "-1/3", "pi/4", "0",
                  "1/" + str(2**1074), str(int(sys.float_info.max))]
        ops = [op("rx", 0, angles=[angle]) for angle in angles]
        lowered = l.kernel(flow(1, [block(ops)], 0), "lower")
        for gate in lowered["blocks"][0]["ops"]:
            angle, = gate["angles"]
            self.assertEqual(Fraction(angle), Fraction.from_float(float(angle)))
        self.assertEqual(l.kernel(lowered, "lower"), lowered)

    def test_nested_cancellation(self):
        x, cx, ccx = op("x", 0), op("cx", 0, 1), op("ccx", 0, 1, 2)
        layer = [x, cx, ccx] * 5
        ir = flow(3, [block(layer + layer[::-1])], 0)
        self.assertEqual(l.optimize(ir), flow(3, [block([])], 0))
        self.assertEqual(l.optimize(ir, ["x", "cx"]), ir)
        for pipeline in [["ccx", "cx", "x"], ["x", "cx", "ccx", "merge-rz"]]:
            result, rows = l.trace(ir, pipeline)
            self.assertEqual(result, l.optimize(ir))
            self.assertEqual(l.replay(ir, rows), result)
            self.assertEqual(replay_all([ir], rewrite([ir], pipeline)), [result])
        rz = op("rz", 0, angles=["pi/4"])
        ir = flow(2, [block([rz, x, cx, cx, x, rz])], 0)
        for pipeline, size in [(["merge-rz", "x", "cx"], 2), (["x", "cx", "merge-rz"], 1)]:
            result, rows = l.trace(ir, pipeline)
            self.assertEqual(len(result["blocks"][0]["ops"]), size)
            self.assertEqual(result, l.optimize(ir, pipeline))
            self.assertEqual(l.replay(ir, rows), result)

    def test_nested_inverses_fold_in_one_run(self):
        def run(n, ops, passes=None):
            ir = l.kernel(flow(n, [block(ops)], 0, params=["a"]))
            result, records = l.trace(ir, passes)
            self.assertEqual(l.replay(ir, records), result)
            self.assertEqual(result, l.optimize(ir, passes))
            return result["blocks"][0]["ops"]

        cp = lambda angle, a=0, b=1: op("cp", a, b, angles=[angle])
        x, t, h = op("x", 0), op("t", 0), op("h", 1)
        self.assertEqual(run(1, [t, x, x, t]), [op("s", 0)])
        self.assertEqual(run(2, [cp("pi/4"), h, h, cp("-pi/4")]), [])
        self.assertEqual(run(2, [cp("a"), h, op("rz", 1, angles=["a"]), op("rz", 1, angles=["-a"]), h, cp("-a")]), [])
        for n in (3, 6):
            qft = []
            for i in range(n):
                qft.append(op("h", i))
                qft += [cp(f"pi/{2**(j-i)}", j, i) for j in range(i+1, n)]
            inverse = [dict(u, angles=["-"+a for a in u["angles"]]) for u in reversed(qft)]
            self.assertEqual(run(n, qft+inverse), [])
        # The separate passes keep their meaning for older traces, and a
        # barrier, another wire or a full turn of a rotation still counts.
        old = [name for name in l.kernel(flow(1, [block([])], 0), "passes") if name != "fold-nested"]
        self.assertEqual(run(1, [t, x, x, t], old), [t, t])
        for ops in ([t, x, op("barrier", 0), x, op("tdg", 0)], [cp("pi/4"), cp("-pi/4", 1, 0)],
                    [op("rx", 0, angles=["pi"]), op("rx", 0, angles=["pi"])]):
            self.assertNotEqual(run(2, ops), [])

    def test_exact_phase_folding(self):
        source = """llq 1
def merges : Circuit Bool := do
  let q ← qubit
  gate .h q
  applyGate .rz [q] ["pi/4"]
  applyGate .rz [q] ["pi/4"]
  gate .t q
  gate .t q
  gate .sdg q
  gate .h q
  measure q
#circuit merges with {coefficients := .dyadic 4}"""
        ir = l.compile_source(source)
        result, records = l.trace(ir)
        self.assertEqual(result["coefficients"], ir["coefficients"])
        self.assertEqual(result["blocks"][0]["ops"], [op("h", 0), op("rz", 0, angles=["pi/2"]),
                                                       op("h", 0), op("measure", 0)])
        self.assertEqual(result, l.optimize(ir))
        self.assertEqual(l.replay(ir, records), result)
        self.assertEqual([r["pass"] for r in records if r["changes"]], ["fold-phase", "fold-rotations"])
        damaged = deepcopy(records)
        damaged[0]["after"] = "0"*64
        with self.assertRaises(l.Error):
            l.replay(ir, damaged)
        p = lambda angle: op("p", 0, angles=[angle])
        for left, right, output in [
                ("t", "t", "s"), ("tdg", "tdg", "sdg"), ("s", "s", "z"),
                ("s", "tdg", "t"), ("sdg", "t", "tdg"), ("z", "s", "sdg")]:
            data = flow(1, [block([op(left, 0), op(right, 0)])], 0)
            self.assertEqual(l.optimize(data, ["fold-phase"])["blocks"][0]["ops"], [op(output, 0)])
        ops = [p("theta+pi/8"), p("-theta+pi/8"), op("s", 0), op("h", 0),
               p("pi/8"), p("pi/8+2*pi"), op("rz", 0, angles=["pi/2"])]
        measure = op("measure", 0)
        ir = flow(1, [block([op("h", 0)]+ops+[measure], [0])], 1, params=["theta"])
        expected = [op("h", 0), p("3*pi/4"), ops[3], op("t", 0), ops[6], measure]
        self.assertEqual(l.optimize(ir)["blocks"][0]["ops"], expected)
        for sample in (.25, .75):
            self.assertEqual(l.run(l.optimize(ir), [sample], bindings=[["theta", "pi/2"]])["bits"],
                             l.run(ir, [sample], bindings=[["theta", "pi/2"]])["bits"])

    def test_exact_rotation_periods_and_fences(self):
        ops, kept = [op("id", 0)], []
        for gate in ("p", "rx", "ry", "rz", "cp", "crx", "cry", "crz", "gphase"):
            wires = [] if gate == "gphase" else [1, 0] if gate.startswith("c") else [0]
            rotation = lambda a: op(gate, *wires, angles=[a])
            period = 2 if gate in ("p", "cp", "gphase") else 4
            ops.extend(map(rotation, ("0", f"{period}*pi", f"-{period*11}*pi",
                                      "pi/4", "-pi/4", "theta+1/3", "-theta+-1/3")))
            if period == 4:
                kept.append(rotation("2*pi"))
                ops.append(kept[-1])
        test = flow(2, [block(ops)], 0, params=["theta"])
        self.assertEqual(l.optimize(test)["blocks"][0]["ops"], kept)
        a, b = op("cp", 0, 1, angles=["pi/4"]), op("cp", 1, 0, angles=["-pi/4"])
        fence = [a, b, op("t", 1), op("barrier", 1), op("t", 1), op("reset", 1),
                 op("tdg", 1), op("measure", 1), op("tdg", 1), op("s", 0)]
        ir = flow(2, [block(fence, [0])], 1)
        self.assertEqual(l.optimize(ir), ir)
        self.assertEqual(l.optimize(test, []), test)

    def test_inverse_pairs(self):
        from llvqm.core import CANCELLATIONS, PASSES
        left = [op(g, 0) for g in ("h", "y", "z", "s", "t", "sdg", "tdg")]
        right = [op(g, 0) for g in ("h", "y", "z", "sdg", "tdg", "s", "t")]
        for g in ("cy", "cz", "ch", "swap", "cswap"):
            gate = op(g, 0, 1, 2) if g == "cswap" else op(g, 0, 1)
            left.append(gate)
            right.append(gate)
        left.append(op("swap", 1, 0))
        right.append(op("swap", 0, 1))
        cases = [flow(3, [block([a,b])], 0) for a, b in zip(left, right)]
        self.assertEqual({row["registered"] for row in mine(cases)}, set(CANCELLATIONS[3:]))
        ir = flow(3, [block(left + right[::-1])], 0)
        result, records = l.trace(ir, PASSES)
        self.assertEqual(l.optimize(ir), flow(3, [block([])], 0))
        self.assertEqual(result, l.optimize(ir))
        self.assertEqual(l.replay(ir, records), result)
        self.assertEqual(l.optimize(ir, ["h"]), ir)
        # No commuting through disjoint wires, reordering controls or ignoring fences.
        keep = [op("h", 0), op("x", 1), op("h", 0), op("x", 1),
                op("cy", 0, 1), op("cy", 1, 0), op("cswap", 1, 0, 2), op("cswap", 0, 1, 2),
                op("s", 0), op("s", 0), op("t", 1), op("barrier", 1), op("tdg", 1)]
        ir = flow(3, [block(keep)], 0)
        self.assertEqual(l.optimize(ir, CANCELLATIONS), ir)
        self.assertEqual(l.optimize(ir)["blocks"][0]["ops"], keep[:8]+[op("z", 0)]+keep[10:])

    def test_zero_and_exposed_pairs(self):
        from llvqm.core import CANCELLATIONS, PASSES
        def rz(a, wire=0):
            return op("rz", wire, angles=[a])
        x = op("x", 2)
        ops = [op("s", 0), rz("theta"), x, rz("pi/3", 2), rz("-pi/3", 2), x,
               rz("-theta"), op("sdg", 0), rz("theta+-theta"), rz("0", 1), rz("2*pi", 2)]
        ir = flow(3, [block(ops)], 0, params=["theta"])
        timings = []
        # Exercise the original cancellation/rotation fixpoint independently.
        old = [*CANCELLATIONS, "merge-rz"]
        result, records = l.trace(ir, old, timings=timings)
        self.assertEqual(result, l.trace(ir, PASSES)[0])
        self.assertEqual(result["blocks"][0]["ops"], [ops[-1]])
        self.assertEqual(result, l.optimize(ir))
        self.assertEqual(l.replay(ir, records), result)
        self.assertEqual([t["passes"] for t in timings], [list(CANCELLATIONS), ["merge-rz"]]*3)
        self.assertEqual(l.optimize(ir, ["merge-rz"])["blocks"][0]["ops"],
                         [ops[i] for i in [0, 1, 2, 5, 6, 7, 10]])

    def test_mixed_passes_on_feedback(self):
        rot, history = l.trace(self.rot, ["x", "cx", "ccx", "merge-rz"])
        self.assertEqual([metrics(ir)["gates"] for ir in (self.rot, rot)], [4, 3])
        self.assertEqual(l.replay(self.rot, history), rot)
        with self.assertRaisesRegex(l.Error, "unknown pass"):
            l.optimize(rot, ["unregistered"])
        rz = op("rz", 0, angles=["pi/3"])
        fences = [op("barrier", 0), op("measure", 0), op("reset", 0)]
        ir = flow(2, [block([rz, rz], [0]), block([rz], [0]),
                      block([op("h", 0), rz, op("cx", 0, 1), op("cx", 0, 1), rz,
                             fences[0], rz, fences[1], rz, fences[2], rz], test=0, one=1)], 1)
        optimized = l.optimize(ir, ["merge-rz", "cx", "merge-rz"])
        self.assertEqual(optimized["blocks"][-1]["ops"][2:], [fences[0], rz, fences[1], rz, fences[2], rz])
        for draws in ([.25, .75], [.75, .25]):
            self.assertEqual(l.run(ir, draws), l.run(optimized, draws))

    def test_multi_qubit_cost(self):
        ops = [op("x", 0), op("cx", 0, 1), op("ccx", 0, 1, 2), op("cswap", 0, 1, 2),
               op("barrier", 0, 1, 2), op("reset", 0), op("measure", 0)]
        m = metrics(flow(3, [block(ops, [0])], 1))
        self.assertEqual((m["two_qubit"], m["multi_qubit"], m["gates"]), (1, 3, 4))
        self.assertEqual(m["cost"], 4 + 2*3 + 6)

    def test_fences(self):
        x = op("x",0)
        ops = [x, x, x, op("measure",0), x, op("barrier",0), x, op("reset",0), x]
        ir = flow(1,[block([x,x],[0]), block([x],[0]),block(ops,test=0,one=1)],1)
        b = l.optimize(ir)["blocks"]
        self.assertEqual([a["ops"] for a in b], [[],[x],ops[2:]])

    def test_replay(self):
        circuits = [self.ir, self.rot]
        record = rewrite(circuits)
        self.assertEqual(replay_all(circuits, record), list(map(l.optimize, circuits)))
        self.assertTrue(any(x["registered"]=="merge-rz" for x in mine(circuits)))
        record["items"][1]["trace"][-1]["changes"][0]["start"] += 1
        with self.assertRaises(l.Error):
            replay_all(circuits, record)

    def test_rule_schema(self):
        rule = dict(name="xx",schema_version=1,angles=[],wires=["q"],requires=[],
                    angle_equalities=[],lhs=[dict(gate="x",wires=["q"],angles=[])]*2,rhs=[])
        self.assertEqual(validate_rule(rule),rule)
        with self.assertRaises(l.Error):
            validate_rule(dict(rule, certified=True))

    def test_isa(self):
        target = {"qubits":2,"gates":{"h":"*","measure":"*","cx":[[0,1]]}}
        self.assertEqual(check_isa(self.bell,target)["status"],0)
        target["gates"]["cx"] = None
        self.assertEqual(check_isa(self.bell,target)["status"],3)
        target["gates"]["cx"] = [[1,0]]
        self.assertEqual(check_isa(self.bell,target)["status"],1)
        self.assertEqual(check_isa(self.ir,target)["status"],1)

    def test_target_identity(self):
        from llvqm.result import read_identity, target_ir
        for ir in (self.bell, self.ir, self.rot):
            doc = json.loads(json.dumps(target_ir(ir, "device", "v1")))
            self.assertEqual(doc["schema"], "llvqm.target/1")
            self.assertEqual(doc["flow"]["format"], "llvqm.ir/1")
            self.assertEqual(doc["placement"], list(range(ir["qubits"])))
            self.assertIsNone(doc["ancilla"])
            self.assertEqual(read_identity(ir, doc, "device", "v1"), ir)
            for i, b in enumerate(ir["blocks"]):
                self.assertEqual(doc["origins"][i],
                                 [dict(block=i, instruction=j) for j in range(len(b["ops"]))])
        doc = target_ir(self.bell, "device", "v1")
        for field, value in [("revision", "v2"), ("device", "other"), ("origins", []),
                             ("placement", [0,0]), ("angleUnit", "turn"), ("ancilla", 2)]:
            with self.assertRaisesRegex(l.Error, field):
                read_identity(self.bell, {**doc, field:value}, "device", "v1")
        for changed, message in [([1,0], "output order"), ([0,42], "undefined result")]:
            bad = deepcopy(doc)
            bad["flow"]["blocks"][0]["output"] = changed
            with self.assertRaisesRegex(l.Error, message):
                read_identity(self.bell, bad, "device", "v1")
        doc["flow"]["blocks"][0]["ops"][0]["wires"] = [2]
        with self.assertRaisesRegex(l.Error, "operand"):
            read_identity(self.bell, doc, "device", "v1")
        with self.assertRaisesRegex(l.Error, "revision"):
            target_ir(self.ir, "test", "")

    def test_verify_target(self):
        args = [ROOT/"bin/llvqm", "verify", "-", "--from", "llqir"]
        def verify(*flags, source=self.bell):
            return subprocess.run([*args, *flags], input=json.dumps(source),
                                  text=True, capture_output=True)
        plain = verify()
        self.assertEqual((plain.returncode, plain.stdout), (0, "valid: 2 qubits, 1 block\n"))
        target = ["--target", "ibm-kingston-composer-v1"]
        result = verify(*target)
        self.assertEqual(result.returncode, 3, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["verdict"], "unverified")
        self.assertIn("placement", report["findings"][0]["message"])
        self.assertEqual(verify(*target, source={}).returncode, 1)
        self.assertEqual(verify(*target, "--isa", "ignored.json").returncode, 2)
        self.assertEqual(verify("--target", "missing").returncode, 2)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/"isa.json"
            path.write_text(json.dumps({"qubits": 1, "gates": {}}))
            self.assertEqual(verify("--isa", path).returncode, 1)

    def test_cli(self):
        p = subprocess.run([ROOT/"bin/llvqm","run","-","--samples",".25,.75","--json"],
                           input=(EX/"bell.llq").read_bytes(),capture_output=True,check=True)
        self.assertEqual(word(json.loads(p.stdout)), "11")

    def test_cli_shots(self):
        args = [ROOT/"bin/llvqm", "run", "-", "--from", "llqir", "--json", "--shots", "6"]
        source = json.dumps(self.ir)
        p = subprocess.run([*args, "--seed", "50"], input=source, text=True,
                           capture_output=True, check=True)
        rng = random.Random(50)
        n = sum(op["name"] in ("measure", "reset") for b in self.ir["blocks"] for op in b["ops"])
        expected = [l.run(self.ir, [rng.random() for _ in range(n)]) for i in range(6)]
        self.assertEqual(list(map(json.loads, p.stdout.splitlines())), expected)
        for flags in ([], ["--jit"]):
            p = subprocess.run([*args, *flags, "--samples", "0.25,0.75"], input=source,
                               text=True, capture_output=True)
            self.assertEqual(p.returncode, 2)
            self.assertIn("--samples requires a single shot", p.stderr)
            self.assertFalse(p.stdout)

    def test_batch_preserves_scalar_draws_and_order(self):
        import math
        observations = [op("measure", i, slot=10+j) for j, i in enumerate([2, 0, 2, 1])]
        prefix = [op("h", 0), op("cx", 0, 2), op("ry", 1, angles=["pi/7"])]
        for extra in ([], [op("barrier", 2, 1)], [op("reset", 1), op("x", 2)]):
            ops = prefix + observations[:1] + extra + observations[1:]
            circuit = flow(3, [block(ops, [13, 11, 10, -1, 13, -2, 12])], 7)
            draws = [0., 1e-30, math.nextafter(.5, 0.), .5, math.nextafter(.5, 1.),
                     math.nextafter(1., 0.)]
            rows = [(draws[i:] + draws[:i])[:5] for i in range(len(draws))]
            self.assertEqual(list(l.run_samples(circuit, rows)), [l.run(circuit, row) for row in rows])
            with self.assertRaisesRegex(l.Error, "invalid draw"):
                list(l.run_samples(circuit, [rows[0], [.1]]))
        rows = [draws for draws, _ in CASES]
        self.assertEqual(list(l.run_samples(self.ir, rows)), [l.run(self.ir, row) for row in rows])
        no_draws = flow(1, [block([op("h", 0)], [-2])], 1)
        self.assertEqual(list(l.run_samples(no_draws, [[], []])), [l.run(no_draws)] * 2)

    def test_batched_kernel(self):
        from unittest.mock import patch
        from llvqm.core import run_shots

        with patch("llvqm.core.kernel", wraps=l.kernel) as kernel:
            shots = list(run_shots(self.rot, 1000, bindings=[["theta", "pi"]], seed=7))
            self.assertEqual(kernel.call_count, 1)
        self.assertEqual(len(shots), 1000)
        self.assertEqual({word(s) for s in shots}, {"1"})


class Interop(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ir = l.load(EX/"adaptive.llq")
        cls.bell = l.load(EX/"bell.llq")

    def test_all_formats(self):
        for fmt in ("ll","qasm","qpy"):
            for ir, cases in ((self.ir, CASES),(self.bell,[([.25,.75],"11"),([.75,.25],"00")])):
                with self.subTest(fmt=fmt,width=ir["qubits"]):
                    restored = roundtrip(ir,fmt)
                    for samples, expected in cases:
                        shot = l.run(restored,samples)
                        self.assertEqual(word(shot),expected)
                        self.assertEqual([v for _,v in shot["measurements"]],
                                         [v for _,v in l.run(ir,samples)["measurements"]])

    def test_qiskit(self):
        from qiskit import qpy
        from qiskit_aer import AerSimulator
        qc, = qpy.load(io.BytesIO(l.export(self.ir,"qpy")))
        counts = AerSimulator().run(qc,shots=120,seed_simulator=330).result().get_counts()
        self.assertEqual({x.split()[0][::-1] for x in counts}, {"000","100","111"})

    def test_ccx_reward(self):
        from llvqm.env import PassOrderEnv
        ir = flow(3, [block([op("ccx", 0, 1, 2)] * 2)], 0)
        env = PassOrderEnv([ir])
        env.reset()
        _, reward, _, _, _ = env.step(env.actions.index("ccx"))
        self.assertEqual(reward, 8)

    def test_model_dependent_actions(self):
        from llvqm.env import PassOrderEnv
        ir = flow(1, [block([op("x", 0)] * 2)], 0)
        ir["coefficients"]["name"] = "bare"
        env = PassOrderEnv([ir, self.bell], budget=2)
        h, x = (env.actions.index(p) for p in ("h", "x"))
        _, info = env.reset(options={"index": 0})
        self.assertEqual(info["action_mask"][h], 0)
        self.assertEqual(info["action_mask"][x], 1)
        self.assertEqual(info["action_mask"][-1], 1)
        _, reward, stop, done, info = env.step(h)
        self.assertEqual((reward, stop, done, info["unavailable"]), (0, False, False, "h"))
        self.assertEqual(info["trace"], [])
        self.assertEqual(env.ir, ir)
        _, reward, _, done, info = env.step(x)
        self.assertGreater(reward, 0)
        self.assertTrue(done)
        self.assertEqual(l.replay(ir, info["trace"]), env.ir)
        _, info = env.reset(options={"index": 1})
        self.assertEqual(info["action_mask"][h], 1)
        self.assertNotIn("unavailable", env.step(h)[-1])

    def test_seeded_env(self):
        from llvqm.env import PassOrderEnv
        env = PassOrderEnv([self.ir, self.bell])
        def trial():
            obs, info = env.reset(seed=38)
            self.assertTrue(env.observation_space.contains(obs))
            while True:
                obs, reward, stop, done, info = env.step(env.action_space.sample())
                if stop or done:
                    return info
        self.assertEqual(trial(),trial())


class Native(unittest.TestCase):
    def cli(self, cwd, *args, env=None, error=None):
        result = subprocess.run(args, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                                capture_output=True, text=True)
        if error is None:
            self.assertEqual(result.returncode, 0, result.stderr)
        else:
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(error, result.stderr)
            self.assertFalse(result.stdout)
        return result.stdout

    def test_qlink_standalone(self):
        with tempfile.TemporaryDirectory() as d:
            src = Path(d)/"bell.llq"
            src.write_bytes((EX/"bell.llq").read_bytes())
            self.assertEqual(self.cli(d, ROOT/"bin/llvqm", "bell.llq"), "")
            app = Path(d)/"a.out"
            self.assertTrue(os.access(app, os.X_OK))
            first = app.read_bytes()
            self.cli(d, ROOT/"bin/llvqm", src, env=dict(os.environ, LLVM_BIN=d),
                     error="LLVM tool clang not found")
            self.assertEqual(app.read_bytes(), first)
            src.unlink()
            bare = Path(d)/"bare"
            bare.mkdir()
            app = app.rename(bare/"bell")

            def run(*args, **kw):
                return self.cli(bare, app, *args, env={"PATH": str(bare)}, **kw)

            self.assertIn(run(), ("00\n", "11\n"))
            self.assertEqual(run("--samples", ".25,.25"), "11\n")
            self.assertEqual(json.loads(run("--samples", ".75,.75", "--json")),
                             dict(bits=[False, False], draws=2, measurements=[[0, False], [1, False]]))
            draws = run("--shots", "20", "--seed", "42")
            self.assertEqual(draws, run("--shots", "20", "--seed", "42"))
            self.assertEqual(len(draws.splitlines()), 20)
            self.assertEqual(set(draws.splitlines()), {"00", "11"})
            self.assertEqual({run("--seed", str(i)) for i in range(1, 17)}, {"00\n", "11\n"})
            self.assertNotEqual(run("--seed", "0", "--shots", "20"),
                                run("--seed", "1", "--shots", "20"))
            with open(os.devnull, "rb") as readonly:
                failed = subprocess.run([app, "--shots", "2"], stdout=readonly, stderr=subprocess.PIPE)
            self.assertEqual(failed.returncode, 1)
            self.assertIn(b"standard output", failed.stderr)
            run("--shots", "0", error="positive")
            run("--samples", ".25", error="not enough samples")
            run("--samples", "nan,.25", error="[0,1)")
            run("--samples", ".25,.25", "--seed", "42", error="no --seed")

    def test_saved_ir_standalone(self):
        with tempfile.TemporaryDirectory() as d:
            root, cli = Path(d), ROOT/"bin/llvqm"
            src = EX/"qlink"
            self.cli(d, cli, src/"Prepare.llq", src/"Bell.llq", "-o", "direct")
            self.cli(d, cli, "-S", src/"Bell.llq", src/"Prepare.llq", env=dict(os.environ, LLVM_BIN=d))
            isolated = root/"isolated"
            isolated.mkdir()
            ir = (root/"Bell.llqir").rename(isolated/"Bell.llqir")
            # An external Lean process must never be needed for checked IR.
            fake = isolated/"lean"
            fake.write_text("#!/bin/sh\nexit 1\n")
            fake.chmod(0o755)
            env = dict(os.environ, PATH=str(isolated)+os.pathsep+os.environ["PATH"])
            self.cli(isolated, cli, "Bell.llqir", env=env)
            self.cli(isolated, ROOT/"bin/qlink", "Bell.llqir", "-o", "app", env=env)
            for draws, expected in ((".25,.75", "11\n"), (".75,.25", "00\n")):
                self.assertEqual(self.cli(d, "./direct", "--samples", draws), expected)
                for exe in ("./a.out", "./app"):
                    self.assertEqual(self.cli(isolated, exe, "--samples", draws, env={"PATH": d}), expected)
            first = (isolated/"app").read_bytes()
            for args, message in [
                (["--entry", "bell"], "--entry"), (["--stage", "prep"], "--stage"),
                ([ir], "only input"), ([src/"Bell.llq"], "only input"),
                (["--max-qubits", "1"], "capacity exceeded"), (["--bind", "bad=1"], "unknown parameter")
            ]:
                self.cli(isolated, cli, ir, *args, "-o", "app", error=message)
            self.cli(isolated, cli, ir, "-o", ir, error="overwrite")
            self.cli(isolated, cli, ir, "-o", "app", env=dict(env, LLVM_BIN=d), error="clang not found")
            ir.write_text('{"format": "llvqm.ir/1"}')
            self.cli(isolated, cli, ir, "-o", "app", error="Bell.llqir")
            self.assertEqual((isolated/"app").read_bytes(), first)

    def test_saved_ir_specialization(self):
        with tempfile.TemporaryDirectory() as d:
            cli = ROOT/"bin/llvqm"
            self.cli(d, cli, "-S", EX/"rotations.llq", EX/"adaptive.llq")
            self.cli(d, cli, "rotations.llqir", "-o", "rotate", error="theta")
            self.assertFalse((Path(d)/"rotate").exists())
            for suffix in ("llq", "llqir"):
                src = EX if suffix == "llq" else Path(d)
                self.cli(d, cli, src/("rotations."+suffix), "--bind", "theta=pi", "-o", "rotate")
                self.assertEqual(self.cli(d, "./rotate", "--samples", ".75"), "1\n")
                self.cli(d, cli, src/("adaptive."+suffix), "-o", "feedback-"+suffix)
            for samples, expected in CASES:
                args = ("--samples", ",".join(map(str, samples)), "--json")
                direct = json.loads(self.cli(d, "./feedback-llq", *args))
                self.assertEqual(word(direct), expected)
                self.assertEqual(json.loads(self.cli(d, "./feedback-llqir", *args)), direct)

    def test_qlink_multiple_sources(self):
        with tempfile.TemporaryDirectory() as d:
            root, cli = Path(d), ROOT/"bin/llvqm"
            scratch = root/"tmp"
            scratch.mkdir()
            env = dict(os.environ, TMPDIR=str(scratch))
            # Explicit sources take precedence over stale objects on the search path.
            old = root/"Prepare.oq"
            old.write_bytes(b"existing object")
            lib, main = EX/"qlink/Prepare.llq", EX/"qlink/Bell.llq"
            self.assertEqual(self.cli(d, cli, lib, main, "-I", d, "-o", "app", env=env), "")
            self.assertEqual(self.cli(d, "./app", "--samples", ".25,.75"), "11\n")
            self.assertEqual(self.cli(d, "./app", "--samples", ".75,.25"), "00\n")
            self.assertFalse((root/"a.out").exists())
            first = (root/"app").read_bytes()
            self.cli(d, cli, lib, main, "-o", "app", env=dict(env, LLVM_BIN=d),
                     error="LLVM tool clang not found")
            self.assertEqual((root/"app").read_bytes(), first)
            self.assertEqual(old.read_bytes(), b"existing object")
            self.assertEqual(list(root.rglob("*.oq")), [old])
            self.assertFalse(list(scratch.rglob("entry.lean")))

    def test_qlink_source_imports(self):
        with tempfile.TemporaryDirectory() as d:
            root, cli = Path(d), ROOT/"bin/llvqm"
            (root/"Lib").mkdir()
            (root/"Lib/Gate.llq").write_text("""llq 1
def turn (q : Qubit) : Circuit Unit := applyGate .rx [q] ["theta"]
""")
            (root/"Main.llq").write_text("""llq 1
import Lib.Gate
namespace Demo
private def rotate : Circuit Bool := do
  let q ← qubit
  turn q
  measure q
#circuit rotate with { params := ["theta"] }
end Demo
""")
            self.cli(d, cli, "Main.llq", "Lib/Gate.llq", "--root", ".", "--bind", "theta=pi")
            self.assertEqual(self.cli(d, "./a.out", "--samples", ".75"), "1\n")
            self.assertFalse(list(root.rglob("*.oq")))

    def test_qlink_source_entries(self):
        with tempfile.TemporaryDirectory() as d:
            cli, lib, read = ROOT/"bin/llvqm", EX/"qlink/Prepare.llq", EX/"qlink/Read.llq"
            self.cli(d, cli, lib, read, error="missing #run")
            self.cli(d, cli, lib, lib, error="duplicate input module")
            self.cli(d, cli, EX/"bell.llq", EX/"feedback.llq", error="multiple entry points")
            self.cli(d, cli, EX/"bell.llq", EX/"feedback.llq", "--entry", "bell", "-o", "chosen")
            self.assertEqual(self.cli(d, "./chosen", "--samples", ".25,.75"), "11\n")
            self.cli(d, cli, lib, read, "--stage", "prep", "--entry", "outputPair", "-o", "staged")
            self.assertEqual(self.cli(d, "./staged", "--samples", ".25,.75"), "11\n")
            (Path(d)/"A.llq").write_text("llq 1\nimport B\n")
            (Path(d)/"B.llq").write_text("llq 1\nimport A\n")
            self.cli(d, cli, "A.llq", "B.llq", error="cyclic import")
            self.assertFalse((Path(d)/"a.out").exists())

    def test_qlink_objects(self):
        with tempfile.TemporaryDirectory() as d:
            llvqm, qlink = ROOT/"bin/llvqm", ROOT/"bin/qlink"
            self.cli(d, llvqm, "-c", EX/"qlink/Prepare.llq", EX/"qlink/Read.llq",
                     env=dict(os.environ, LLVM_BIN=d))
            self.cli(d, llvqm, "-o", "typed", "Prepare.oq", "--entry", "readPair prepare", "Read.oq")
            objects = ("Prepare.oq", "Read.oq")
            self.cli(d, qlink, *objects, "--stage", "prep", "--entry", "outputPair", "-o", "linked")
            (Path(d)/"Main.llq").write_text("llq 1\nimport Read\n#run readPair prepare\n")
            self.cli(d, llvqm, "qlink", "Main.llq", "-I", ".", "Prepare.oq", "-o", "mixed")
            self.cli(d, qlink, "Main.llq", EX/"qlink/Read.llq", "Prepare.oq", "-o", "combined")
            for app in ("typed", "linked", "mixed", "combined"):
                self.assertEqual(self.cli(d, "./"+app, "--samples", ".25,.75"), "11\n")
                self.assertEqual(self.cli(d, "./"+app, "--samples", ".75,.25"), "00\n")
            # Flipping the first wire after preparing the pair gives opposite bits.
            self.cli(d, qlink, *objects, "--stage", "prep", "--stage",
                     "do let a ← qubit; let _ ← qubit; gate .x a", "--entry", "outputPair")
            self.assertEqual(self.cli(d, "./a.out", "--samples", ".25,.75"), "10\n")
            self.assertEqual(self.cli(d, "./a.out", "--samples", ".75,.25"), "01\n")
            self.cli(d, qlink, *objects, error="requires --entry")
            self.cli(d, qlink, *objects, "--entry", "prep", "-o", "Prepare.oq", error="overwrite")
            self.cli(d, qlink, *objects, "Prepare.oq", "--entry", "prep", error="duplicate input module")
            self.cli(d, qlink, *objects, "--entry", "outputPair", "--stage", "qubit >>= gate .x",
                     error="stage 1 qubit count 1")
            self.cli(d, qlink, *objects, "--entry", "outputPair", "--stage", "outputPair",
                     error="stage 1 must have no output")

    def test_qlink_specialization(self):
        with tempfile.TemporaryDirectory() as d:
            cli = ROOT/"bin/llvqm"
            self.cli(d, cli, EX/"rotations.llq", "--bind", "theta=pi", "-o", "apps/rotate")
            self.assertEqual(self.cli(d, "apps/rotate", "--samples", ".75"), "1\n")
            self.cli(d, cli, EX/"adaptive.llq", "-o", "feedback")
            ir = l.load(EX/"adaptive.llq")
            for samples, expected in CASES:
                actual = json.loads(self.cli(d, "./feedback", "--samples", ",".join(map(str, samples)), "--json"))
                self.assertEqual(word(actual), expected)
                lean = l.run(ir, samples)
                self.assertEqual(actual, {k: lean[k] for k in ("bits", "measurements", "draws")})
            self.cli(d, cli, EX/"bell.llq", "--max-qubits", "1", error="capacity exceeded")
            self.cli(d, cli, EX/"bell.llq", "--bind", "typo=1", error="unknown parameter")
            self.cli(d, cli, EX/"bell.llq", "-o", "bell.oq", error="llvqm compile")

    def test_jit_batches(self):
        from unittest.mock import patch
        from llvqm.core import run_shots
        from llvqm.qir import llvm_run

        ir = l.load(EX / "adaptive.llq")
        with patch("llvqm.qir.llvm_run", wraps=llvm_run) as invoke:
            results = list(run_shots(ir, 1025, seed=50, jit=True))
            commands = [Path(call.args[0][0]).name for call in invoke.call_args_list]
            self.assertEqual(commands, ["clang", "llvm-as", "lli", "lli"])
        expected = list(run_shots(ir, 1025, seed=50))
        self.assertEqual(len(results), 1025)
        self.assertEqual({s["draws"] for s in results}, {3, 4})
        for a, b in zip(results, expected, strict=True):
            for key in ("bits", "measurements", "draws"):
                self.assertEqual(a[key], b[key])
        cli = subprocess.run([ROOT/"bin/llvqm", "run", "-", "--from", "llqir", "--json",
                              "--jit", "--shots", "6", "--seed", "50"],
                             input=json.dumps(ir), text=True, capture_output=True, check=True)
        self.assertEqual(list(map(json.loads, cli.stdout.splitlines())), results[:6])

    def test_terminal_ghz_batch(self):
        from llvqm.core import run_shots
        n = 10
        ops = [op("h", 0)] + [op("cx", i-1, i) for i in range(1, n)]
        ops.extend(op("measure", i, slot=i) for i in range(n))
        ir = flow(n, [block(ops, list(reversed(range(n))))], n)
        lean = list(run_shots(ir, 200, seed=12))
        jit = list(run_shots(ir, 200, seed=12, jit=True))
        self.assertEqual([s["measurements"] for s in lean], [s["measurements"] for s in jit])
        self.assertEqual([word(s) for s in lean], [word(s) for s in jit])

    def test_jit_terminal_sampling(self):
        from unittest.mock import patch
        from llvqm.core import run_samples
        from llvqm.qir import _terminal_readout, llvm_run

        # Dense input, two unconditional blocks, repeated measurement, a
        # discarded result and a reordered projection with duplicate slots.
        ir = flow(4, [
            block([op("barrier", 0, 3), op("measure", 0, slot=3),
                   op("measure", 2, slot=1), op("measure", 3, slot=5),
                   op("measure", 0, slot=2)], [5, -1, 2, 1, 3, -2, 5]),
            block([op("h", j) for j in range(4)] + [op("s", 1), op("cx", 0, 1),
                   op("measure", 1, slot=0)], test=-2)], 7)
        self.assertTrue(_terminal_readout(ir))
        for op_after in [op("reset", 1), op("x", 0)]:
            changed = deepcopy(ir)
            changed["blocks"][0]["ops"].append(op_after)
            self.assertFalse(_terminal_readout(changed))
        self.assertFalse(_terminal_readout(flow(1, [block([op("reset", 0)])], 0)))

        def count_entries(args, *rest):
            # Check the actual ORC call count without a timing threshold.
            if Path(args[0]).name == "clang":
                runtime, = [Path(p) for p in args if str(p).endswith(".c")]
                runtime.write_text("#define __quantum__rt__initialize initialize_impl\n" +
                                   runtime.read_text() + """
#undef __quantum__rt__initialize
void __quantum__rt__initialize(Handle h) {
    static int calls;
    if (++calls > 1) fail("repeated state preparation");
    initialize_impl(h);
}
""")
            return llvm_run(args, *rest)

        rng = random.Random(150)
        rows = [[rng.random() for _ in range(6)] for _ in range(1025)]
        rows[:3] = [[x] * 6 for x in (0., .5, .9999999999999999)]
        with patch("llvqm.qir.llvm_run", side_effect=count_entries):
            shared = list(run_samples(ir, rows, jit=True))
        with patch("llvqm.qir._terminal_readout", return_value=False):
            scalar = list(run_samples(ir, rows, jit=True))
        self.assertEqual(shared, scalar)
        self.assertEqual(len(shared), 1025)
        self.assertEqual({row["draws"] for row in shared}, {5})

    def test_jit_incomplete_shot(self):
        from unittest.mock import patch
        from llvqm.qir import execute_batches, llvm_run

        ir = flow(1, [block([op("measure", 0), op("measure", 0, slot=1)], [1])], 1)
        # Every path needs two draws, so Python rejects the row before lli runs.
        with patch("llvqm.qir.llvm_run", wraps=llvm_run) as tool:
            with self.assertRaisesRegex(l.Error, "^qJIT: need at least 2 draws on this path, got 1$"):
                list(execute_batches(ir, [[[.25], [.75, .25]]], 20))
            self.assertNotIn("lli", [Path(c.args[0][0]).name for c in tool.call_args_list])
        # invoke appends stdout to stderr on failure. No JSON prefix or suffix
        # may leak, and the next row must not supply the missing second draw.
        branch = flow(1, [block([], [0]), block([op("measure", 0, slot=1)], [1]),
                          block([op("h", 0), op("measure", 0)], test=0, one=1, zero=0)], 1)
        for circuit in (ir, branch):
            with patch("llvqm.qir._fewest_draws", return_value=0), \
                    self.assertRaisesRegex(l.Error, "^qJIT: need at least 2 draws on this path, got 1$"):
                list(execute_batches(circuit, [[[.25], [.75, .25]]], 20))
        with self.assertRaisesRegex(l.Error, r"^qJIT: invalid draw, expected a number in \[0,1\)$"):
            list(execute_batches(ir, [[[.25, 1.5]]], 20))

    def test_jit_zero_draws(self):
        from llvqm.core import run_shots

        ir = flow(0, [block([], [-1, -2])], 2)
        self.assertEqual(list(run_shots(ir, 2, jit=True)),
                         [dict(bits=[False, True], draws=0, measurements=[])] * 2)

    def compare(self, ir, samples):
        a = l.run(ir, samples)
        b = l.run(ir, samples, jit=True)
        for k in ("bits","draws","measurements"):
            self.assertEqual(a[k],b[k])
        return word(a)

    def test_adaptive(self):
        ir = l.load(EX/"adaptive.llq")
        self.assertIn(b"adaptive_profile", l.export(ir,"ll"))
        for samples, expected in CASES:
            self.assertEqual(self.compare(ir,samples),expected)

    def test_static(self):
        bell = l.load(EX/"bell.llq")
        self.assertIn(b"base_profile",l.export(bell,"ll"))
        self.assertEqual(self.compare(bell,[.25,.75]),"11")

    def test_large_u_phases(self):
        # In binary64, 10^16 + 1 rounds back to 10^16. The small rotation
        # changes the probability of one from about 0.813 to 0.997.
        angles = ["0", "10000000000000000", "1"]
        for gate in ("U", "u3", "cu"):
            with self.subTest(gate=gate):
                if gate == "cu":
                    ops = [op("x", 1), op("h", 0), op("cu", 1, 0, angles=angles + ["0"])]
                else:
                    ops = [op("h", 0), op(gate, 0, angles=angles)]
                ops.extend([op("h", 0), op("measure", 0)])
                ir = flow(2 if gate == "cu" else 1, [block(ops, [0])], 1)
                self.assertEqual(self.compare(ir, [.9]), "1")

    def test_u3_phase_overflow(self):
        # Both angles are finite and exactly representable, but their sum overflows.
        large = str(2**1023)
        ops = [op("u3", 0, angles=[large, large, "0"]), op("measure", 0)]
        self.assertEqual(self.compare(flow(1, [block(ops, [0])], 1), [.75]), "1")

    def test_order_and_reset(self):
        ops = [op("h",0),op("h",1),op("measure",0),op("measure",1,slot=1)]
        ir = flow(2,[block(ops,[0,1,1])],3)
        self.assertEqual(self.compare(ir,[.25,.75]),"100")
        ops.extend([op("barrier",0,1),op("reset",0),op("measure",0,slot=2)])
        ir = flow(2,[block(ops,[2,1,0])],3)
        self.assertEqual(self.compare(ir,[.25,.75,.2,.3]),"001")
