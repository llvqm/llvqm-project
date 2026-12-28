"""Acceptance checks for the LLC 1 source and constant-only LLQIR subset."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import llvqm
from llvqm.core import BUILD, ROOT, block, flow, instruction

EX = ROOT / "examples"
CLI = ROOT / "bin/llvqm"
PARITY = (EX / "parity.llc").read_text()
SELECT = (EX / "select.llc").read_text()
RUN = "#run (pure true : Circuit Bool)\n"
QUANTUM = "def unused : Circuit Bool := do\n  let q ← qubit\n  measure q\n"
LOOP = """llc 1
def foldParity (xs : List Bool) : Circuit Bool := do
  let mut p := false
  for bit in xs do
    if bit then p := !p
  return p
#run foldParity [true, false, true, true]
"""


def lean_env():
    return dict(os.environ, LEAN_PATH=str(BUILD / "lib/lean"),
                ELAN_TOOLCHAIN=(ROOT / "lean-toolchain").read_text().strip())


class Classical(unittest.TestCase):
    def cli(self, *args, source=None, error=False):
        result = subprocess.run([CLI, *args], text=True, capture_output=True, input=source)
        if error:
            self.assertNotEqual(result.returncode, 0, args)
            self.assertEqual(result.stdout, "")
            self.assertTrue(result.stderr.strip())
            return result.stderr
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout.strip()

    def rejected(self, body, reason="LLC 1", **kwargs):
        with self.assertRaisesRegex(llvqm.Error, reason):
            llvqm.compile_source("llc 1\n" + body, filename="bad.llc", **kwargs)

    def test_1a_whole_file(self):
        self.rejected(QUANTUM + RUN, r"bad.llc:2:.*LLC 1")
        self.rejected(RUN + QUANTUM, r"bad.llc:3:.*LLC 1")
        self.rejected("inductive P : Prop where | witness\n" +
                      QUANTUM.replace("unused", "P.ctorIdx") + RUN, "quantum or unsupported")
        llvqm.compile_source("llc 1\ninductive Choice (α : Type) where | a | b (value : α)\n" + RUN)

    def test_1b_quantum_constructors_and_branches(self):
        for body in ("def aliasQ := qubit", "def hidden := LLVQM.Circuit.alloc (α := Bool)",
                     "def g := gate .h", "def r := reset", "def b := barrier",
                     'def phase := applyGate .gphase [] ["pi"]',
                     "def test (b : Bool) : Circuit Unit := if b then barrier [] else pure ()",
                     "#eval IO.println 42"):
            with self.subTest(body=body):
                self.rejected(body + "\n" + RUN)
        self.rejected("#run (if true then pure () else barrier [] : Circuit Unit)")

    def test_1c_imported_dependencies(self):
        with tempfile.TemporaryDirectory() as d:
            Path(d, "Library.lean").write_text(
                "import LLVQM\ndef pick := true\n" + QUANTUM +
                "def helper := unused\n"
                "def hiddenBit := match helper with | .done x => x | _ => false\n")
            subprocess.run(["lean", "-o", "Library.olean", "Library.lean"],
                           cwd=d, env=lean_env(), check=True)
            header = "import Library\n"
            self.assertEqual(self.cli("run", "-", "--from", "llc", "-I", d,
                                      source="llc 1\n" + header + "#run (pure pick : Circuit Bool)"), "1")
            for body in ("#run helper", "def ignored := helper\n" + RUN,
                         "inductive T where | t\ninstance : Readout T where\n"
                         "  width := 1\n  encode _ := #v[hiddenBit]\n  decode _ := some .t\n"
                         "#run (pure T.t : Circuit T)"):
                self.rejected(header + body, paths=[d])

    def test_1d_names_and_comments(self):
        code = """llc 1
/- measure qubit #eval -/
namespace Demo
def label := "gate .h"
def measure : Circuit Bool := do
  let b ← pure true
  return b
#run measure
end Demo
"""
        self.assertEqual(self.cli("run", "-", "--from", "llc", source=code), "1")

    def compare(self, source, bits):
        ir = llvqm.compile_source(source)
        self.assertEqual(ir, llvqm.compile_source(source.replace("llc 1", "llq 1", 1)))
        constants = [-2 if bit == "1" else -1 for bit in bits]
        self.assertEqual(ir, flow(0, [block([], constants)], len(bits)))
        self.assertEqual(self.cli("run", "-", "--from", "llc", source=source), bits)
        result = llvqm.run(ir, [])  # Existing LLQIR consumer, independent of LLC execution.
        self.assertEqual(result["bits"], [b == "1" for b in bits])
        self.assertEqual((result["draws"], result["measurements"]), (0, []))

    def test_2a_loop(self):
        self.compare(LOOP, "1")
        self.compare(LOOP.replace("[true, false, true, true]", "[]"), "0")
        self.compare("""llc 1
def recursiveParity : List Bool → Bool
  | [] => false
  | b :: bs => b ^^ recursiveParity bs
#run (pure (recursiveParity [true, false]) : Circuit Bool)
""", "1")

    def test_2a_collected_vectors(self):
        self.compare("""llc 1
def even (n : Nat) : Circuit (Vector Bool n) := do
  let mut bits : Array Bool := #[]
  for i in [:n] do bits := bits.push (i % 2 == 0)
  return Vector.ofFn fun i => bits.getD i.val false
def twice : Circuit (Vector Bool 6) := do
  let a ← even 3
  let b ← even 3
  return a ++ b
#run twice
""", "101101")

    def test_2b_readout(self):
        for value, ty, bits in (("()", "Unit", ""), ("(true, false)", "Bool × Bool", "10"),
                                ("#v[true,false,true]", "Vector Bool 3", "101"),
                                ("none", "Option Bool", "00"), ("some false", "Option Bool", "10"),
                                ("some true", "Option Bool", "11")):
            with self.subTest(value=value):
                self.compare(f"llc 1\n#run (pure ({value}) : Circuit ({ty}))", bits)

    def test_2c_dependent_rule(self):
        self.compare(SELECT, "1")
        self.compare(SELECT.removesuffix("false\n") + "true\n", "0")

    def test_2d_typed_errors(self):
        self.rejected('#run (LLVQM.Circuit.fail "cannot select" : Circuit Bool)', "cannot select")
        self.rejected("#run true", "type mismatch")
        self.rejected("#run (pure true)", "Pure")
        self.rejected("#run (pure 5 : Circuit Nat)", "Readout Nat")
        p = subprocess.run(["lean", "--stdin"], text=True, capture_output=True, env=lean_env(),
                           input="import LLVQM\n" + QUANTUM +
                           "#eval LLVQM.runClassical (if false then unused else pure true)\n")
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("LLC 1", p.stdout + p.stderr)

    def test_3a_register_order_and_roundtrip(self):
        ir = flow(0, [block([], [-2, -1, -1])], 3,
                  registers=[dict(name="first", width=1), dict(name="tail", width=2)])
        with tempfile.TemporaryDirectory() as d:
            path = Path(d, "result.llcir")
            path.write_bytes(llvqm.export(ir, "llcir"))
            self.assertEqual(llvqm.load(path), ir)
            self.assertEqual(llvqm.load(path, fmt="llqir"), ir)

    def test_3b_constant_encoding(self):
        for source, expected in [(PARITY, [-2]), (PARITY.replace("true false", "true true"), [-1]),
                                 ("llc 1\n#run (pure () : Circuit Unit)", [])]:
            ir = json.loads(self.cli("compile", "-", "--from", "llc", source=source))
            self.assertEqual(ir, flow(0, [block([], expected)], len(expected)))

    def test_3c_quantum_ir_only(self):
        coeff = flow(0, [block([])], 0)
        coeff["coefficients"]["name"] = "declared"
        for ir in (flow(0, [block([instruction("gphase", angles=["pi"])])], 0),
                   flow(0, [block([]), block([], test=-2)], 0),
                   flow(0, [block([])], 0, params=["theta"]), coeff,
                   flow(1, [block([instruction("measure", 0)], [0])], 1)):
            with self.subTest(ir=ir):
                self.assertEqual(llvqm.kernel(ir), ir)
                with self.assertRaisesRegex(llvqm.Error, "LLCIR 1"):
                    llvqm.export(ir, "llcir")
                self.assertIn("LLCIR 1", self.cli("verify", "-", "--from", "llcir",
                                                   source=json.dumps(ir), error=True))

    def test_3d_invalid_in_both_formats(self):
        for ir in (dict(flow(0, [block([])], 0), format="invalid"),
                   flow(0, [block([])], 0, registers=[dict(name="a", width=0)] * 2),
                   flow(0, [block([])], 1), flow(0, [block([], [-3])], 1),
                   flow(0, [block([], [0])], 1)):
            for fmt in ("llcir", "llqir"):
                with self.subTest(ir=ir, fmt=fmt), self.assertRaises(llvqm.Error):
                    llvqm.export(ir, fmt)

    def test_4a_cli(self):
        path = EX / "parity.llc"
        self.assertEqual(self.cli("run", path), "1")
        self.assertEqual(json.loads(self.cli("run", path, "--json")), {"bits": [True]})
        with tempfile.TemporaryDirectory() as d:
            result = Path(d, "result.llcir")
            self.cli("compile", path, "-o", result)
            self.cli("verify", result)
            self.cli("verify", result, "--from", "llqir")
            self.cli("run", result, error=True)

    def test_4b_no_partial_outputs(self):
        with tempfile.TemporaryDirectory() as d:
            dest = Path(d, "previous.llcir")
            dest.write_text("keep")
            for source in ("llq 1\n" + RUN, "llc 1\ndef c := true", "llc 1\n" + RUN * 2,
                           "llc 1\n" + RUN + QUANTUM, 'llc 1\n#run (LLVQM.Circuit.fail "bad" : Circuit Bool)'):
                self.cli("compile", "-", "--from", "llc", "-o", dest, source=source, error=True)
                self.assertEqual(dest.read_text(), "keep")

    def test_4c_no_override(self):
        self.cli("run", EX / "parity.llc", "--from", "llq", error=True)
        self.cli("run", EX / "parity.llc", "--entry", "parity true true", error=True)
        self.cli("run", EX / "parity.llc", "--samples", ".5", error=True)
        self.cli("run", "-", "--from", "llc", source="llc 1\n" + RUN + QUANTUM, error=True)

    def test_5a_same_source(self):
        for args, bits in [("false false", "0"), ("false true", "1"),
                           ("true false", "1"), ("true true", "0")]:
            self.compare(PARITY.replace("true false", args), bits)

    def test_5b_quantum_regression(self):
        path = EX / "adaptive.llq"
        self.assertEqual(self.cli("run", path, "--samples", ".25,.75,.25,.75"), "111")
        self.assertEqual(llvqm.run(llvqm.load(path), [.25,.75,.25,.75])["bits"], [True]*3)
        self.rejected(path.read_text().partition("\n")[2])

    def test_5c_packaged_examples(self):
        paths = (ROOT / "ci/source-files.txt").read_text().splitlines()
        for name in ("examples/parity.llc", "examples/select.llc", "LLVQM/Classical.lean",
                     "LLVQM/ClassicalFrontend.lean", "tests/test_classical.py"):
            self.assertIn(name, paths)
            self.assertTrue((ROOT / name).is_file())
