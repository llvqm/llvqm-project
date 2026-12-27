"""Source-free entry selection and the target-independent .oq contract."""
import json
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch
import zipfile

from llvqm import ControlSession, Error, run
from llvqm.archive import library_paths
from llvqm.core import ROOT, read_program
from llvqm.objects import Object, digest
from test_driver import CLI, EX, LINK, Project

QAR = ROOT/"bin/qar"


class Objects(Project):
    def write(self, name, text):
        (self.root/name).write_text(text, encoding="utf-8")

    def hide(self, *names):
        for name in names:
            (self.root/name).unlink()

    def test_closed_control_entry_and_real_lean_fallback(self):
        n = 2**100 + 1
        self.write("Values.llc", f"""llc 2
namespace Demo
def limit := {n}
control def collect (x : Nat) (b : Bool) : Unit × Vector Bool 3 × Option Bool := do
  let bits := #v[b, x == {n}, b]
  if b then return ((), bits, some false)
  return ((), bits, none)
#run collect {n} (input Bool "判定")
end Demo
""")
        self.cli("-c", "Values.llc")
        self.hide("Values.llc")
        args = ["-v", "-S", "Values.oq", "-o", "-"]
        direct = self.cli(*args)
        self.assertIn("selected compiled entry", direct.stderr)
        self.assertIn("--llcir2", direct.stderr)
        for value, fast in [(str(n), True), ("Demo.limit", False), (f"({n-1} + 1)", False)]:
            p = self.cli(*args, "--entry", f'Demo.collect {value} (input Bool "判定")')
            self.assertEqual("selected compiled entry" in p.stderr, fast)
            self.assertEqual(p.stdout, direct.stdout)
        error = self.cli(*args, "--entry", "Demo.collect true false", error="expected Nat")
        self.assertIn("--entry", error.stderr)
        self.assertNotIn("selected compiled entry", error.stderr)
        program = read_program(self.root/"Values.oq")
        self.hide("Values.oq")
        fast = program.inspect(build=True)
        with patch.object(program, "_object_entry", return_value=None):
            self.assertEqual(program.inspect(build=True), fast)
        # A valid selection must still agree with the authenticated index.
        program.target = "Demo.unrelated"
        with self.assertRaisesRegex(Error, "disagrees with the checked"):
            program.inspect(build=True)

    def test_structured_control_object(self):
        self.write("Packet.llc", """llc 2
control def readPacket (p : Vector Int 2) (i : Nat) : Bool := do
  let valid := match p[i]? with
    | some x => x < 0
    | none => false
  return valid

control def probe (x : Int) (i : Nat) : Bool := do
  let p : Vector Int 2 := #v[x, 1]
  return readPacket p i

#run probe (-42) (input Nat "i")
""")
        self.cli("-c", "Packet.llc")
        self.hide("Packet.llc")
        p = self.cli("-v", "-S", "Packet.oq", "-o", "-")
        self.assertIn("selected compiled entry", p.stderr)
        for i in (0, 1, 2):
            with ControlSession(json.loads(p.stdout), inputs={"i": str(i)}) as s:
                self.assertEqual(s.run()["bits"], [i == 0])

    def test_wire_helper_in_imported_object(self):
        self.write("Wires.llq", """llq 2
namespace Wires
control def flip (q : Qubit) (enabled : Bool) : Unit := do
  if enabled then gate .x q
  return ()
control def send (a b : Qubit) : Unit := do
  flip b true
  cx b a
  return ()
end Wires
""")
        self.write("Caller.llq", """llq 2
import Wires
control def go : Bool := do
  let a ← qubit
  let b ← qubit
  qfor static _ in [:3] do
    Wires.send b a
  let x ← measure a
  return x
#run go
""")
        self.cli("-c", "Wires.llq", "Caller.llq")
        self.hide("Wires.llq", "Caller.llq")
        args = ["-v", "-S", "Caller.oq", "-I.", "-o", "-"]
        fast = self.cli(*args)
        self.assertIn("selected compiled entry", fast.stderr)
        self.assertEqual(fast.stdout, self.cli(*args, "--entry", "go").stdout)
        self.assertEqual(run(json.loads(fast.stdout), [.25])["bits"], [True])
        self.cli(*args, "--entry", "Wires.flip true true", error="cannot be an entry")

    def test_custom_scalar_dictionary(self):
        self.write("Custom.llq", """llq 2
open LLVQM.Control.Source
local instance : Scalar Bool := { instScalarBool with wrap := fun b => instScalarBool.wrap (!b) }
control def choose (x : Bool) : Bool := do
  return x
#run choose true
""")
        self.cli("-c", "Custom.llq")
        self.hide("Custom.llq")
        p = self.cli("-v", "-S", "Custom.oq", "-o", "-")
        self.assertNotIn("selected compiled entry", p.stderr)
        self.assertEqual(self.cli("run", "Custom.oq").stdout, "0\n")
        self.assertEqual(json.loads(p.stdout), read_program(self.root/"Custom.oq").compile())

    def test_saved_scopes_and_explicit_inputs(self):
        self.write("Defs.llq", """llq 1
def choosePublic : Circuit Bool := pure false
private def choice : Circuit Bool := .fail "do not run this default"
#run choice
""")
        self.write("Main.llq", """llq 1
import Defs
namespace Hidden
private def choice : Circuit Bool := pure true
private def settings : LLVQM.Config := {registers := some [⟨"chosen", 1⟩]}
#circuit choice with settings
end Hidden
""")
        self.cli("-c", "Main.llq", "Defs.llq")
        self.hide("Main.llq", "Defs.llq")
        index = Object.read(self.root/"Main.oq").index
        default, = index["entries"]
        self.assertEqual(default["kind"], "#circuit")
        self.assertEqual(default["range"]["line"], 6)
        self.assertNotIn("Hidden.choice", [d["name"] for d in index["declarations"]])
        ir = json.loads(self.cli("compile", "Main.oq", "-I.").stdout)
        self.assertEqual(ir["registers"], [dict(name="chosen", width=1)])
        self.assertEqual(run(ir)["bits"], [True])
        self.cli("run", "Defs.oq", error="do not run this default")
        for tool in (CLI, LINK):
            p = self.cli("Defs.oq", "Main.oq", error="multiple entry points", tool=tool)
            for fragment in ("Main.llq:6:1", "Defs.llq:4:1", "--entry", "-I"):
                self.assertIn(fragment, p.stderr)
            self.assertNotIn("do not run this default", p.stderr)
        chosen = self.cli("-S", "Defs.oq", "Main.oq", "--entry", "choosePublic", "-o", "-")
        self.assertEqual(run(json.loads(chosen.stdout))["bits"], [False])
        self.cli("rcs", "libdeps.aq", "Defs.oq", tool=QAR)
        self.hide("Defs.oq")
        self.assertEqual(self.cli("run", "Main.oq", "-L.", "-ldeps").stdout, "1\n")

    def test_missing_multiple_and_override_in_one_module(self):
        self.write("Only.llq", "llq 1\ndef good : Circuit Bool := pure true\n")
        self.write("Twice.llq", "llq 1\nimport Only\n#run good\n#run good\n")
        self.cli("-c", "Twice.llq", "Only.llq")
        self.hide("Only.llq", "Twice.llq")
        missing = self.cli("Only.oq", error="missing #run")
        self.assertIn("--entry", missing.stderr)
        many = self.cli("compile", "Twice.oq", "-I.", error="multiple entry points")
        for loc in ("Twice.llq:3:1", "Twice.llq:4:1"):
            self.assertIn(loc, many.stderr)
        self.assertEqual(self.cli("run", "Twice.oq", "-I.", "--entry", "good").stdout, "1\n")

    def test_preview_uses_direct_indices_without_linking(self):
        self.write("Lib.llq", "llq 1\ndef good : Circuit Bool := pure true\n")
        self.write("Main.llq", "llq 1\nimport Lib\n#run good\n")
        self.cli("-c", "Main.llq", "Lib.llq")
        self.hide("Lib.llq", "Main.llq")
        before = set(self.root.iterdir())
        for files in (["Lib.oq", "Main.oq"], ["Main.oq", "Lib.oq"]):
            p = self.cli("-###", "-S", *files, "-L.", "-lmissing")
            self.assertIn("write Main.llqir", p.stderr)
            self.assertNotIn("write Lib.llqir", p.stderr)
            self.assertEqual(p.stdout, "")
        plan = self.cli("-###", "-S", "Main.oq", "Lib.oq", "--entry", "good")
        self.assertIn("write a.llqir", plan.stderr)
        self.assertEqual(before, set(self.root.iterdir()))
        self.cli("-S", "Lib.oq", "Main.oq")
        self.assertEqual(run(json.loads((self.root/"Main.llqir").read_bytes()))["bits"], [True])

    def test_dependencies_through_an_archive_and_repeated_header_reads(self):
        self.write("Base.llq", "llq 1\ndef base : Circuit Bool := pure true\n")
        self.write("Middle.llq", "llq 1\nimport Base\ndef middle := base\n#run middle\n")
        self.cli("-c", "Middle.llq", "Base.llq")
        self.cli("rcs", "libhelpers.aq", "Middle.oq", tool=QAR)
        self.hide("Middle.llq", "Middle.oq", "Base.oq")
        for name in ("Client", "Second"):
            self.write(name+".llq", "llq 1\nimport Middle\n#run middle\n")
        # Both walks read the same object in a single Lean process. Middle's
        # dependency determines build order, its own #run is never selected.
        flags = ["-L.", "-lhelpers"]
        self.cli("-c", "Client.llq", "Second.llq", "Base.llq", *flags)
        self.hide("Client.llq", "Second.llq", "Base.llq")
        for name in ("Client", "Second"):
            self.assertEqual(self.cli("run", name+".oq", "-I.", *flags).stdout, "1\n")

    def test_hierarchical_control_and_classical_output_boundary(self):
        self.write("Feedback.llq", (EX/"first-hit-v2.llq").read_text())
        self.cli("-c", "Feedback.llq", "--root", ".", "-o", "Pkg/Feedback.oq")
        self.hide("Feedback.llq")
        obj = "Pkg/Feedback.oq"
        self.assertEqual(Object.read(self.root/obj).index["module"], ["Pkg", "Feedback"])
        result = self.cli("run", obj, "--root", ".", "--samples", ".75,.25",
                          "--inputs", '{"want":true}')
        self.assertEqual(result.stdout, "0\n")
        self.write("prior.llcir", "preserve me")
        self.cli("-S", obj, "--root", ".", "-o", "prior.llcir", error="LLCIR 2")
        self.assertEqual((self.root/"prior.llcir").read_text(), "preserve me")

    def test_preserve_classical_versions(self):
        one, two = (EX/"parity.llc").read_text(), (EX/"parity-v2.llc").read_text()
        self.write("First.llc", one)
        self.write("Second.llc", two)
        self.write("Quantum.llq", two.replace("llc 2", "llq 2", 1))
        self.cli("-c", "First.llc", "Second.llc", "Quantum.llq")
        self.hide("First.llc", "Second.llc", "Quantum.llq")
        for name in ("First", "Second", "Quantum"):
            ext = ".llqir" if name == "Quantum" else ".llcir"
            preview = self.cli("-###", "-S", name+".oq")
            self.assertIn("write "+name+ext, preview.stderr)
            self.assertFalse((self.root/(name+ext)).exists())
            self.cli("-S", name + ".oq")
        old = json.loads((self.root/"First.llcir").read_bytes())
        self.assertEqual(old["format"], "llvqm.ir/1")
        self.assertEqual(run(old)["bits"], [True])
        self.assertEqual(json.loads(self.cli("run", "First.oq", "--json").stdout), {"bits": [True]})
        self.assertEqual(self.cli("run", "First.oq", "--entry", "parity true true").stdout, "0\n")
        self.cli("-S", "First.oq", "--entry", "parity true true")
        self.assertEqual(run(json.loads((self.root/"First.llcir").read_bytes()))["bits"], [False])
        self.assertFalse((self.root/"First.llqir").exists())
        bad = self.cli("run", "First.oq", "--entry", "(do let x ← qubit; measure x : Circuit Bool)",
                       error="LLC 1: quantum")
        self.assertIn("--entry: error:", bad.stderr)
        data = (self.root/"Second.llcir").read_bytes()
        self.assertEqual(data, (self.root/"Quantum.llqir").read_bytes())
        self.assertEqual(json.loads(data)["format"], "llvqm.ir/2")
        for n, expected in [("6", "0"), ("7", "1")]:
            p = self.cli("run", "Second.oq", "--inputs", json.dumps(dict(n=n)))
            self.assertEqual(p.stdout.strip(), expected)
        bad = self.cli("inspect", "Second.oq", "--entry", "parity false",
                       "-fdiagnostics-format=sarif-stderr", error="expected Nat")
        issue, = json.loads(bad.stderr)["runs"][0]["results"]
        loc = issue["locations"][0]["physicalLocation"]
        self.assertEqual(loc["artifactLocation"]["uri"], "llvqm:argument/--entry")
        self.assertEqual(loc["region"]["endColumn"], 13)
        self.cli("-S", "First.oq", "Second.oq", "--entry", "parity true false",
                 error="cannot mix version 1 and version 2")
        self.write("Wrong.llq", "llq 1\nimport Second\n")
        self.cli("-c", "Wrong.llq", "-I.", error="cannot mix version 1 and version 2")

    def test_reproducibility_integrity_and_debug_independence(self):
        source = self.root
        for name in ("one", "two"):
            self.root = source/name
            self.root.mkdir()
            self.write("Gates.llq", "llq 1\ndef getBit : Circuit Bool := pure true\n")
            self.write("Use.llq", "llq 1\nimport Gates\n#run getBit\n")
            self.cli("-c", "-g", "-save-temps", "Use.llq", "Gates.llq")
            self.cli("rcs", "libexample.aq", "Gates.oq", "Use.oq", tool=QAR)
            self.cli("-S", "-I.", "Use.oq")
            self.hide("Use.llq", "Gates.llq")
        for file in ("Use.oq", "Gates.oq", "libexample.aq", "Use.llqir", "Use.oq.temps/sources/Use.c"):
            self.assertEqual((source/"one"/file).read_bytes(), (source/"two"/file).read_bytes(), file)
        use = Object.read(self.root/"Use.oq")
        self.assertEqual(use.c, (self.root/"Use.oq.temps/sources/Use.c").read_bytes())
        self.assertIn(use.index["initializer"].encode(), use.c)
        self.assertIn(b"initialize_Gates(", use.c)
        self.assertNotIn(bytes(self.root), use.core)
        file = self.root/"Gates.oq"
        data = file.read_bytes()
        gates = Object.read(file)
        self.assertNotEqual(gates.digest, gates.link_digest)
        self.assertEqual(use.index["abi"]["imports"][0]["digest"], digest(gates.core))
        with zipfile.ZipFile(self.root/"libexample.aq") as z:
            first = json.loads(z.read("manifest.json"))["modules"][0]
            self.assertEqual(first["digest"], digest(data))
            self.assertEqual(first["linkDigest"], digest(gates.core))
        file.write_bytes(gates.core)
        self.assertEqual(self.cli("run", "Use.oq", "-I.").stdout, "1\n")
        self.cli("rcs", "libplain.aq", "Gates.oq", tool=QAR)
        for flags in (["-lplain", "-lexample"], ["-lexample", "-lplain"]):
            report = json.loads(self.cli("--check-abi", "Use.oq", "-L.", *flags).stdout)
            dep, = [m for m in report["objects"] if m["manifest"]["module"] == ["Gates"]]
            self.assertEqual(dep["digest"], gates.digest)
            self.assertEqual(dep["linkDigest"], gates.link_digest)
        # The plain build has the same link identity as a stripped debug build.
        self.write("Gates.llq", "llq 1\ndef getBit : Circuit Bool := pure true\n")
        self.cli("-c", "Gates.llq")
        self.assertEqual(file.read_bytes(), gates.core)
        for offset in (data.index(gates.c)+8, data.index(b'"schema":"llvqm.oq/1"'), data.index(b"RGates.llq")):
            damaged = bytearray(data)
            damaged[offset] ^= 1
            file.write_bytes(damaged)
            self.cli("--check-abi", "Use.oq", "-I.", error="SHA-256 mismatch")
            self.cli("rcs", "libbroken.aq", "Gates.oq", error="SHA-256 mismatch", tool=QAR)
            self.assertFalse((self.root/"libbroken.aq").exists())
        file.write_bytes(gates.core.replace(b"\x00\xffLLVQM.oq/1", b"\x00\xffLLVQM.oq/9"))
        self.cli("--check-abi", "Gates.oq", error=".oq index")


class Controls(Project):
    def setUp(self):
        super().setUp()
        for name, expr in [("Echo", "b"), ("Invert", "!b")]:
            (self.root/(name+".lean")).write_text(f"def {name}.classify (b : Bool) := {expr}\n")
        retry = (EX/"first-hit-v2.llq").read_text().partition("#run")[0].replace("firstHit", "retry")
        self.body = retry.replace("llq 2\n", "llq 2\nimport Echo\nimport Invert\n") + """
namespace Feedback
section
open Echo
control def classifyResult (b : Bool) : Bool := do
  let x ← host classify b
  return x
end
section
open Invert
control def other (b : Bool) : Bool := do
  let x ← host classify b
  return x
end
control def twice (b : Bool) : Bool := do
  let x ← classifyResult b
  let y ← classifyResult x
  return y
control def never (b : Bool) : Bool := do
  if false then
    let x ← classifyResult b
    return x
  return b
control def both : Bool × Bool := do
  let q ← qubit
  gate .h q
  let b ← measure q
  let x ← classifyResult b
  let y ← other b
  return (x, y)
#run both
end Feedback
"""
        (self.root/"Lib.llq").write_text(self.body)
        (self.root/"Use.llq").write_text("llq 2\nimport Lib\n#run Feedback.both\n")
        self.cli("-c", "Use.llq", "Lib.llq", "Echo.lean", "Invert.lean")
        self.cli("rcs", "libfeedback.aq", "Echo.oq", "Invert.oq", "Lib.oq", tool=QAR)
        for name in ("Lib.llq", "Use.llq", "Echo.lean", "Invert.lean"):
            (self.root/name).unlink()

    def test_source_free_selection_and_feedback(self):
        args = SimpleNamespace(include=[], library_dirs=[self.root], libraries=["feedback"])
        program = read_program(self.root/"Use.oq", paths=[self.root])
        with library_paths(args) as libraries:
            from_archive = read_program(self.root/"Use.oq", paths=libraries)
        # The verified snapshot survives removal of the archive extraction.
        info = from_archive.inspect()
        self.assertEqual(info["mode"], "host-only")
        self.assertEqual(info["entry"], "Feedback.both")
        self.assertEqual([(r["module"], r["name"], r["type"]) for r in info["hostReferences"]],
                         [(["Echo"], "Echo.classify", "Bool → Bool"),
                          (["Invert"], "Invert.classify", "Bool → Bool")])
        self.assertEqual([r["label"] for r in info["hostReferences"]], ["classify", "classify"])
        self.assertEqual([r["path"] for r in info["hostReferences"]], info["hosts"])
        # Naming Lib explicitly promotes its own #run to a competing default.
        many = self.cli("-S", "Use.oq", "Lib.oq", "-I.", error="multiple entry points")
        self.assertIn("Lib.llq:", many.stderr)
        self.assertIn("Use.llq:3:1", many.stderr)
        # Independent, unlinked source execution is the reference for both
        # the results and the order of feedback and host events.
        source = self.root/"Inline.llq"
        source.write_text(self.body.replace("import Echo\nimport Invert",
            "def Echo.classify (b : Bool) := b\ndef Invert.classify (b : Bool) := !b"))
        direct = read_program(source)
        for sample, bits in [(.25, [True, False]), (.75, [False, True])]:
            expected = run(direct, [sample], trace_limit=32)
            self.assertEqual(run(program, [sample], trace_limit=32), expected)
            self.assertEqual(expected["bits"], bits)
            self.assertEqual(sum(event["kind"] == "host" for event in expected["events"]), 2)
            with ControlSession(from_archive, samples=[sample], trace_limit=32) as session:
                for cut in range(expected["steps"]):
                    paused = session.advance(int(cut != 0))
                    self.assertEqual(paused["events"], expected["events"][:cut])
                    self.assertEqual(session.advance(0), paused)
                self.assertEqual(session.run(), expected)
        for suffix in ("Lib.oq", "Echo.oq", "Invert.oq"):
            (self.root/suffix).unlink()
        (self.root/"Client.llq").write_text("llq 2\nimport Lib\n#run Feedback.both\n")
        self.assertEqual(self.cli("run", "Client.llq", "-L.", "-lfeedback", "--samples", ".25").stdout, "10\n")
        self.assertEqual(self.cli("run", "Use.oq", "-L.", "-lfeedback", "--samples", ".75").stdout, "01\n")
        (self.root/"Facade.lean").write_text("import Lib\n")
        self.cli("-c", "Facade.lean", "-L.", "-lfeedback")
        (self.root/"Facade.lean").unlink()
        self.cli("run", "Facade.oq", "-L.", "-lfeedback", error="missing #run")
        self.assertEqual(self.cli("run", "Facade.oq", "-L.", "-lfeedback",
                                  "--entry", "Feedback.other false").stdout, "1\n")

    def test_reachability_and_dependency_identity(self):
        repeated = json.loads(self.cli("inspect", "Use.oq", "-L.", "-lfeedback",
                                       "--entry", "Feedback.twice true").stdout)
        path = "Feedback.twice → Feedback.classifyResult → classify"
        self.assertEqual(repeated["hosts"], [path, path])
        self.assertEqual([r["name"] for r in repeated["hostReferences"]], ["Echo.classify"]*2)
        saved = None
        for path, flags in [("Lib.oq", ["-I."]), ("Use.oq", ["-L.", "-lfeedback"])]:
            select = [path, *flags, "--entry"]
            data = self.cli("-S", *select, 'retry (input Bool "want")', "-o", "-").stdout
            self.assertNotIn("classify", data)
            self.assertNotIn("hostReferences", data)
            self.assertEqual(run(json.loads(data), [.75, .25], inputs={"want": True})["bits"], [False])
            if saved is not None:
                self.assertEqual(data, saved)
            saved = data
            self.cli("compile", *select, "Feedback.never true",
                     error="Feedback.never → Feedback.classifyResult → classify")
            info = json.loads(self.cli("inspect", *select, "Feedback.other false").stdout)
            host, = info["hostReferences"]
            self.assertEqual(host["name"], "Invert.classify")
            self.assertEqual(self.cli("run", *select, "Feedback.other false").stdout, "1\n")
        # The signature is identical. An importer still pins the implementation.
        (self.root/"Echo.lean").write_text("def Echo.classify (b : Bool) := !b\n")
        self.cli("-c", "Echo.lean")
        self.cli("rcs", "libfeedback.aq", "Echo.oq", tool=QAR)
        for flags in (["-I."], ["-L.", "-lfeedback"]):
            p = self.cli("run", "Use.oq", *flags, "--samples", ".25", error="ABI import mismatch for Echo")
            for detail in ("Use → Lib", "Lib → Echo", "rebuild", "Lib.oq"):
                self.assertIn(detail, p.stderr)
            self.assertFalse(p.stdout)


class Native(Project):
    def test_compile_saved_c_after_removing_sources(self):
        self.env["ELAN_TOOLCHAIN"] = (ROOT/"lean-toolchain").read_text().strip()
        for file in ("Hit.llq", "Decide.lean"):
            (self.root/file).write_bytes((EX/"qlink/host"/file).read_bytes())
        self.cli("-c", "Hit.llq", "Decide.lean")
        for file in ("Hit.llq", "Decide.lean"):
            (self.root/file).unlink()
        for name in ("Hit", "Decide"):
            obj = Object.read(self.root/(name+".oq"))
            self.assertEqual(obj.index["initializer"], "initialize_"+name)
            (self.root/(name+".c")).write_bytes(obj.c)
            self.cli("-c", name+".c", "-o", name+".o", tool="leanc")
            self.assertGreater((self.root/(name+".o")).stat().st_size, 0)

    def test_source_object_and_mixed_links(self):
        lib = (EX/"qlink/Prepare.llq").read_text()
        main = (EX/"qlink/Bell.llq").read_text().replace("import Prepare", "import Lib")
        (self.root/"Lib.llq").write_text(lib)
        (self.root/"Main.llq").write_text(main)
        self.cli("Main.llq", "Lib.llq", "-o", "combined")
        self.cli("-c", "Main.llq", "Lib.llq")
        self.cli("Main.llq", "Lib.oq", "-o", "mixed")
        self.cli("Lib.llq", "Main.oq", "-o", "consumer", tool=LINK)
        (self.root/"Main.llq").unlink()
        (self.root/"Lib.llq").unlink()
        self.cli("Main.oq", "Lib.oq", "-o", "forward")
        self.cli("Lib.oq", "Main.oq", "-o", "reverse", tool=LINK)
        for samples, bits in [(".25,.75", "11\n"), (".75,.25", "00\n")]:
            for app in ("combined", "mixed", "consumer", "forward", "reverse"):
                self.assertEqual(self.cli("--samples", samples, tool=self.root/app).stdout, bits)
