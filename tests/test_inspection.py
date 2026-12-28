"""Editing passes and source provenance shared by the driver and the device search."""
import json
import re
import subprocess
from unittest.mock import patch
from urllib.parse import unquote, urlparse

from llvqm.core import block, flow, instruction
from test_driver import CLI, EX, Project


class Inspection(Project):
    def write(self, name, source):
        (self.root/name).write_text(source, encoding="utf-8")
        return name

    def files(self):
        return {p.relative_to(self.root): p.read_bytes() if p.is_file() else None
                for p in self.root.rglob("*")}

    def sarif(self, *args, status=1):
        result = subprocess.run([CLI, *args, "-fdiagnostics-format=sarif-stderr",
                                 "-fdiagnostics-color=always"],
                                cwd=self.root, env=self.env, text=True, capture_output=True, timeout=90)
        self.assertEqual(result.returncode, status, result.stderr)
        self.assertNotIn("\x1b", result.stderr)
        data = json.loads(result.stderr)
        self.assertEqual(data["version"], "2.1.0")
        run, = data["runs"]
        self.assertEqual(run["columnKind"], "unicodeCodePoints")
        self.assertEqual(run["tool"]["driver"]["name"], "llvqm")
        return run["results"]

    def span(self, loc):
        physical = loc["physicalLocation"]
        region = physical["region"]
        return (unquote(physical["artifactLocation"]["uri"]),
                *(region[k] for k in ("startLine", "startColumn", "endLine", "endColumn")))

    def test_expansion_boundary(self):
        bad = self.write("Bad.llc", "llc 1\n#run true\n")
        before = self.files()
        text = self.cli("-E", EX/"bell.llq", EX/"parity-v2.llc", EX/"host-v2.llc", bad).stdout
        for fragment in ("-- Bad.llc", "import LLVQM\n", "LLVQM.emitEntry bell",
                         "measureAll #v[a, b]", "LLVQM.LLC.compile", "while !(k == 0) do",
                         'entry parity (input Nat "n")', "divisor != 0", "host divisible n k"):
            self.assertIn(fragment, text)
        self.assertNotIn("#run ", text)
        self.assertNotIn("_llvqmControlType", text)
        failure = self.cli("-fsyntax-only", bad, error="type mismatch")
        self.assertNotIn("llcTerm", failure.stderr)
        self.assertEqual(self.files(), before)
        self.write("Syntax.llq", "llq 1\ndef bad : Bool := )\n")
        result = self.cli("-E", bad, "Syntax.llq", error="Syntax.llq:2:")
        self.assertEqual(result.stdout, "")

    def test_expansion_uses_imported_scoped_notation(self):
        lib = self.write("Tokens.llq", """llq 1
namespace Words
scoped notation "◇" => (pure true : Circuit Bool)
end Words
""")
        user = self.write("Use.llq", "llq 1\nimport Tokens\nopen scoped Words\n#run ◇\n")
        other = self.write("Other.llq", "llq 1\nimport Tokens\nopen Words\n#run ◇\n")
        before = self.files()
        text = self.cli("-E", user, other, lib).stdout
        self.assertEqual(text.count("LLVQM.emitEntry (◇)"), 2)
        self.assertEqual(text.count("scoped notation"), 1)
        self.cli("-fsyntax-only", user, other, lib)
        self.assertEqual(self.files(), before)
        self.write(user, "llq 1\nimport Tokens\n#run ◇\n")
        self.cli("-E", other, user, lib, error="Use.llq:3:")

    def test_malformed_import_ranges_in_source_and_helper(self):
        helper = self.write("Helper.lean", "import )\n")
        src = self.write("Bad.llq", "llq 1\nimport )\n")
        before = self.files()
        for mode in ("-E", "-fsyntax-only"):
            result = self.cli(mode, src, helper, error="invalid import header")
            self.assertIn("Helper.lean:1:7:", result.stderr)
            self.assertEqual(result.stdout, "")
            issues = self.sarif(mode, src, helper)
            self.assertEqual({self.span(i["locations"][0]) for i in issues},
                             {(helper, 1, 7, 1, 9), (src, 2, 7, 2, 9)})
            self.assertTrue(all(i["ruleId"] == "llvqm.import" for i in issues))
        self.assertEqual(self.files(), before)

    def test_all_dialects_in_dependency_order(self):
        libs, clients = [], []
        for header in ("llc 1", "llq 1", "llc 2", "llq 2"):
            name = "Ops" + header.replace(" ", "")
            ext = "." + header[:3]
            definition = ("def flipBit (x : Bool) : Circuit Bool := pure (!x)" if header.endswith("1")
                          else "control def flipBit (x : Bool) : Bool := do\n  return !x")
            libs.append(self.write(name+ext, f"{header}\nnamespace {name}\n{definition}\nend {name}\n"))
            use = ("#run flipBit true" if header.endswith("1") else
                   'control def via (b : Bool) : Bool := do\n  return flipBit b\n#run via (input Bool "b")')
            clients.append(self.write("Main"+name+ext, f"{header}\nimport {name}\nopen {name}\n{use}\n"))
        before = self.files()
        for paths in (libs, [*clients, *libs]):
            self.assertEqual(self.cli("-fsyntax-only", *paths).stdout, "")
        self.assertEqual(self.files(), before)
        self.write(clients[-1], "llq 2\nimport Opsllq2\n#run Opsllq2.flipBit 3\n")
        before = self.files()
        self.cli("-fsyntax-only", clients[-1], libs[-1], error="expected Bool")
        self.assertEqual(self.files(), before)

    def test_imports_and_no_stale_outputs(self):
        src = EX/"qlink"
        self.cli("-fsyntax-only", src/"host/Hit.llq", src/"host/Decide.lean")
        self.cli("-c", src/"Prepare.llq")
        self.cli("qar", "rcs", "libprep.aq", "Prepare.oq")
        before = self.files()
        self.cli("-fsyntax-only", src/"Bell.llq", "-I.")
        self.cli("-fsyntax-only", src/"Bell.llq", "-L.", "-lprep")
        self.assertEqual(self.files(), before)
        self.write("Prepare.llq", "llq 1\ndef unrelated := 1\n")
        self.cli("-fsyntax-only", src/"Bell.llq", "Prepare.llq", "-I.", error="prepare")
        self.write("A.llq", "llq 1\nimport B\n")
        self.write("B.llq", "llq 1\nimport A\n")
        cycle, = self.sarif("-fsyntax-only", "A.llq", "B.llq")
        self.assertEqual({self.span(p) for p in cycle["locations"]+cycle["relatedLocations"]},
                         {("A.llq", 2, 8, 2, 9), ("B.llq", 2, 8, 2, 9)})
        self.write("A.llq", "llq 1\nimport Missing\n")
        issue, = self.sarif("-E", "A.llq")
        self.assertEqual(self.span(issue["locations"][0]), ("A.llq", 2, 8, 2, 15))

    def test_no_selection_or_command_execution(self):
        for dialect in ("llc", "llq"):
            name = self.write("Reject."+dialect, dialect+' 1\n#run (LLVQM.Circuit.fail "cannot select" : Circuit Bool)\n')
            self.cli("-fsyntax-only", name)
            self.cli("run", name, error="cannot select")
        source = self.write("Library.llq", """llq 1
#eval IO.FS.writeFile "ran-eval" "unexpected"
set_option pp.all false in
#eval! IO.FS.writeFile "ran-local" "unexpected"
run_cmd IO.FS.writeFile "ran-command" "unexpected"
opaque constantBit : Bool := true
syntax "coin" : term
macro_rules | `(coin) => `((pure constantBit : Circuit Bool))
#run coin
""")
        before = self.files()
        self.cli("-E", source)
        self.cli("-fsyntax-only", source)
        self.cli("-###", "-fsyntax-only", "Missing.llq")
        self.cli("-fsyntax-only", "-save-temps", source, error="do not produce")
        self.assertEqual(self.files(), before)

    def test_unmarked_object_cannot_blame_consumer(self):
        lib = self.write("Operations.llq", """llq 1
def pairGate : Circuit Bool := do
  let a ← qubit
  applyGate .cx [a]
  measure a
""")
        user = self.write("Use.llq", "llq 1\nimport Operations\n#run pairGate\n-- unrelated consumer line\n")
        self.cli("-c", lib)
        issue, = self.sarif("run", user, "-I.")
        self.assertNotIn("locations", issue)
        self.assertIn("-g", issue["message"]["text"])
        self.cli("-c", lib, "-g")
        issue, = self.sarif("run", user, "-I.")
        self.assertEqual(self.span(issue["locations"][0]), (lib, 4, 3, 4, 20))

    def test_entry_selection_and_all_independent_errors(self):
        defaults = self.write("Double.llq", "llq 1\ndef one : Circuit Unit := pure ()\n#run one\n#run one\n")
        self.cli("-fsyntax-only", defaults, error="multiple entry points")
        self.cli("-fsyntax-only", defaults, "--entry", "one")
        self.write("Bad.llc", "llc 2\ncontrol def unused : Bool := do\n  return 2\n")
        self.write("Depends.llc", "llc 2\nimport Bad\n#run unused\n")
        errors = self.sarif("-fsyntax-only", "Depends.llc", defaults, "Bad.llc")
        self.assertEqual({self.span(e["locations"][0])[:2] for e in errors},
                         {("Bad.llc", 3), ("Double.llq", 4)})
        self.write("Bad.llc", "  llc 3\n")
        before = self.files()
        errors = self.sarif("-fsyntax-only", "Depends.llc", defaults, "Bad.llc", "Absent.llq")
        self.assertEqual({e["locations"][0]["physicalLocation"]["artifactLocation"]["uri"] for e in errors},
                         {"Bad.llc", "Double.llq", "Absent.llq"})
        header = next(e for e in errors if e["ruleId"] == "llvqm.header")
        self.assertEqual(self.span(header["locations"][0]), ("Bad.llc", 1, 1, 1, 8))
        self.assertEqual(self.files(), before)

    def test_control_namespace_resolution(self):
        root = "control def flag : Bool := do\n  return false\n"
        library = "namespace A\ncontrol def flag : Bool := do\n  return true\n"
        use = "control def top : Bool := do\n  let x ← flag\n  return x\n"
        src = self.write("Scope.llc", "llc 2\n" + root + library + "namespace B\n" + use +
                         "end B\nend A\n#run A.B.top\n")
        self.cli("-fsyntax-only", src)
        self.cli("-c", src)
        for name in (src, "Scope.oq"):
            self.assertEqual(self.cli("run", name).stdout, "1\n")
        self.write(src, "llc 2\n" + library + "end A\nopen A\n" + use + "#run top\n")
        self.assertEqual(self.cli("run", src).stdout, "1\n")
        self.write(src, "llc 2\n" + root + library + "end A\nopen A\n" + use + "#run top\n")
        for action in ("run", "-fsyntax-only", "-c"):
            self.cli(action, src, error="ambiguous control declaration 'flag'")

    def test_dotted_local_never_uses_a_global(self):
        header = ("llc 2\ndef n : Nat := 5\ndef same (k : Nat) := k\n"
                  "control def six (n : Nat) : Bool := do\n")
        end = '#run six (input Nat "n")\n'
        for body in ("  return n.succ == 6\n", "  let x ← host same n.succ\n  return x == 6\n"):
            src = self.write("Dot.llc", header + body + end)
            self.cli("run", src, "--inputs", '{"n":"7"}', error="unknown field 'succ'")
            self.cli("-fsyntax-only", src, error="unknown field 'succ'")
        self.write(src, header + "  return n + 1 == 6\n" + end)
        self.assertEqual(self.cli("run", src, "--inputs", '{"n":"7"}').stdout, "0\n")

    def test_control_type_error_ranges(self):
        header = "llc 2\n\ndef earlier (x : Nat) := x\n\n"
        src = self.write("TypeError.llc", header +
                         "control def bad (x : Float) : Bool := do\n  return false\n#run bad 1\n")
        issue = self.sarif("-fsyntax-only", src)[0]
        self.assertEqual(self.span(issue["locations"][0])[1:], (5, 22, 5, 27))
        self.write(src, header + 'def table := [1, 2]\ncontrol def bad : Bool := do\n'
                   '  let y := table\n  return false\n#run bad\n')
        issue = self.sarif("-fsyntax-only", src)[0]
        self.assertEqual(self.span(issue["locations"][0])[1:], (7, 12, 7, 17))

    def test_control_gate_and_counter_diagnostics(self):
        for op, reason in [('applyGate .rz [q] ["pi/3x"]', "invalid or undeclared angle"),
                           ("cx q q", "repeated operand")]:
            src = self.write("BadGate.llq", "llq 2\n\ncontrol def bad : Bool := do\n  let q ← qubit\n"
                             f"  {op}\n  let r ← measure q\n  return r\n#run bad\n")
            for action in ("verify", "-fsyntax-only"):
                result = self.cli(action, src, error=reason)
                self.assertIn("BadGate.llq:5:3:", result.stderr)
        src = self.write("BadNat.llq", """llq 2
control def count (n : Nat) : Bool := do
  let q ← qubit
  let mut x := n
  x := x + 1
  gate .h q
  let m ← measure q
  return x == 1 && m
#run count (input Nat "n")
""")
        values = '{"n":"18446744073709551615"}'
        for args in (["run", src, "--jit", "--inputs", values],
                     ["export", src, "--to", "qir", "--inputs", values],
                     ["qjit", src, "--request", values]):
            issue, = self.sarif(*args)
            self.assertEqual(self.span(issue["locations"][0])[1:], (5, 3, 5, 13))
            self.assertIn("cannot prove Nat", issue["message"]["text"])

    def test_long_control_blocks(self):
        gates = "  gate .x q\n" * 301
        src = self.write("Many.llq", "llq 2\ncontrol def many : Bool := do\n  let q ← qubit\n" +
                         gates + "  let m ← measure q\n  return m\n#run many\n")
        self.cli("-fsyntax-only", src)
        self.cli("-c", src)
        self.assertEqual(self.cli("run", "Many.oq", "--samples", ".25").stdout, "1\n")
        for n, body in [(300, "  x := x + 1\n" * 300),
                        (150, "".join(f"  if x == {i} then x := x + 1\n" for i in range(150)))]:
            src = self.write("Long.llc", "llc 2\ncontrol def long (start : Nat) : Bool := do\n"
                             "  let mut x := start\n" + body +
                             f'  return x == {n}\n#run long (input Nat "v")\n')
            self.cli("compile", src, "-o", "long.llcir")
            self.assertEqual(self.cli("run", "long.llcir", "--inputs", '{"v":"0"}').stdout, "1\n")

    def test_control_layouts_and_repeated_definition(self):
        src = self.write("Shapes.llc", """llc 2
abbrev Size := Nat
def two : Size := 2
control def empty : Unit := do
  return ()
control def «判定» (ok : Bool) : Option (Bool × Vector Bool two) := do
  return some (ok, #v[true, false])
#run «判定» true
""")
        self.cli("-fsyntax-only", src)
        self.write(src, (self.root/src).read_text()+"control def empty : Unit := do\n  return ()\n")
        result = self.cli("-fsyntax-only", src, error="duplicate control definition")
        self.assertNotIn("_llvqmControlType", result.stderr)

    def test_unbounded_control_and_hosts(self):
        loop = self.write("Loop.llc", """llc 2
control def forever : Bool := do
  repeat
    continue
#run forever
""")
        host = self.write("Trace.llq", """llq 2
def consume (n : Nat) : Bool :=
  dbg_trace "host invoked"
  n != 0

def number : Nat :=
  dbg_trace "static term evaluated"
  3

control def capture (n : Nat) : Bool := do
  let x ← host consume n
  return x

#run capture number
""")
        before = self.files()
        cmd = [CLI, "-fsyntax-only", loop, host, EX/"first-hit-v2.llq", EX/"host-v2.llc"]
        p = subprocess.run(cmd, text=True, capture_output=True, env=self.env, cwd=self.root, timeout=90)
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertNotIn("host invoked", p.stdout+p.stderr)
        self.assertNotIn("static term evaluated", p.stdout+p.stderr)
        self.assertEqual(self.files(), before)
        # Inspect the compiler's raw streams too. Suppressing a trace on the
        # way to the terminal must not make an accidental evaluation pass.
        from llvqm.inspection import inspect
        run, messages = subprocess.run, []
        def record(*args, **kwargs):
            result = run(*args, **kwargs, timeout=90)
            messages.extend((result.stdout, result.stderr))
            return result
        with patch("llvqm.inspection.subprocess.run", record):
            inspect([self.root/host])
        self.assertNotIn("host invoked", "".join(messages))
        self.assertNotIn("static term evaluated", "".join(messages))

    def test_whole_file_types(self):
        for dialect, body, fragment in [
            ("llc 1", "#run (pure 1 : Circuit Nat)", "Readout Nat"),
            ("llq 1", "#run true", "SourceEntry Bool"),
            ("llq 1", "#circuit (pure () : Circuit Unit) with { maxBranches := true }", "Nat"),
            ("llc 1", "def hidden := qubit", "LLC 1"),
            ("llc 2", "control def hidden : Bool := do\n  return 4", "expected Bool"),
            ("llq 2", "control def hidden : Bool := do\n  let k ← host Nat.succ true\n  return false", "host"),
            ("llc 2", "control def hidden : Bool := do\n  let q ← qubit\n  return true", "LLC 2"),
            ("llq 2", "control def bad : Nat := do\n  return 1\n#run bad", "bit encoding"),
        ]:
            with self.subTest(body=body):
                src = self.write("Bad."+dialect[:3], dialect+"\n"+body+"\n")
                before = self.files()
                self.cli("-fsyntax-only", src, error=fragment)
                self.assertEqual(self.files(), before)

    def test_sarif_preserves_driver_error_after_warnings(self):
        results = self.sarif("-S", "-Wall", "-Wextra", EX/"warnings.llq", EX/"levels.llq",
                             "-o", "out.llqir", status=2)
        self.assertIn("warning", [r["level"] for r in results])
        error, = [r for r in results if r["level"] == "error"]
        self.assertIn("multiple outputs", error["message"]["text"])
        self.assertFalse((self.root/"out.llqir").exists())

    def test_invalid_diagnostic_flags(self):
        for flag, reason in (("-fdiagnostics-color=other", "color"),
                             ("-fdiagnostics-format=other", "format"),
                             ("-Wnope", "unknown warning"), ("-Werror=nope", "unknown warning")):
            with self.subTest(flag=flag):
                self.assertEqual(self.cli("-S", EX/"bell.llq", flag, error=reason).returncode, 2)

    def test_unicode_color_and_range(self):
        src = self.write("日本 語.llc", "llc 2\ncontrol def «判定» : Bool := do\n  /- 日本語 -/ return 10\n#run «判定»\n")
        args = ["-fsyntax-only", src]
        before = self.files()
        plain = self.cli(*args, "-fdiagnostics-color=never", error="expected Bool").stderr
        color = self.cli(*args, "-fdiagnostics-color=always", error="expected Bool").stderr
        self.assertIn("\x1b[", color)
        self.assertEqual(re.sub(r"\x1b\[[0-9;]+m", "", color), plain)
        self.assertEqual(plain, self.cli(*args, error="expected Bool").stderr)
        col = "  /- 日本語 -/ return 10".index("return")+1
        self.assertIn(f"{src}:3:{col}:", plain)
        self.assertIn(f"range [3:{col}, 3:{col+9})", plain)
        issue, = self.sarif(*args)
        self.assertEqual(self.span(issue["locations"][0]), (src, 3, col, 3, col+9))
        actual, = self.sarif("run", src)
        self.assertEqual(actual["locations"], issue["locations"])
        self.assertEqual(self.files(), before)
        p = subprocess.run([CLI, *args, "-fdiagnostics-format=sarif-file"], cwd=self.root,
                           text=True, capture_output=True, env=self.env)
        self.assertEqual((p.returncode, p.stderr), (1, ""))
        self.assertEqual(json.loads((self.root/(src+".sarif")).read_text())["runs"][0]["results"], [issue])

    def test_lean_error_on_control_source(self):
        src = self.write("BadName.llq", "llq 2\ncontrol def checkIt : Bool := do\n  return missing\n#run checkIt\n")
        for command in ("-fsyntax-only", "run"):
            issue, = self.sarif(command, src)
            self.assertEqual(self.span(issue["locations"][0]), (src, 3, 10, 3, 17))
            self.assertIn("missing", issue["message"]["text"])
            self.assertNotIn("driver.lean", issue["message"]["text"])
        self.write(src, "llq 2\ncontrol def one (n : Nat) : Bool := do\n  return n == 1\n#run one true\n")
        for command in ("-fsyntax-only", "run"):
            issue, = self.sarif(command, src)
            self.assertEqual(self.span(issue["locations"][0]), (src, 4, 1, 4, 14))
            self.assertIn("expected Nat", issue["message"]["text"])

    def test_144_entries_and_argument_locations(self):
        src = self.write("Plain.llq", "llq 1\ndef plain : Circuit Unit := pure ()\n#circuit plain\n")
        for mode in ("run", "-fsyntax-only"):
            args = [mode, src, "--entry", "plain"]
            result = self.cli(*args, error="#run plain")
            self.assertIn("#circuit plain with", result.stderr)
            self.assertNotIn("#llvqm_entry", result.stderr)
            issue, = self.sarif(*args)
            self.assertEqual(self.span(issue["locations"][0]), (src, 3, 10, 3, 15))
            self.assertIn("#run plain", issue["message"]["text"])
            args = [mode, EX/"family.llq", "--entry", "loadV1"]
            result = self.cli(*args, error="--entry: error:")
            self.assertIn("measured request", result.stderr)
            self.assertIn("coherent request", result.stderr)
            self.assertNotIn("emitEntry", result.stderr)
            issue, = self.sarif(*args)
            self.assertEqual(self.span(issue["locations"][0]), ("llvqm:argument/--entry", 1, 1, 1, 7))
        bad = "loadV1.coherent (request 2 #v[true,false]) with outputConfig 2"
        self.cli("run", EX/"family.llq", "--entry", bad, error="Omit registers")
        # Register widths are value-dependent and belong to specialization.
        self.cli("-fsyntax-only", EX/"family.llq", "--entry", bad)

    def test_multiline_selection(self):
        cases = [
            ("run", "(do\n  let a ← qubit\n  applyGate .cx [a]\n  measure a : Circuit Bool)", (3, 3, 3, 20)),
            ("-fsyntax-only", "(pure true : Circuit Bool) with {\n maxBranches := true\n}", (2, 17, 2, 21)),
            ("-march=forte", "(do\n  let a ← qubit\n  let b ← qubit\n  let flag ← measure a\n"
             "  gate .x b\n  let out ← measure b\n  return (flag,out) : Circuit (Bool × Bool))", (5, 3, 5, 12)),
        ]
        for cmd, entry, region in cases:
            issue, = self.sarif(cmd, EX/"bell.llq", "--entry", entry)
            self.assertEqual(self.span(issue["locations"][0]), ("llvqm:argument/--entry", *region))

    def test_multiline_gate_and_inline_comment(self):
        src = self.write("Spans.llq", """llq 1
def spans : Circuit (Bool × Bool) := do
  let a ← qubit
  let b ← qubit
  gate .h /- 日本語 -/ a -- trailing comment
  applyGate .cx
    [a,
     b]
  let x ← measure a
  let y ← measure b
  return (x, y)
set_option pp.all false in
#run spans
""")
        self.assertIn("LLVQM.emitEntry spans", self.cli("-E", src).stdout)
        self.cli("-fsyntax-only", src)
        self.cli("-g", "-S", src)
        sites = json.loads((self.root/"Spans.llqir.debug.json").read_bytes())["locations"]
        self.assertEqual([(p["line"], p["column"], p["endLine"], p["endColumn"]) for p in sites],
                         [(5, 3, 5, 22), (6, 3, 8, 8), (9, 11, 9, 20), (10, 11, 10, 20)])

    def test_153_after_expansion_and_optimization(self):
        src = self.write("tof.llq", """llq 1

def tof : Circuit (Bool × Bool) := do
  let a ← qubit
  let b ← qubit
  let c ← qubit
  applyGate .ccx [a, b, c]
  let x ← measure c
  gate .h a
  let y ← measure a
  return (x, y)

#run tof
""")
        for args in (["build", src, "--target", "forte", "--budget", "2", "--json"],
                     ["-march=forte", "-O3", src], ["-S", "--stage", "device", "-march=forte", src]):
            with self.subTest(args=args):
                result = self.cli(*args, error="tof.llq:9:3: error:")
                self.assertIn("gate .h a", result.stderr)
                self.assertIn("range [9:3, 9:12)", result.stderr)
                self.assertNotIn("instruction 16", result.stderr)
                issue, = self.sarif(*args)
                self.assertEqual(issue["ruleId"], "mid-measure")
                self.assertEqual(self.span(issue["locations"][0]), (src, 9, 3, 9, 12))
                self.assertEqual(issue["properties"]["instruction"], 2)
                if args[0] == "build":
                    diag, = json.loads(result.stdout)["diagnostics"]
                    self.assertEqual((diag["line"], diag["block"], diag["instruction"]), (9, 0, 2))
        self.assertFalse((self.root/"a.json").exists())
        self.assertFalse((self.root/"tof.device.json").exists())

    def test_contributors_candidates_and_fallback(self):
        template = """llq 1

def feedback : Circuit (Bool × Bool) := do
  let a ← qubit
  let b ← qubit
  let flag ← measure a
  {}
  let out ← measure b
  return (flag, out)

#run feedback
"""
        for name, op, expected in [
            ("Merged", 'applyGate .rz [b] ["pi/4"]\n  applyGate .rz [b] ["pi/4"]',
             [("primary", 7), ("contributor", 8)]),
            ("Choice", "if flag then\n    gate .h b\n  else\n    gate .h b",
             [("candidate", 8), ("candidate", 10)]),
        ]:
            src = self.write(name+".llq", template.format(op))
            self.cli("-O2", "-S", "-g", src)
            saved = name+".llqir"
            self.assertNotIn("origins", (self.root/saved).read_text())
            for file in (src, saved):
                args = ["-O2", "-march=forte", file]
                plain = self.cli(*args, error="terminal readout").stderr
                issue, = self.sarif(*args)
                locations = issue.get("locations", [])+issue["relatedLocations"]
                actual = [(p["properties"]["role"], self.span(p)[1]) for p in locations]
                self.assertEqual(actual, expected)
                for role, line in expected:
                    self.assertIn(f"{src}:{line}:", plain)
                    if role != "primary":
                        self.assertIn(role, plain)
        ir = flow(2, [block([instruction("measure", 0), instruction("h", 1),
                             instruction("measure", 1, slot=1)], [0, 1])], 2)
        self.write("Unknown.llqir", json.dumps(ir))
        args = ["-march=forte", "Unknown.llqir"]
        self.cli(*args, error="stage input, block 0, instruction 1")
        issue, = self.sarif(*args)
        self.assertNotIn("locations", issue)
        self.assertEqual([issue["properties"][k] for k in ("stage", "block", "instruction")], ["input", 0, 1])
        ir["blocks"][0]["ops"][:0] = [instruction("x", 0), instruction("x", 0)]
        self.write("Unknown.llqir", json.dumps(ir))
        self.cli(*args, "-O3", error="stage input, block 0, instruction 3")
        issue, = self.sarif(*args, "-O3")
        self.assertEqual([issue["properties"][k] for k in ("stage", "block", "instruction")], ["input", 0, 3])
        issue, = self.sarif("build", "Merged.llqir", "--target", "forte", "--budget", "1")
        self.assertEqual([self.span(loc)[1] for loc in issue["locations"]+issue["relatedLocations"]], [7, 8])

    def test_warnings_and_success(self):
        self.assertEqual(self.sarif("-fsyntax-only", EX/"bell.llq", status=0), [])
        results = self.sarif("-S", "-O3", "-Wextra", EX/"warnings.llq", "-o", "-", status=0)
        self.assertTrue(all(r["level"] == "warning" for r in results))
        issue, = [r for r in results if r["ruleId"] == "-Winverse-pair"]
        self.assertEqual(self.span(issue["locations"][0])[1:3], (8, 3))
