"""Public version 1 and 2 standalone linking. Run only our trusted test programs."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from unittest.mock import patch

from llvqm import executable, host_aot, qlink, standalone
from llvqm.core import Error, ROOT
from llvqm.debug_info import read_info, sidecar
from test_driver import EX, LINK, Project

QAR = ROOT/"bin/qar"


class Native(Project):
    def isolated(self, name, *args, stdin="", error=0):
        with tempfile.TemporaryDirectory() as tmp:
            app = Path(tmp)/"app"
            shutil.copy2(self.root/name, app)
            self.assertEqual(list(app.parent.iterdir()), [app])
            p = subprocess.run([app, *args], cwd=tmp, text=True, input=stdin, capture_output=True,
                               env={"PATH": "", "HOME": tmp}, timeout=40)
            self.assertEqual(p.returncode, error, p.stderr)
            return p

    def test_static_callback_sites(self):
        (self.root/"Repeat.llq").write_text("""llq 2
def invert (b : Bool) := !b
control def sample (a : Qubit) : Bool := do
  let bit ← measure a
  let flipped ← host invert bit
  return flipped
control def go : Bool := do
  let q ← qubit
  let mut result := false
  qfor static _ in [:0] do
    let b ← sample q
    let c ← host invert b
  qfor static _ in [:3] do
    gate .x q
    let v ← sample q
    let w ← host invert v
    result := w
  return result
#run go
""")
        self.cli("-c", "Repeat.llq")
        (self.root/"Repeat.llq").unlink()
        info = json.loads(self.cli("inspect", "Repeat.oq").stdout)
        self.assertEqual(info["hosts"], ["go → sample → invert", "go → invert"]*3)
        self.assertEqual(len(info["hostReferences"]), 6)
        self.cli("Repeat.oq", "-o", "app", tool=LINK)
        self.assertEqual(self.isolated("app", "--samples", ".25,.75,.25").stdout, "1\n")

    def test_scoped_loops_from_object(self):
        src = EX/"qrepeat-v2.llq"
        expected = self.cli("-S", src, "-o", "-").stdout
        self.cli("-c", src, "-o", "Retry.oq")
        linked = self.cli("-v", "-S", "Retry.oq", "-o", "-")
        self.assertIn("selected compiled entry", linked.stderr)
        self.assertEqual(linked.stdout, expected)
        self.cli("Retry.oq", "-o", "retry", tool=LINK)
        args = ["--inputs", '{"rounds":"1"}', "--samples", ".25,.75,.25,.25,.25"]
        self.assertEqual(self.isolated("retry", *args).stdout, "1\n")

    def test_angle_binding_across_helpers_and_callbacks(self):
        (self.root/"Turn.llq").write_text("""llq 2
def same (b : Bool) := b
control def halfTurn (q : Qubit) : Unit := do
  qparam theta
  applyGate .ry [q] ["theta/2"]
  return ()
control def go : Bool := do
  qparam theta
  let q ← qubit
  qfor static _ in [:2] do
    let u ← halfTurn q
  let b ← measure q
  let r ← host same b
  return r
#run go
""")
        self.cli("-c", "Turn.llq")
        (self.root/"Turn.llq").unlink()
        self.cli("Turn.oq", "-o", "app", error="theta")
        for level, angle, result in [("-O0", "0", "0\n"), ("-O3", "pi/3", "1\n")]:
            args = ["Turn.oq", "--bind", "theta="+angle, level]
            self.assertEqual(self.cli("run", *args, "--samples", ".2").stdout, result)
            self.cli(*args, "-o", "app", tool=LINK)
            self.assertEqual(self.isolated("app", "--samples", ".2").stdout, result)

    def test_seeded_batch_and_help(self):
        args = ["--inputs", '{"want":true}', "--seed", "0", "--shots", "6"]
        for kind, path in (("portable", EX/"first-hit-v2.llqir"), ("host", EX/"qlink/host/Hit.llq")):
            with self.subTest(kind=kind):
                sources = [path]
                run = ["run", path]
                if kind == "host":
                    self.cli("-c", path.parent/"Decide.lean")
                    sources.append("Decide.oq")
                    run.append("-I.")
                self.cli(*sources, "-o", kind, tool=LINK)
                for flag in ("--help", "-h"):
                    help_text = self.isolated(kind, flag).stdout
                    for opt in ("--inputs", "--seed", "--shots", "--samples", "--session", "--trace-limit"):
                        self.assertIn(opt, help_text)
                simple = self.isolated(kind, *args).stdout
                self.assertEqual(len(simple.splitlines()), 6)
                self.assertEqual(simple, self.cli(*run, *args).stdout)
                trace = [*args, "--trace-limit", "20", "--json"]
                actual = [json.loads(x) for x in self.isolated(kind, *trace).stdout.splitlines()]
                self.assertEqual(actual, [json.loads(x) for x in self.cli(*run, *trace).stdout.splitlines()])
                self.assertEqual([r["shot"] for r in actual], list(range(6)))
                for flags in (["--shots", "0"], ["--shots", "-1"], ["--session", "--shots", "2"],
                              ["--samples", ".2", "--shots", "2"]):
                    self.assertFalse(self.isolated(kind, *flags, error=1).stdout)

    def test_public_feedback(self):
        for name in ("Decide.lean", "Hit.llq"):
            shutil.copyfile(EX/"qlink/host"/name, self.root/name)
        self.cli("-c", "-g", "Hit.llq", "Decide.lean")
        self.cli("rcs", "libdecisions.aq", "Decide.oq", tool=QAR)
        args = ["--inputs", '{"want":true}', "--samples", ".75,.25", "--trace-limit", "12"]
        expected = json.loads(self.cli("run", "Hit.llq", "-I.", *args).stdout)
        self.assertEqual((expected["bits"], expected["draws"], expected["steps"]), ([False], 2, 12))
        self.cli("Hit.llq", "Decide.lean", "-o", "direct")
        for name in ("Decide.lean", "Hit.llq"):
            (self.root/name).unlink()
        self.cli("Decide.oq", "Hit.oq", "-o", "split", tool=LINK)
        (self.root/"Decide.oq").unlink()
        cmd = ["Hit.oq", "-L.", "-ldecisions", "-save-temps", "-g", "-o", "archived"]
        preview = self.cli("-###", *cmd, tool=LINK).stderr
        self.assertIn("leanc", preview)
        self.assertNotIn("llvm-link", preview)
        self.assertFalse((self.root/"archived.temps").exists())
        log = self.cli("-v", *cmd, tool=LINK).stderr
        self.assertIn("selected compiled entry", log)
        self.assertIn("HostMain.c", log)
        self.assertNotIn("lean --stdin", log)
        self.assertNotIn(host_aot.MINIMAL_INIT, log)
        index = json.loads((self.root/"archived.temps/index.json").read_bytes())
        self.assertEqual(index["staticInstructions"], 7)
        self.assertEqual(index["entry"], "firstHit")
        self.assertNotIn(str(self.root), json.dumps(index))
        self.assertNotIn("Hit.llq", json.dumps(index))
        self.assertEqual(index["hosts"], [dict(module=["Decide"], name="decideHit", out="v6")])
        self.assertEqual(index["optimization"], dict(level="-O0", tune="generic", lto=False, hostLto=False))
        for name in ("direct", "split", "archived"):
            with self.subTest(name=name):
                self.assertEqual(executable.read_index(self.root/name), index)
                self.assertEqual(json.loads(self.isolated(name, *args).stdout), expected)
        debug = read_info(self.root/"archived")
        self.assertEqual([p["line"] for p in debug["locations"]], [7, 8, 9, 10, 11, 12, 12])
        self.assertEqual(debug["locations"][-1]["block"], 3)  # sparse label
        p = self.isolated("archived", *args, "--session", stdin="2\n1\n1\n1\n2\n1\n1\n1\n2\n")
        rows = [json.loads(x) for x in p.stdout.splitlines()]
        self.assertEqual([r["steps"] for r in rows], [2, 3, 4, 5, 7, 8, 9, 10, 12])
        self.assertEqual(rows[-1], expected)
        self.assertEqual([e["index"] for e in expected["events"] if e["kind"] == "host"], [4, 9])
        self.assertEqual([e["index"] for e in expected["events"] if e["kind"] == "measure"], [2, 7])
        self.assertEqual(json.loads(self.isolated("archived", *args, "--max-steps", "4",
                                                  error=3).stderr)["steps"], 4)
        if sys.platform == "darwin":
            libs = subprocess.check_output(["otool", "-L", self.root/"archived"], text=True)
            self.assertTrue(all(s.strip().startswith(("/usr/lib/", "/System/Library/"))
                                for s in libs.splitlines()[1:]))
        elif sys.platform == "linux":
            libs = subprocess.check_output(["ldd", self.root/"archived"], text=True)
            self.assertNotRegex(libs.lower(), "not found|lib(lean|python|llvqm)")

    def test_host_selection_and_initializers(self):
        n = 2**100 + 3
        (self.root/"Shared.lean").write_text(f'initialize IO.eprintln "init Shared"\n'
                                           f'@[noinline] def huge (n : Nat) := n == {n}\n')
        for name, invert in [("Same", ""), ("Other", "!")]:
            (self.root/(name+".lean")).write_text(
                f'import Shared\nnamespace {name}\n@[noinline] def classify (n : Nat) : Bool := {invert}huge n\n'
                f'end {name}\n')
        (self.root/"Answers.llc").write_text("""llc 2
import Same
import Other
namespace Answers
control def compare (n : Nat) : Bool × Bool := do
  let a ← host Same.classify n
  let b ← host Other.classify n
  return (a, b)
control def just (b : Bool) : Bool := do
  return b
#run just false
end Answers
""")
        sources = ["Answers.llc", "Same.lean", "Other.lean", "Shared.lean"]
        self.cli("-c", *sources)
        for name in sources:
            (self.root/name).unlink()
        inputs = ["Answers.oq", "Same.oq", "Other.oq", "Shared.oq"]
        log = self.cli("-v", *inputs, "--entry", 'Answers.compare (input Nat "n")', "-o", "both", tool=LINK).stderr
        self.assertNotIn("selected compiled entry", log)
        self.assertIn("lean --stdin", log)
        index = executable.read_index(self.root/"both")
        self.assertEqual(index["staticInstructions"], 3)
        self.assertEqual([h["name"] for h in index["hosts"]], ["Same.classify", "Other.classify"])
        for value, expected in [(n, [True, False]), (3, [False, True])]:
            p = self.isolated("both", "--inputs", json.dumps({"n": str(value)}), "--trace-limit", "3")
            self.assertEqual(p.stderr.splitlines(), ["init Shared"])
            result = json.loads(p.stdout)
            self.assertEqual(result["bits"], expected)
            self.assertEqual([e["out"] for e in result["events"] if e["kind"] == "host"],
                             [h["out"] for h in index["hosts"]])
        # Selecting a portable entry in the very same object must not
        # initialize or link the imported hosts, including Shared.
        self.cli(*inputs, "-save-temps", "-o", "just")
        self.assertEqual(json.loads((self.root/"just.temps/units.json").read_bytes()), [host_aot.RUNNER])
        p = self.isolated("just")
        self.assertEqual((p.stdout, p.stderr), ("0\n", ""))
        self.assertEqual(executable.read_index(self.root/"just")["hosts"], [])

    def test_classical_and_saved_ir(self):
        self.cli(EX/"host-v2.llc", "-o", "factor")
        for n, bit in [(25, "1"), (29, "0")]:
            self.assertEqual(self.isolated("factor", "--inputs", json.dumps({"n": str(n)})).stdout, bit+"\n")
        self.cli("-S", EX/"parity.llc", "-o", "parity.llcir")
        cases = [(self.root/"parity.llcir", [], 1, "1"), (EX/"parity-v2.llcir", ["--inputs", '{"n":"6"}'], 7, "0"),
                 (EX/"first-hit-v2.llqir", ["--inputs", '{"want":true}', "--samples", ".75,.25"], 7, "0")]
        for filename, args, size, bit in cases:
            with self.subTest(filename=filename):
                self.cli(filename, "-o", "app", tool=LINK)
                self.assertEqual(executable.read_index(self.root/"app")["staticInstructions"], size)
                self.assertEqual(self.isolated("app", *args).stdout, bit+"\n")

    def test_portable_runner_preserves_utf8_and_needs_no_lean_source(self):
        text = (EX/"parity-v2.llcir").read_text()
        src = self.root/"name.llcir"
        invalid = '判定⚛"??/\\'
        src.write_text(text.replace('"n"', json.dumps(invalid, ensure_ascii=False)))
        p = self.cli("-v", src, "-o", "app", tool=LINK, error="invalid local name")
        self.assertNotIn("qlink embed", p.stderr)
        self.assertFalse((self.root/"app").exists())
        name = "判定⚛" * 24
        src.write_text(text.replace('"n"', json.dumps(name, ensure_ascii=False)))
        args = ["--inputs", json.dumps({name: "7"})]
        cmd = [src, "-save-temps", "-o", "app"]
        for option in ("-###", "-v"):
            log = self.cli(option, *cmd, tool=LINK).stderr
            self.assertIn("qlink embed", log)
            self.assertNotIn("lean --stdin", log)
            if (Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) /
                    "lib/lean" / host_aot.MINIMAL_INIT).is_file():
                self.assertIn(host_aot.MINIMAL_INIT, log)
            if option == "-###":
                self.assertFalse((self.root/"app").exists())
        self.assertIn(b"llvqm_control_data", (self.root/"app.temps/unit0.c").read_bytes())
        self.assertEqual(self.isolated("app", *args).stdout, "1\n")
        lines = self.isolated("app", *args, "--session", stdin="1\n100\n").stdout.splitlines()
        self.assertEqual([json.loads(line)["status"] for line in lines], ["running", "returned"])
        self.assertEqual(json.loads(lines[-1])["bits"], [True])
        # SDKs built before the template was added retain the older Lean path.
        with patch.object(standalone, "PORTABLE", self.root/"absent"):
            qlink.link([src], self.root/"legacy")
        self.assertEqual(self.isolated("legacy", *args, "--session", stdin="1\n100\n").stdout.splitlines(),
                         lines)

    def test_portable_runner_binds_angles_and_checks_capacity_before_link(self):
        from test_control_feedback import gate, measure, single
        src = self.root/"rotation.llqir"
        graph = single(gate("ry", 0, angles=["theta"]), measure("b"), bits=["b"])
        graph["params"] = ["theta"]
        src.write_text(json.dumps(graph))
        args = [src, "--bind", "theta=pi", "-o", "app"]
        self.cli(*args, "--max-qubits", "1", tool=LINK)
        self.assertEqual(self.isolated("app", "--samples", ".75").stdout, "1\n")
        previous = (self.root/"app").stat().st_ino
        p = self.cli("-v", *args, "--max-qubits", "0", tool=LINK, error="capacity exceeded")
        self.assertNotIn("qlink embed", p.stderr)
        self.assertEqual((self.root/"app").stat().st_ino, previous)

    def test_private_callback_and_static_argument_in_library(self):
        n = (1 << 100) + 3
        (self.root/"Helper.llc").write_text("""llc 2
namespace Helper
private def same (x y : Nat) := x == y
control def matchesN (a b : Nat) : Bool := do
  let yes ← host same a b
  return yes
end Helper
""")
        (self.root/"Client.llc").write_text(f'llc 2\nimport Helper\n#run Helper.matchesN (input Nat "n") {n}\n')
        (self.root/"Spare.lean").write_text('initialize IO.eprintln "unreachable"\n')
        self.cli("-c", "-g", "Client.llc", "Spare.lean", "Helper.llc")
        self.cli("rcs", "libimpl.aq", "Helper.oq", tool=QAR)
        for file in ("Helper.llc", "Helper.oq", "Client.llc", "Spare.lean"):
            (self.root/file).unlink()
        self.cli("--passes", "x,merge-rz", "-g", "-save-temps", "Client.oq", "Spare.oq", "-L.", "-limpl",
                 "-o", "app", tool=LINK)
        index = executable.read_index(self.root/"app")
        self.assertEqual(index["entry"], "Helper.matchesN")
        self.assertEqual(index["optimization"]["passes"], ["x", "merge-rz"])
        self.assertIsNone(index["optimization"]["level"])
        units = json.loads((self.root/"app.temps/units.json").read_bytes())
        self.assertEqual(units, ["Helper", host_aot.RUNNER])
        for value, bit in [(n, "1"), (3, "0")]:
            p = self.isolated("app", "--inputs", json.dumps({"n": str(value)}))
            self.assertEqual((p.stdout, p.stderr), (bit+"\n", ""))

    def test_compiled_host_driver_matches_plain_lean(self):
        n = 2**120 + 5
        (self.root/"Helper.llc").write_text("""llc 2
namespace Demo
private def equal (x y : Nat) := x == y
control def «一致» (x y : Nat) : Bool := do
  let b ← host equal x y
  return b
end Demo
""")
        (self.root/"Client.llc").write_text(f"""llc 2
import Helper
control def compare (a b : Nat) (invert : Bool) : Bool := do
  let eq ← Demo.«一致» a b
  return eq ^^ invert
#run compare (input Nat "n") {n} true
""")
        sources = ["Helper.llc", "Client.llc"]
        self.cli("-c", *sources)
        for name in sources:
            (self.root/name).unlink()
        inputs = [self.root/"Client.oq", self.root/"Helper.oq"]
        log = self.cli("-v", *inputs, "-o", "fast", tool=LINK).stderr
        self.assertIn("HostMain.c", log)
        self.assertNotIn("lean --stdin", log)
        with patch.object(standalone, "HOST", self.root/"absent"):
            qlink.link(inputs, self.root/"reference")
        self.assertEqual(executable.read_index(self.root/"fast"), executable.read_index(self.root/"reference"))
        for x in (n, n+1):
            args = ["--inputs", json.dumps({"n": str(x)}), "--session", "--trace-limit", "20"]
            data = [self.isolated(name, *args, stdin="1\n100\n").stdout for name in ("fast", "reference")]
            self.assertEqual(data[0], data[1])
            self.assertEqual(json.loads(data[0].splitlines()[-1])["bits"], [x != n])

    def test_missing_target_code_is_atomic(self):
        src = self.root/"Decide.lean"
        shutil.copyfile(EX/"qlink/host/Decide.lean", src)
        subprocess.run(["lean", "-o", "Decide.olean", src.name], cwd=self.root,
                       env=dict(os.environ, ELAN_TOOLCHAIN=host_aot._toolchain()), check=True)
        shutil.copyfile(EX/"qlink/host/Hit.llq", self.root/"Hit.llq")
        self.cli("-c", "-I.", "Hit.llq")
        src.unlink()
        output = self.root/"keep"
        self.cli("-g", EX/"first-hit-v2.llqir", "-o", output)
        previous = output.read_bytes(), sidecar(output).read_bytes()
        p = self.cli("-g", "Hit.oq", "-I.", "-o", "keep", error="missing generated C")
        for text in ("firstHit", "decideHit", "Decide", "llvqm -c"):
            self.assertIn(text, p.stderr)
        with patch.object(host_aot, "ARCHIVE", self.root/"missing.a"):
            with self.assertRaisesRegex(Error, "missing LLVQM static library.*lake build LLVQM:static"):
                qlink.link([EX/"parity-v2.llcir"], output)
        if sys.platform == "darwin":
            other = "arm64" if executable.Target.select().cpu == "x86_64" else "x86_64"
            args = [EX/"parity-v2.llcir", "-arch", other, "-o", output]
            self.cli(*args, error="missing target Lean SDK")
            self.cli(*args, "--lean-sdk", "absent", error=f"missing {other} Lean headers")
            self.cli("-arch", other, "-c", EX/"parity-v2.llc", error="only to executable links")
        self.assertEqual((output.read_bytes(), sidecar(output).read_bytes()), previous)

    def test_read_index_without_execution_and_after_strip(self):
        self.cli("-g", EX/"levels.llq", "--entry", "levels", "-o", "app")
        app = self.root/"app"
        app.chmod(0o600)
        with patch("subprocess.Popen", side_effect=AssertionError("cannot run an offline file")):
            index = executable.read_index(app)
        self.assertEqual((index["entry"], index["staticInstructions"]), ("levels", 9))
        self.assertEqual(index["target"]["cpu"], executable.Target.select().cpu)
        if shutil.which("strip"):
            subprocess.run(["strip", "-S", app], check=True)
            self.assertEqual(executable.read_index(app), index)
        data = app.read_bytes()
        self.assertIn(executable.encode(index), data)
        # Bytes in a different part of the file are never an index.
        app.write_bytes(data + executable._MAGIC)
        self.assertEqual(executable.read_index(app), index)
        changed = data.replace(b'"levels"', b'"levelz"')
        self.assertNotEqual(hashlib.sha256(data).digest(), hashlib.sha256(changed).digest())
        app.write_bytes(changed)
        with self.assertRaisesRegex(Error, "checksum mismatch"):
            executable.read_index(app)
