"""Exercise Make's interpretation of the dependency rules, including a cold build."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
import unittest

from llvqm.core import ROOT

CLI = ROOT/"bin/llvqm"
EX = ROOT/"examples/qlink"


class Project(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        for name in ("Bell.llq", "Prepare.llq", "Makefile"):
            shutil.copyfile(EX/name, self.root/name)
        self.env = dict(os.environ, LLVQM=str(CLI))

    def command(self, *args, error=None, cwd=None):
        p = subprocess.run(args, cwd=cwd or self.root, env=self.env, text=True, capture_output=True)
        if error is not None:
            self.assertNotEqual(p.returncode, 0, args)
            self.assertIn(error, p.stderr)
            self.assertFalse(p.stdout)
            return p.stderr
        self.assertEqual(p.returncode, 0, p.stderr)
        return p.stdout


class Dependencies(Project):
    def setUp(self):
        super().setUp()
        self.env["LLVM_BIN"] = str(self.root)

    def test_output_aliases_preserve_inputs(self):
        for name, flags in [("Prepare.llq", ["-c", "Prepare.llq", "-MD", "-MF"]),
                            ("Bell.llqir", ["-S", "--stage", "checked", "Bell.llqir", "-o"])]:
            with self.subTest(name=name):
                original, alias = self.root/name, self.root/name.upper()
                if name.endswith(".llqir"):
                    shutil.copyfile(ROOT/"examples/first-hit-v2.llqir", original)
                if not alias.exists():
                    os.link(original, alias)
                before = original.read_bytes()
                self.command(CLI, *flags, alias, error="overwrite")
                self.assertEqual(original.read_bytes(), before)
                self.assertTrue(original.samefile(alias))
        self.assertFalse((self.root/"Prepare.oq").exists())

    def test_headers_only(self):
        (self.root/"Prepare.llq").write_text('llq 1\nrun_cmd IO.FS.writeFile "ran" "oops"\n')
        (self.root/"Bell.llq").write_text('llq 1\n/- import Wrong -/\nimport Prepare\n#run missing\n')
        expected = "Prepare.oq: Prepare.llq\nBell.oq: Bell.llq Prepare.oq\n"
        self.assertEqual(self.command(CLI, "-M", "Bell.llq", "Prepare.llq"), expected)
        self.assertFalse(list(self.root.glob("*.oq")))
        self.assertFalse((self.root/"ran").exists())
        self.assertFalse((self.root/"a.out").exists())
        self.assertIn("Bell.llq", self.command(CLI, "-M", "Bell.llq", error="Prepare"))
        (self.root/"Prepare.oq").write_bytes(b"stale")
        self.assertEqual(self.command(CLI, "-MM", "-I.", "Bell.llq", "Prepare.llq"), expected)
        self.assertEqual(self.command(CLI, "-M", "-MFbuild/all.d", "Prepare.llq", "Bell.llq"), "")
        (self.root/"Prepare.llq").write_text("llq 1\nimport Bell\n")
        self.command(CLI, "-M", "Bell.llq", "Prepare.llq", "-MF", "build/all.d", error="cyclic import")
        self.assertEqual((self.root/"build/all.d").read_text(), expected)
        self.command(CLI, "-M", "Bell.llq", "Bell.llq", error="duplicate input module")

    def test_make_targets(self):
        for char in "=;|":
            name = "test" + char + "file.llq"
            (self.root/name).write_text("llq 1\n")
            self.command(CLI, "-M", name, "-MF", "test.d", error="invalid Make path")
            self.assertFalse((self.root/"test.d").exists())
        self.assertEqual(self.command(CLI, "-M", "Prepare.llq", "-MT", "$(out)/P.oq", "-MQ", "x #$"),
                         "$(out)/P.oq x\\ \\#$$: Prepare.llq\n")
        self.command(CLI, "-M", "Prepare.llq", "-MF", "Prepare.llq", error="overwrite")
        self.command(CLI, "-MF", "bad.d", "Bell.llq", error="require")
        self.command(CLI, "-MD", "-M", "Prepare.llq", error="not allowed")
        self.command(CLI, "-M", "-MT", "all", "Bell.llq", "Prepare.llq", error="single")
        for out, dep in [("new.oq", "new.oq/file.d"), ("new/out.oq", "new")]:
            self.command(CLI, "-c", "Prepare.llq", "-o", out, "-MD", "-MF", dep, error="overwrite")
            self.assertFalse((self.root/out).exists())
            self.assertFalse((self.root/dep).exists())
        name = "my #$ file.llq"
        (self.root/name).write_text("llq 1\n")
        self.command(CLI, "-M", "-o", "special.d", name)
        self.assertEqual((self.root/"special.d").read_text(),
                         "my\\ \\#$$\\ file.oq: my\\ \\#$$\\ file.llq\n")
        if shutil.which("make"):
            self.command("make", "-f", "special.d", "my #$ file.oq")

    def test_literal_inputs_after_double_dash(self):
        shutil.copyfile(ROOT/"examples/first-hit-v2.llqir", self.root/"-in.llqir")
        self.command(CLI, "-S", "--stage", "checked", "-o", "out.llqir", "--", "-in.llqir")
        self.assertTrue((self.root/"out.llqir").is_file())

    def test_nested_and_external(self):
        (self.root/"Lib").mkdir()
        (self.root/"Lib/Base.llq").write_text("llq 1\ndef flag := true\n")
        (self.root/"Middle.llq").write_text("llq 1\nimport Lib.Base\n")
        (self.root/"Top.llq").write_text("llq 1\nimport Middle\n")
        scan = self.command(CLI, "-M", "Top.llq", "Middle.llq", "Lib/Base.llq", "--root", ".")
        self.assertEqual(scan, "Lib/Base.oq: Lib/Base.llq\nMiddle.oq: Middle.llq Lib/Base.oq\n"
                               "Top.oq: Top.llq Middle.oq\n")
        self.command(CLI, "-c", "--root", ".", "Lib/Base.llq", "-o", "Lib/Base.oq")
        self.command(CLI, "-c", "Middle.llq", "-I.", "-MD", "-MP")
        self.assertEqual((self.root/"Middle.d").read_text(), "Middle.oq: Middle.llq Lib/Base.oq\nLib/Base.oq:\n")
        self.assertEqual(self.command(CLI, "-M", "-I.", "Top.llq"), "Top.oq: Top.llq Middle.oq Lib/Base.oq\n")
        self.command(CLI, "-c", "Top.llq", "-I.", "-MD", "-o", "obj/Top.oq")
        self.assertEqual((self.root/"obj/Top.d").read_text(), "obj/Top.oq: Top.llq Middle.oq Lib/Base.oq\n")
        self.assertEqual(self.command(CLI, "-M", "-I..", "../Top.llq", cwd=self.root/"obj"),
                         "Top.oq: ../Top.llq ../Middle.oq ../Lib/Base.oq\n")

    def test_external_lean_artifacts(self):
        self.env["ELAN_TOOLCHAIN"] = (ROOT/"lean-toolchain").read_text().strip()
        (self.root/"Split.lean").write_text("module\npublic def splitFlag := true\n")
        self.command("lean", "-o", "Split.olean", "Split.lean")
        (self.root/"Use.llq").write_text("llq 1\nimport Split\n#run (pure splitFlag : Circuit Bool)\n")
        expected = "Use.oq: Use.llq Split.olean Split.olean.server Split.olean.private Split.ir.sig Split.ir\n"
        self.assertEqual(self.command(CLI, "-M", "-I.", "Use.llq"), expected)
        self.command(CLI, "-c", "-MMD", "-I.", "Use.llq")
        self.assertEqual((self.root/"Use.d").read_text(), expected)
        self.env["LEAN_PATH"] = str(self.root)
        self.assertEqual(self.command(CLI, "-MM", "Use.llq"), "Use.oq: Use.llq\n")
        self.assertIn("Split.olean", self.command(CLI, "-M", "Use.llq"))

    def test_objects_and_ir(self):
        self.command(CLI, "-c", "-MMD", "Bell.llq", "Prepare.llq")
        self.assertEqual((self.root/"Prepare.d").read_text(), "Prepare.oq: Prepare.llq\n")
        self.assertEqual((self.root/"Bell.d").read_text(), "Bell.oq: Bell.llq Prepare.oq\n")
        self.command(CLI, "-S", "Prepare.llq", "Bell.llq", "-MD", "-o", "build/pair.llqir")
        self.assertEqual((self.root/"build/pair.d").read_text(), "build/pair.llqir: Bell.llq Prepare.llq\n")
        self.assertEqual(self.command(CLI, "-S", "-MD", "-I.", "Bell.oq", "--entry", "bell",
                                      "-MF-", "-MTchosen"), "chosen: Bell.oq Prepare.oq\n")
        self.command(CLI, "-MD", "-c", "Bell.llq", "-MF", "Bell.oq", error="overwrite")
        before = [(self.root/name).read_bytes() for name in ("Bell.oq", "Bell.d")]
        (self.root/"Bell.llq").write_text("llq 1\n#run missing\n")
        self.command(CLI, "-c", "-MD", "Bell.llq", error="missing")
        self.assertEqual(before, [(self.root/name).read_bytes() for name in ("Bell.oq", "Bell.d")])

    def test_failed_batch_keeps_all_previous_outputs(self):
        args = (CLI, "-c", "-MD", "-I.", "-save-temps", "Bell.llq", "Prepare.llq")
        self.command(*args)
        self.assertEqual((self.root/"Bell.d").read_text(), "Bell.oq: Bell.llq Prepare.oq\n")

        def snapshot():
            return {p.relative_to(self.root): (p.stat().st_mtime_ns, p.read_bytes())
                    for p in self.root.rglob("*") if p.is_file() and p.suffix != ".llq"}

        before = snapshot()
        with (self.root/"Prepare.llq").open("a") as stream:
            stream.write("\ndef revised := 42\n")
        bell = self.root/"Bell.llq"
        body = bell.read_text()
        bell.write_text(body + "\n#check missingName\n")
        self.command(*args, error="missingName")
        self.assertEqual(snapshot(), before)
        # A late conflict in the second snapshot must also keep the first.
        bell.write_text(body + "\ndef useRevised := revised\n")
        (self.root/"Bell.oq.temps/notes").write_text("keep")
        before = snapshot()
        self.command(*args, error="modified directory")
        self.assertEqual(snapshot(), before)
        self.command(*[a for a in args if a != "-save-temps"])
        self.command(CLI, "--check-abi", "Bell.oq", "-I.")
        self.assertNotEqual((self.root/"Prepare.oq").read_bytes(), before[Path("Prepare.oq")][1])

    def test_depfile_cannot_replace_resolved_import(self):
        self.command(CLI, "-c", "Prepare.llq")
        original = (self.root/"Prepare.oq").read_bytes()
        for flags, output in [(["-c"], "Bell.oq"), (["-S"], "Bell.llqir"), ([], "app")]:
            with self.subTest(output=output):
                (self.root/output).write_text("previous")
                self.command(CLI, *flags, "-MD", "-MF", "Prepare.oq", "-I.", "Bell.llq",
                             "-o", output, error="overwrite")
                self.assertEqual((self.root/"Prepare.oq").read_bytes(), original)
                self.assertEqual((self.root/output).read_text(), "previous")


class Native(Project):
    @unittest.skipUnless(shutil.which("make"), "requires Make")
    def test_parallel_incremental(self):
        def build(expected):
            log = self.command("make", "-j2")
            built = [line.split(" -o ")[-1] for line in log.splitlines() if " -c " in line]
            self.assertEqual(built, expected, log)
            self.assertEqual(self.command("./a.out", "--samples", ".25,.75"), "11\n")

        build(["Prepare.oq", "Bell.oq"])
        first = (self.root/"a.out").stat().st_mtime_ns
        build([])
        self.assertEqual(first, (self.root/"a.out").stat().st_mtime_ns)
        for name, expected in (("Bell", ["Bell.oq"]), ("Prepare", ["Prepare.oq", "Bell.oq"])):
            time.sleep(1.05)  # Older Make versions compare timestamps to the second.
            with (self.root/(name+".llq")).open("a") as f:
                f.write("\n-- source changed\n")
            build(expected)
        build([])

    def test_executable_dependencies(self):
        self.command(CLI, "-MD", "Bell.llq", "Prepare.llq", "-o", "app")
        self.assertEqual((self.root/"app.d").read_text(), "app: Bell.llq Prepare.llq\n")
        self.command(CLI, "-S", "Bell.llq", "Prepare.llq")
        self.command(CLI, "Bell.llqir", "-MD", "-MF", "link.d", "-o", "ir-app")
        self.assertEqual((self.root/"link.d").read_text(), "ir-app: Bell.llqir\n")
        self.assertEqual(self.command("./ir-app", "--samples", ".75,.25"), "00\n")
