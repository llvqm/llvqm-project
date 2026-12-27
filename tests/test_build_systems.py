"""Response files and real builds with independent compiler jobs."""
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
from types import SimpleNamespace
import unittest

from llvqm.core import Error, ROOT
from llvqm.deps import Dependencies, quote
from llvqm.executable import read_index
from llvqm.response import expand
from test_driver import EX, LINK, Project


EXAMPLE = EX/"qlink"
QAR = ROOT/"bin/qar"


class Response(Project):
    def test_text_and_nesting(self):
        inner = self.root/"inner #1.rsp"
        outer = self.root/"first.rsp"
        args = ["", "two words", "日本語", "it's plain", r"C:\test\foo", "$HOME", "*", "#",
                "--entry", 'f (input Nat "long name")', "-###"]
        inner.write_text(shlex.join(args), encoding="utf-8-sig")
        other = self.root/"alias.rsp"
        other.symlink_to(inner)
        outer.write_text(shlex.join(["-O1", "@"+str(inner), "-O2", "@"+str(other)]) + "\r\n")
        self.assertEqual(expand(["-I.", "@"+str(outer), "@@literal", "last"]),
                         ["-I.", "-O1", *args, "-O2", *args, "@literal", "last"])

    def test_same_arguments_for_preview_and_execution(self):
        for src in ("Prepare.llq", "Read.llq"):
            shutil.copyfile(EXAMPLE/src, self.root/src)
        (self.root/"dir").mkdir()
        (self.root/"args #1.rsp").write_text('Prepare.llq Read.llq\n--entry "readPair prepare"')
        out = "space with # and 'quote'.llqir"
        # Resolve nested files from the build directory, as for direct inputs.
        (self.root/"dir/options.rsp").write_text(shlex.join(["-O1", "@args #1.rsp", "-o", out]))
        (self.root/"preview.rsp").write_text("-### -S")
        flags = ["-S", "-O1", "Prepare.llq", "Read.llq", "--entry", "readPair prepare", "-o", out, "-O3"]
        preview = self.cli("@preview.rsp", "@dir/options.rsp", "-O3")
        self.assertEqual(preview.stderr, self.cli("-###", *flags).stderr)
        self.assertFalse((self.root/out).exists())
        actual = self.cli("-v", "-S", "@dir/options.rsp", "-O3")
        self.assertEqual(shlex.split(actual.stderr.splitlines()[1]), ["llvqm", "-v", *flags])
        data = (self.root/out).read_bytes()
        self.cli(*flags)
        self.assertEqual(data, (self.root/out).read_bytes())

    def test_libraries_and_depfile(self):
        shutil.copyfile(EXAMPLE/"Prepare.llq", self.root/"Prepare.llq")
        (self.root/"compile.rsp").write_text("-c -MD -MF obj.d Prepare.llq")
        self.cli("@compile.rsp")
        self.assertEqual((self.root/"obj.d").read_text(), "Prepare.oq: Prepare.llq\n")
        (self.root/"lib.rsp").write_text(r"rcs my\ library.aq Prepare.oq")
        self.cli("@lib.rsp", tool=QAR)
        self.assertEqual(self.cli("t", "my library.aq", tool=QAR).stdout, "Prepare.oq\n")
        (self.root/"link.rsp").write_text("--check-abi Prepare.oq")
        self.assertEqual(self.cli("@link.rsp", tool=LINK).stdout,
                         self.cli("--check-abi", "Prepare.oq", tool=LINK).stdout)

    def test_bad_input_before_invocation(self):
        out = self.root/"app"
        out.write_text("untouched")
        (self.root/"first").write_text("@second")
        (self.root/"second").write_text("@again")
        (self.root/"again").symlink_to("first")
        p = self.cli("-o", "app", "@first", error="cyclic response")
        self.assertIn("first -> second -> again", p.stderr)
        for contents, reason in [(b'--entry "oops', "closing quotation"), (b"\0", "NUL"), (b"\xff", "UTF-8")]:
            (self.root/"bad").write_bytes(contents)
            self.cli("-o", "app", "@bad", error=reason)
        p = self.cli("-###", "-fdiagnostics-format=sarif-stderr", "@missing", error="cannot read response")
        self.assertIn("missing", json.loads(p.stderr)["runs"][0]["results"][0]["message"]["text"])
        self.assertEqual(out.read_text(), "untouched")

    def test_missing_tools_and_libraries(self):
        self.env["LLVM_BIN"] = str(self.root/"empty installation")
        p = self.cli("-S", "--stage", "llvm", EX/"levels.llq", error="LLVM tool clang not found")
        self.assertIn(self.env["LLVM_BIN"], p.stderr)
        self.assertIn("LLVM_BIN", p.stderr)
        p = self.cli("-M", EXAMPLE/"Bell.llq", "-Lmy libs", "-lmissing", error="libmissing.aq")
        self.assertIn("my libs", p.stderr)
        self.assertIn("-L", p.stderr)
        if sys.platform == "darwin":
            path = self.root/"missing sdk"
            p = self.cli("--lean-sdk", path, EX/"parity-v2.llcir", error="Lean headers")
            self.assertIn(str(path.resolve()), p.stderr)
            self.assertIn("toolchain", p.stderr)

    def test_extra_link_inputs(self):
        src, stage, cost, dep = [self.root/name for name in ("Read.oq", "entry.oq", "profile data", "app.d")]
        opt = SimpleNamespace(inputs=[src], stage_files=[stage], cost=SimpleNamespace(paths=[cost]),
                              march=None, compile_only=False, emit_ir=False, debug_info=False, save_temps=False,
                              optimization=SimpleNamespace(reporting=False, requested=False),
                              include=[], depmode="-MD", MP=False, MF=dep, targets=[])
        deps = Dependencies(opt)
        with deps.stage([Path("app")]):
            pass
        self.assertEqual(dep.read_text(), f"app: {quote(src)} {quote(stage)} {quote(cost)}\n")
        for name in (stage, cost):
            opt.MF = name
            with self.assertRaisesRegex(Error, "overwrite"):
                Dependencies(opt).check_outputs([Path("app")])


@unittest.skipUnless(shutil.which("ninja"), "requires Ninja")
class Native(Project):
    def test_ninja(self):
        self.build(cmake=False)

    @unittest.skipUnless(shutil.which("cmake"), "requires CMake")
    def test_cmake(self):
        # In-source generation would overwrite a handwritten build file.
        for name in ("CMakeLists.txt", "build.ninja"):
            shutil.copyfile(EXAMPLE/name, self.root/name)
        p = subprocess.run(["cmake", "-G", "Ninja", "-S", ".", "-B", "."],
                           cwd=self.root, env=self.env, text=True, capture_output=True)
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("separate build directory", p.stderr)
        self.assertEqual((self.root/"build.ninja").read_bytes(), (EXAMPLE/"build.ninja").read_bytes())
        self.build(cmake=True)

    def build(self, *, cmake):
        self.env["PATH"] = str(ROOT/"bin") + os.pathsep + self.env["PATH"]
        src = self.root/"source tree"
        src.mkdir()
        for name in ("Prepare.llq", "Read.llq", "Bell.llq", "graph.py", "members.txt", "link.rsp",
                     "CMakeLists.txt", "build.ninja"):
            shutil.copyfile(EXAMPLE/name, src/name)

        def run(*argv):
            p = subprocess.run(argv, env=self.env, cwd=self.root, capture_output=True, text=True, timeout=180)
            self.assertEqual(p.returncode, 0, (argv, p.stdout, p.stderr))
            return p.stdout

        def configure(folder, build_dir):
            if cmake:
                run("cmake", "-G", "Ninja", "-S", folder, "-B", build_dir)
                return build_dir, ["cmake", "--build", build_dir, "-j3"]
            return folder/".lake/ninja", ["ninja", "-C", folder, "-j3"]

        out, command = configure(src, self.root/"build tree")
        files = {"Prepare.oq", "Bell.oq", "Read.oq", "libpair.aq", "bell", "read"}
        times = {}

        def build(expected, bits="10"):
            log = run(*command)
            now = {name: (out/name).stat().st_mtime_ns for name in files}
            self.assertEqual({name for name in files if now[name] != times.get(name)}, expected, log)
            times.update(now)
            self.assertFalse(list(out.glob("*.rsp")))
            self.assertEqual(run(out/"bell", "--samples", ".25,.75"), bits+"\n")
            self.assertEqual(run(out/"read", "--samples", ".25,.75"), "00\n")

        build(files, "11")
        build(set(), "11")
        bell = src/"Bell.llq"
        bell.write_text(bell.read_text() + "\ndef revision := 1\n")
        build({"Bell.oq", "bell"}, "11")
        prep = src/"Prepare.llq"
        prep.write_text(prep.read_text().replace("cx a b", "cx a b\n  gate .x b"))
        build({"Prepare.oq", "Bell.oq", "libpair.aq", "bell"})

        body = bell.read_text()
        old = (out/"Bell.oq").read_bytes()
        # Bell must see the new version of Read on the very first parallel
        # build after the import is added. The old depfile has no such edge.
        read = src/"Read.llq"
        read.write_text(read.read_text() + "\ndef readRevision := 42\n")
        bell.write_text(body.replace("import Prepare", "import Prepare\nimport Read") +
                        "\ndef fromRead := readRevision\n")
        build({"Read.oq", "read", "libpair.aq", "Bell.oq", "bell"})
        self.assertNotEqual((out/"Bell.oq").read_bytes(), old)
        bell.write_text(body)
        build({"Bell.oq", "bell"})
        self.assertEqual((out/"Bell.oq").read_bytes(), old)
        # A change to Read no longer recompiles Bell after removing the import.
        read.write_text(read.read_text() + "\ndef newValue := 1\n")
        build({"Read.oq", "read", "libpair.aq", "bell"})
        (src/"members.txt").write_text("Prepare.oq\n")
        build({"libpair.aq", "bell"})
        self.assertEqual(run(QAR, "t", out/"libpair.aq"), "Prepare.oq\n")
        indices = {name: read_index(out/name) for name in ("bell", "read")}
        (src/"link.rsp").write_text("-O1 -fhost-lto\n")
        build({"bell", "read"})
        for name, index in indices.items():
            self.assertFalse(index["optimization"]["hostLto"])
            index["optimization"]["hostLto"] = True
            self.assertEqual(read_index(out/name), index)
        build(set())

        copy = self.root/"clean sources"
        shutil.copytree(src, copy, ignore=shutil.ignore_patterns(".lake"))
        other, cmd = configure(copy, self.root/"clean build")
        run(*cmd)
        for name in files - {"bell", "read"}:
            self.assertEqual((out/name).read_bytes(), (other/name).read_bytes(), name)
        self.assertEqual(run(other/"bell", "--samples", ".25,.75"), "10\n")
        self.assertEqual(run(other/"read", "--samples", ".25,.75"), "00\n")
