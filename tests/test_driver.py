"""GCC-style compiler diagnostics and retained intermediate files."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
from threading import Event
import unittest
from unittest.mock import patch

from llvqm import load, qir
from llvqm.core import ROOT, Error, invoke_parallel
from llvqm.metrics import metrics

CLI, LINK, EX = ROOT/"bin/llvqm", ROOT/"bin/qlink", ROOT/"examples"


class Project(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.env = os.environ.copy()

    def cli(self, *args, tool=CLI, error=None):
        p = subprocess.run([tool, *args], cwd=self.root, capture_output=True, text=True, env=self.env)
        if error:
            self.assertNotEqual(p.returncode, 0, args)
            self.assertIn(error, p.stderr)
            self.assertNotIn("Traceback", p.stderr)
        else:
            self.assertEqual(p.returncode, 0, p.stderr)
        return p


class Driver(Project):
    def test_parallel_compiler_reports_errors_in_input_order(self):
        done = Event()

        def compile_one(args, text, env):
            if args == ["first"]:
                self.assertTrue(done.wait(10))
            else:
                done.set()
            raise Error(args[0])

        with patch("llvqm.core._run", side_effect=compile_one), patch("llvqm.driver.report") as report:
            with self.assertRaisesRegex(Error, "first"):
                invoke_parallel([(["first"], ""), (["second"], "")])
            self.assertEqual([c.args for c in report.call_args_list], [("first",), ("second",)])

    def test_preview_never_compiles(self):
        # A dry run may parse imports, but neither Lean code nor build tools may run.
        src = (EX/"bell.llq").read_text()
        (self.root/"a b.llq").write_text(src + '\nrun_cmd IO.FS.writeFile "ran" "oops"\n')
        for name in ["lean", "clang", "llvm-link", "opt"]:
            path = self.root/name
            path.write_text("#!/bin/sh\ntouch called\nexit 1\n")
            path.chmod(0o755)
        self.env.update(PATH=str(self.root)+os.pathsep+self.env["PATH"], LLVM_BIN=str(self.root))
        before = set(self.root.iterdir())
        p = self.cli("-###", "-O3", "-MD", "-save-temps", "a b.llq", "-o", "build/my app")
        self.assertFalse(p.stdout)
        for text in ("dry run", "'a b.llq'", "lean --stdin", "qlink -O3", "clang", "llvm-link",
                     "-passes=verify", "program.s", "'build/my app.temps'", "'build/my app.d'"):
            self.assertIn(text, p.stderr)
        plan = self.cli("-###", "-S", "-save-temps", "--stage", "qir", "a b.llq", "-o", "-")
        self.assertIn("a b.qir.temps", plan.stderr)
        self.assertNotIn("clang", plan.stderr)
        self.assertNotIn("llvm-link", plan.stderr)
        self.cli("-###", "-M", "-MF", "build/rules.d", "a b.llq")
        self.assertEqual(before, set(self.root.iterdir()))

    def test_preview_order(self):
        src = EX/"qlink"
        p = self.cli("-###", "-c", src/"Bell.llq", src/"Prepare.llq", "-save-temps")
        self.assertLess(p.stderr.index("write Prepare.oq"), p.stderr.index("write Bell.oq"))
        self.assertNotIn("llvm-link", p.stderr)
        self.cli("-###", "-c", src/"Bell.llq", src/"Prepare.llq", "-o", "bad.oq", error="multiple")
        self.assertFalse(list(self.root.iterdir()))

    def test_verbose_and_stop(self):
        self.env["LLVM_BIN"] = str(self.root)
        self.assertIn("leanprover/lean4", self.cli("-v").stderr)
        src = EX/"levels.llq"
        p = self.cli("-v", "-save-temps", "-S", "-O3", src, "-o", "-")
        self.assertEqual(metrics(json.loads(p.stdout))["gates"], 2)
        self.assertIn("lean --stdin", p.stderr)
        self.assertIn("group-wires", p.stderr)
        self.assertNotIn("clang", p.stderr)
        folder = self.root/"levels.llqir.temps"
        self.assertEqual((folder/"optimized.llqir").read_text(), p.stdout)
        self.assertEqual(metrics(load(folder/"checked.llqir"))["gates"], 7)
        self.assertFalse((folder/"lowered.llqir").exists())
        self.assertEqual(self.cli("-v", "-M", src).stdout, f"levels.oq: {src}\n")

    def test_objects_and_preservation(self):
        src = EX/"qlink"
        self.cli("-c", "-save-temps", src/"Bell.llq", src/"Prepare.llq")
        for name in ("Bell", "Prepare"):
            sources = self.root/(name+".oq.temps")/"sources"
            self.assertEqual([p.stem for p in sources.glob("*.lean")], [name])
            self.assertIn("import LLVQM", (sources/(name+".lean")).read_text())
            self.assertEqual(json.loads((sources/(name+".abi.json")).read_text())["module"], [name])
        args = ["-save-temps=cwd", "-S", "Bell.oq", "--entry", "bell", "-I.", "-o", "build/x.llqir"]
        self.cli(*args)
        out = self.root/"build/x.llqir"
        folder = self.root/"x.llqir.temps"
        self.assertEqual(load(out), load(folder/"optimized.llqir"))
        self.cli(*args)  # An unmodified, generated directory is reusable.
        before = out.read_bytes()
        (folder/"notes").write_text("keep")
        self.cli(*args, error="modified directory")
        self.assertEqual((folder/"notes").read_text(), "keep")
        self.assertEqual(out.read_bytes(), before)


class Native(Project):
    def test_bell_source_order_and_split_link(self):
        bell, prep = (EX/"qlink"/name for name in ("Bell.llq", "Prepare.llq"))
        self.cli(bell, prep, "-o", "main-first")
        self.cli(prep, bell, "-o", "lib-first")
        self.cli("-c", bell, prep)
        self.cli("Bell.oq", "Prepare.oq", "--entry", "bell", "-o", "split", tool=LINK)
        for tool in ("main-first", "lib-first", "split"):
            for samples, bits in [(".25,.75", "11"), (".75,.25", "00")]:
                with self.subTest(tool=tool, samples=samples):
                    self.assertEqual(self.cli("--samples", samples, tool=self.root/tool).stdout, bits+"\n")

    def test_native_snapshots(self):
        p = self.cli("-v", "-save-temps=obj", "-MD", "-O3", EX/"levels.llq", "-o", "build/app")
        self.assertFalse(p.stdout)
        self.assertIn("llvm-link", p.stderr)
        self.assertIn("write build/app", p.stderr)
        folder = self.root/"build/app.temps"
        for name in ("host.c", "host.bc", "part0.qir", "part0.bc", "linked.ll", "linked.bc", "program.s"):
            self.assertTrue((folder/name).stat().st_size)
        self.assertEqual(metrics(load(folder/"optimized.llqir"))["gates"], 2)
        self.assertEqual((self.root/"build/app.d").read_text(), f"build/app: {EX/'levels.llq'}\n")
        qir.llvm_run([qir.llvm("clang"), "-O2", folder/"linked.bc", "-lm", "-o", self.root/"again"])
        for name in ("build/app", "again"):
            self.assertEqual(self.cli("--samples", ".25", tool=self.root/name).stdout, "1\n")

    def test_multi_source_and_qlink(self):
        src = EX/"qlink"
        self.cli("-save-temps", src/"Bell.llq", src/"Prepare.llq")
        saved = self.root/"a.out.temps"
        self.assertEqual(sorted(p.name for p in (saved/"objects").glob("*.oq")), ["Bell.oq", "Prepare.oq"])
        self.cli("-c", src/"Read.llq")
        args = [saved/"objects/Prepare.oq", "Read.oq", "--stage", "prep", "--entry", "outputPair",
                "-save-temps", "-o", "pair"]
        self.assertIn("part1.bc", self.cli("-###", *args, tool=LINK).stderr)
        self.assertFalse((self.root/"pair.temps").exists())
        self.cli(*args, tool=LINK)
        for i in range(2):
            for suffix in ("checked.llqir", "optimized.llqir", "lowered.llqir", "qir", "bc"):
                self.assertTrue((self.root/"pair.temps"/f"part{i}.{suffix}").is_file())
        self.assertEqual(self.cli("--samples", ".25,.75", tool="./pair").stdout, "11\n")
