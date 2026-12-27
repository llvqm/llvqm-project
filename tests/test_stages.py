"""Check -S snapshots against the normal optimizer, QIR exporter and native linker."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import llvqm as l
from llvqm import qir
from llvqm.core import ROOT, optimize_level
from llvqm.metrics import metrics

CLI, EX = ROOT/"bin/llvqm", ROOT/"examples"


class Project(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.env = os.environ.copy()

    def emit(self, *args, error=None):
        p = subprocess.run([CLI, "-S", *args], capture_output=True, cwd=self.root, env=self.env)
        if error:
            self.assertNotEqual(p.returncode, 0, args)
            self.assertIn(error, p.stderr.decode())
            self.assertNotIn(b"Traceback", p.stderr)
            self.assertEqual(p.stdout, b"")
        else:
            self.assertEqual(p.returncode, 0, p.stderr.decode())
        return p.stdout


class Stages(Project):
    def setUp(self):
        super().setUp()
        self.env["LLVM_BIN"] = str(self.root)  # Through QIR no LLVM tools are needed.

    def test_snapshots(self):
        src = (EX/"rotations.llq").read_text()
        (self.root/"A.llq").write_text(src + '\nrun_cmd IO.FS.withFile "runs" .append fun h => h.putStr "A"\n')
        self.emit("--stage=checked", "--stage", "bound", "A.llq", "-O2", "--bind", "theta=pi",
                  "--stage", "llqir", "--stage", "lowered", "--stage", "qir")
        self.assertEqual((self.root/"runs").read_text(), "A")
        original = l.load(EX/"rotations.llq")
        bound = l.kernel(original, "bind", bindings=[["theta", "pi"]])
        optimized = optimize_level(bound, 2)
        self.assertNotEqual(original, bound)
        self.assertNotEqual(bound, optimized)
        for suffix, ir in [("checked.llqir", original), ("bound.llqir", bound), ("llqir", optimized),
                           ("lowered.llqir", l.kernel(optimized, "lower"))]:
            self.assertEqual(l.load(self.root/("A." + suffix)), ir)
        self.assertEqual((self.root/"A.qir").read_bytes(), l.export(optimized, "qir"))
        self.assertEqual(l.run(l.load(self.root/"A.qir"), [.25])["bits"], [True])
        self.assertFalse((self.root/"a.out").exists())

    def test_dependency_owners(self):
        for src in ("Bell.llq", "Prepare.llq"):
            (self.root/src).write_bytes((EX/"qlink"/src).read_bytes())
        (self.root/"levels.llq").write_bytes((EX/"levels.llq").read_bytes())
        self.emit("--stage", "qir", "--stage", "checked", "Bell.llq", "levels.llq", "Prepare.llq", "-MD")
        for base, deps in [("Bell", "Bell.llq Prepare.llq"), ("levels", "levels.llq")]:
            for suffix in (".qir", ".checked.llqir"):
                path = self.root/(base + suffix)
                self.assertTrue(path.is_file())
                self.assertEqual((self.root/(path.name+".d")).read_text(), f"{path.name}: {deps}\n")
        self.assertFalse(list(self.root.glob("Prepare.*ir")))
        self.emit("--stage", "qir", "Bell.llq", "Prepare.llq", "-o", "out/bell.qir", "-MMD")
        self.assertEqual((self.root/"out/bell.d").read_text(), "out/bell.qir: Bell.llq Prepare.llq\n")
        self.assertEqual((self.root/"out/bell.qir").read_bytes(), (self.root/"Bell.qir").read_bytes())

    def test_saved_input_and_errors(self):
        saved = self.root/"input.llqir"
        self.emit(EX/"rotations.llq", "-o", saved)
        initial = saved.read_bytes()
        args = ["--stage", "optimized", saved, "--bind", "theta=pi", "-O2"]
        self.emit(*args)
        optimized = self.root/"input.optimized.llqir"
        self.assertEqual(self.emit(*args, "-o", "-"), optimized.read_bytes())
        qir_data = self.emit("--stage", "qir", optimized, "-o", "-")
        self.assertEqual(qir_data, l.export(json.loads(optimized.read_bytes()), "qir"))
        self.emit(*args, "-o", saved, error="overwrite")
        self.emit(*args, "--stage", "llqir", error="duplicate")
        self.emit(*args, "--stage", "qir", "-o", "-", error="multiple outputs")
        self.emit("--stage", "all", "--stage", "qir", saved, error="--stage all")
        self.emit("--stage", "typo", saved, error="unknown -S --stage")
        self.emit("--stage", "qir", saved, "--entry", "bell", error="--entry")
        self.emit("--stage", "qir", saved, EX/"bell.llq", error="only input")
        self.emit("--stage", "checked", "--stage", "qir", saved, "-MD", error="theta")
        self.assertFalse((self.root/"input.checked.llqir").exists())
        self.assertFalse(list(self.root.glob("*.d")))
        self.assertEqual(saved.read_bytes(), initial)

    def test_late_failure_keeps_outputs(self):
        (self.root/"levels.ll").write_bytes(b"old")
        self.emit("--stage", "all", EX/"levels.llq", "-MD", error="LLVM tool clang not found")
        self.assertEqual((self.root/"levels.ll").read_bytes(), b"old")
        self.assertEqual(len(list(self.root.iterdir())), 1)


class Native(Project):
    def test_all(self):
        self.emit("--stage", "all", EX/"levels.llq", "-O3", "-MD", "-MF", "all.d")
        names = ["levels."+s for s in ("checked.llqir", "bound.llqir", "llqir", "lowered.llqir",
                                       "qir", "ll", "bc", "s")]
        self.assertEqual({p.name for p in self.root.iterdir()}, {*names, "all.d"})
        self.assertEqual((self.root/"all.d").read_text().splitlines(),
                         [f"{name}: {EX/'levels.llq'}" for name in names])
        for name, count in zip(names[:5], (7, 7, 2, 2, 2), strict=True):
            self.assertEqual(metrics(l.load(self.root/name))["gates"], count)
        self.assertIn("@llvqm_part_0", (self.root/"levels.ll").read_text())
        # LLVM can write either raw bitcode or a Darwin bitcode wrapper.
        magic = (b"BC\xc0\xde", b"\xde\xc0\x17\x0b")
        self.assertTrue((self.root/"levels.bc").read_bytes().startswith(magic))
        self.assertTrue(self.emit("--stage", "bitcode", "levels.llqir", "-o", "-").startswith(magic))
        self.emit("--stage", "llvm", "levels.llqir", "--max-qubits", "2", error="capacity exceeded")
        for name in names[5:]:
            with self.subTest(name=name):
                subprocess.run([qir.llvm("clang"), "-O2", name, "-lm", "-o", "app"], cwd=self.root, check=True)
                for sample, expected in [(".25", b"1\n"), (".75", b"0\n")]:
                    self.assertEqual(subprocess.check_output(["./app", "--samples", sample],
                                                             cwd=self.root), expected)
