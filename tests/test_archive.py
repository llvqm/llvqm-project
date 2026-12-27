"""Exercise qar and the same import resolver in scans, compilation and native links."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
import unittest
import zipfile

from llvqm.core import ROOT

CLI, QAR, LINK = (ROOT/"bin"/tool for tool in ("llvqm", "qar", "qlink"))
EX = ROOT/"examples/qlink"


def digest(data):
    return "sha256:" + hashlib.sha256(data).hexdigest()


class Project(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.build = Path(tmp.name).resolve()
        subprocess.run([CLI, "-c", EX/"Bell.llq", EX/"Prepare.llq", EX/"Read.llq"],
                       cwd=cls.build, check=True)
        subprocess.run([QAR, "rcs", "libpair.aq", "Read.oq", "Prepare.oq"], cwd=cls.build, check=True)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        (self.root/"lib").mkdir()
        self.pair = self.root/"lib/libpair.aq"
        shutil.copyfile(self.build/"libpair.aq", self.pair)
        shutil.copyfile(EX/"Bell.llq", self.root/"Bell.llq")
        (self.root/"Main.llq").write_text("llq 1\nimport Bell\n#run bell\n")

    def command(self, *args, error=None):
        p = subprocess.run(args, cwd=self.root, text=True, capture_output=True)
        if error is None:
            self.assertEqual(p.returncode, 0, p.stderr)
            return p.stdout
        self.assertNotEqual(p.returncode, 0)
        self.assertIn(error, p.stderr)
        self.assertNotIn("Traceback", p.stderr)
        return p.stderr


class Archives(Project):
    def test_transitive_members_in_one_header_walk(self):
        self.command(QAR, "rcs", self.pair, self.build/"Bell.oq")
        flags = ["-Llib", "-lpair"]
        self.command(CLI, "-c", "Main.llq", *flags)
        for tool, args, scan in [(LINK, ["--check-abi", "Main.oq"], "--abi-imports"),
                                 (CLI, ["-M", "Main.llq"], "--make-deps")]:
            with self.subTest(scan=scan):
                result = subprocess.run([tool, "-v", *args, *flags], cwd=self.root,
                                        capture_output=True, text=True, timeout=60)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stderr.count(f" {scan} "), 1, result.stderr)
                self.assertEqual(result.stderr.count(" import Bell from "), 1)
                self.assertEqual(result.stderr.count(" import Prepare from "), 1)
                self.assertNotIn(" import Read from ", result.stderr)
                self.assertNotIn("llvqm.member", result.stdout + result.stderr)
                if tool == LINK:
                    objects = json.loads(result.stdout)["objects"]
                    self.assertEqual({tuple(o["manifest"]["module"]) for o in objects},
                                     {("Main",), ("Bell",), ("Prepare",)})
                else:
                    self.assertEqual(result.stdout, "Main.oq: Main.llq lib/libpair.aq\n")

    def test_index_and_update(self):
        self.assertEqual(self.command(QAR, "t", self.pair), "Prepare.oq\nRead.oq\n")
        with zipfile.ZipFile(self.pair) as z:
            manifest = json.loads(z.read("manifest.json"))
            self.assertEqual(manifest["schema"], "llvqm.aq/1")
            for row in manifest["modules"]:
                name, = row["module"]
                data = (self.build/(name+".oq")).read_bytes()
                self.assertEqual(row["path"], f"objects/{name}.oq")
                self.assertEqual(z.read(row["path"]), data)
                self.assertEqual(row["digest"], digest(data))
        self.command(CLI, "qar", "rcs", "libcopy.aq", self.build/"Prepare.oq")
        self.command(QAR, "rcs", "libcopy.aq", self.build/"Read.oq")
        self.assertEqual((self.root/"libcopy.aq").read_bytes(), self.pair.read_bytes())
        shutil.copyfile(self.build/"Prepare.oq", self.root/"Wrong.oq")
        self.command(QAR, "rcs", "libcopy.aq", "Wrong.oq", error="ABI module name mismatch")
        self.assertEqual((self.root/"libcopy.aq").read_bytes(), self.pair.read_bytes())
        self.command(QAR, "rcs", self.pair, "Bell.llq", error=".oq")

    def test_split_and_bundled_dependencies(self):
        shutil.copyfile(self.build/"Bell.oq", self.root/"Bell.oq")
        self.command(QAR, "rcs", "lib/libbell.aq", "Bell.oq")
        self.assertEqual(self.command(QAR, "t", "lib/libbell.aq"), "Bell.oq\n")
        self.command(QAR, "rcs", "--bundle-deps", "libbad.aq", "Bell.oq", error="Prepare")
        self.assertFalse((self.root/"libbad.aq").exists())
        self.command(CLI, "-M", "Main.llq", "-Llib", "-lbell", error="Bell → Prepare")
        self.assertEqual(self.command(CLI, "-M", "-lbell", "Main.llq", "-Llib", "-l", "pair"),
                         "Main.oq: Main.llq lib/libbell.aq lib/libpair.aq\n")
        self.command(CLI, "-c", "-MMD", "-L", "lib", "-lpair", "Main.llq", "-lbell")
        self.assertEqual((self.root/"Main.d").read_text(), "Main.oq: Main.llq lib/libbell.aq lib/libpair.aq\n")
        self.command(QAR, "rcs", "--bundle-deps", "lib/liball.aq", "Bell.oq", "-I", self.build)
        self.assertEqual(self.command(QAR, "t", "lib/liball.aq"), "Bell.oq\nPrepare.oq\n")
        (self.root/"Bell.oq").unlink()
        report = json.loads(self.command(LINK, "--check-abi", "Main.oq", "-Llib", "-lall", "-lpair"))
        self.assertEqual(sorted(x["manifest"]["module"] for x in report["objects"]),
                         [["Bell"], ["Main"], ["Prepare"]])
        self.assertIn("lib/liball.aq!objects/Prepare.oq", str(report))
        self.command(CLI, "-S", "Main.llq", "-Llib", "-lall", "-o", "out.llqir")
        self.assertEqual(self.command(CLI, "run", "out.llqir", "--samples", ".25,.75"), "11\n")
        self.assertEqual(self.command(CLI, "run", "Main.llq", "-Llib", "-lall", "--samples", ".75,.25"), "00\n")

    def test_stage_outputs(self):
        shutil.copyfile(self.build/"Bell.oq", self.root/"Bell.oq")
        self.command(CLI, "-S", "--stage", "llqir", "--stage", "qir", "Main.llq", "Bell.oq",
                     "--entry", "bell", "-Llib", "-lpair", "-MD", "-MF", "pair.d")
        self.assertEqual((self.root/"pair.d").read_text().splitlines(),
                         [f"a.{ext}: Main.llq Bell.oq lib/libpair.aq" for ext in ("llqir", "qir")])
        for name in ("a.llqir", "a.qir"):
            self.assertEqual(self.command(CLI, "run", name, "--samples", ".25,.75"), "11\n")

    def test_lazy_integrity_and_search(self):
        with zipfile.ZipFile(self.pair) as original, zipfile.ZipFile(self.root/"libpair.aq", "w") as other:
            for name in original.namelist():
                other.writestr(name, b"damaged" if name.endswith("Read.oq") else original.read(name))
        self.command(CLI, "-c", "Bell.llq", "-lpair")
        (self.root/"Use.llq").write_text("llq 1\nimport Read\n#run outputPair\n")
        self.command(CLI, "-M", "Use.llq", "-L.", "-Llib", "-lpair", error="SHA-256 mismatch")
        self.assertEqual(self.command(CLI, "-M", "Use.llq", "-Llib", "-L.", "-lpair"),
                         "Use.oq: Use.llq lib/libpair.aq\n")
        self.command(CLI, "-S", "Bell.llq", "--entry", "outputPair", "-Llib", "-lpair", error="outputPair")
        self.command(CLI, "-M", "Bell.llq", "-lmissing", error="libmissing.aq")
        self.command(CLI, "-lpair", "--entry", "outputPair", error="imports")
        self.command(CLI, "run", "data.llqir", "-lpair", error="require .llq or .oq")
        self.command(CLI, "-M", "Bell.llq", "-Llib", "-lpair", "-MF", self.pair, error="overwrite")
        self.command(CLI, "-M", "Bell.llq", "-Llib", "-lpair", "-I", self.build, error="ambiguous module")
        shutil.copyfile(self.build/"Prepare.oq", self.root/"Prepare.olean")
        error = self.command(CLI, "-M", "Bell.llq", "-I.", "-lpair", error="ambiguous module")
        self.assertIn("libpair.aq!objects/Prepare.oq", error)
        self.assertIn("Prepare.olean", error)

    def test_external_lean_and_initializers(self):
        (self.root/"Flag.lean").write_text("def flag := true\n")
        env = dict(os.environ, ELAN_TOOLCHAIN=(ROOT/"lean-toolchain").read_text().strip())
        subprocess.run(["lean", "-o", "Flag.olean", "Flag.lean"], cwd=self.root, env=env, check=True)
        (self.root/"Extra.llq").write_text('llq 1\nimport Flag\ninitialize IO.FS.writeFile "loaded" "yes"\n'
                                         'def extraValue := flag\n')
        self.command(CLI, "-c", "Extra.llq", "-I.")
        self.command(QAR, "rcs", "--bundle-deps", self.pair, "Extra.oq")
        self.assertEqual(self.command(QAR, "t", self.pair), "Extra.oq\nPrepare.oq\nRead.oq\n")
        (self.root/"Extra.oq").unlink()
        self.command(CLI, "-S", "Bell.llq", "-Llib", "-lpair")
        (self.root/"Use.llq").write_text("llq 1\nimport Extra\nexample : extraValue = true := rfl\n")
        self.command(CLI, "-M", "Use.llq", "-Llib", "-lpair", error="Extra → Flag")
        self.assertEqual(self.command(CLI, "-M", "Use.llq", "-Llib", "-lpair", "-I."),
                         "Use.oq: Use.llq lib/libpair.aq Flag.olean\n")
        self.assertFalse((self.root/"loaded").exists())
        self.command(CLI, "-c", "Use.llq", "-Llib", "-lpair", "-I.")
        self.assertEqual((self.root/"loaded").read_text(), "yes")

    def test_duplicate_providers_and_abi(self):
        (self.root/"Read.llq").write_text("llq 1\ndef unrelated := 42\n")
        self.command(CLI, "-c", "Read.llq")
        self.command(QAR, "rcs", "lib/libother.aq", "Read.oq", self.build/"Prepare.oq")
        flags = ["-Llib", "-lpair", "-lother"]
        self.command(CLI, "-c", "Bell.llq", "-MD", *flags)
        self.assertEqual((self.root/"Bell.d").read_text(), "Bell.oq: Bell.llq lib/libpair.aq lib/libother.aq\n")
        self.command(LINK, "--check-abi", "Bell.oq", *flags)
        (self.root/"Prepare.llq").write_text((EX/"Prepare.llq").read_text().replace("gate .h", "gate .x"))
        self.command(CLI, "-c", "Prepare.llq")
        self.command(QAR, "rcs", "lib/libother.aq", "Prepare.oq")
        for order in (flags, flags[::-1]):
            err = self.command(CLI, "-M", "Bell.llq", *order, error="conflicting library module")
            for text in ("Bell.llq → Prepare", "libpair.aq!objects/Prepare.oq", "libother.aq!objects/Prepare.oq",
                         digest((self.build/"Prepare.oq").read_bytes()), digest((self.root/"Prepare.oq").read_bytes())):
                self.assertIn(text, err)
        self.command(CLI, "--check-abi", "Bell.oq", "-Llib", "-lother", error="ABI import mismatch for Prepare")

    def test_nested_names_and_bad_index(self):
        for key in ("A", "B"):
            (self.root/"Gates.llq").write_text(f"llq 1\ndef flag{key} := true\n")
            self.command(CLI, "-c", "Gates.llq", "--root", ".", "-o", key+"/Gates.oq")
        self.command(QAR, "rcs", "--root", ".", "libg.aq", "B/Gates.oq", "A/Gates.oq")
        self.assertEqual(self.command(QAR, "t", "libg.aq"), "A/Gates.oq\nB/Gates.oq\n")
        (self.root/"Use.llq").write_text("llq 1\nimport A.Gates\nimport B.Gates\nexample : flagA = flagB := rfl\n")
        self.command(CLI, "-c", "-lg", "Use.llq")
        with zipfile.ZipFile(self.root/"libbroken.aq", "w") as z:
            z.writestr("manifest.json", json.dumps(dict(schema="llvqm.aq/1", modules=[
                dict(module=["..", "Gates"], path="../Gates.oq", digest=digest(b"bad"))])))
            z.writestr("../Gates.oq", b"bad")
        self.command(CLI, "-M", "Use.llq", "-lbroken", error="invalid archive module")
        self.assertFalse((self.root/"Gates.oq").exists())
        (self.root/"libbroken.aq").write_bytes(b"not an archive")
        self.command(QAR, "t", "libbroken.aq", error="invalid .aq")


class Native(Project):
    @unittest.skipUnless(shutil.which("make"), "requires Make")
    def test_make_rechecks_shared_modules(self):
        shutil.copyfile(self.pair, self.root/"lib/libother.aq")
        (self.root/"Makefile").write_text(
            'app: Bell.llq\n\t"$(LLVQM)" Bell.llq -Llib -lpair -lother -MD -o app\n-include app.d\n')
        make = ["make", f"LLVQM={CLI}"]
        self.command(*make)
        self.assertEqual((self.root/"app.d").read_text(), "app: Bell.llq lib/libpair.aq lib/libother.aq\n")
        self.command(*make, "-q")
        saved = (self.root/"app").read_bytes()
        time.sleep(1.05)  # Make can compare mtimes at second precision.
        (self.root/"Prepare.llq").write_text((EX/"Prepare.llq").read_text().replace("gate .h", "gate .x"))
        self.command(CLI, "-c", "Prepare.llq")
        self.command(QAR, "rcs", "lib/libother.aq", "Prepare.oq")
        self.command(*make, error="conflicting library module")
        self.assertEqual(saved, (self.root/"app").read_bytes())
        self.assertEqual(self.command("./app", "--samples", ".25,.75"), "11\n")

    def test_standalone(self):
        self.command(CLI, "Bell.llq", "-L", "lib", "-lpair", "-MD", "-o", "app")
        self.assertEqual((self.root/"app.d").read_text(), "app: Bell.llq lib/libpair.aq\n")
        self.command(CLI, "-c", "Bell.llq", "-Llib", "-lpair")
        (self.root/"Bell.llq").unlink()
        self.command(LINK, "-Llib", "Bell.oq", "--entry", "bell", "-lpair", "-o", "linked")
        (self.root/"Bell.oq").unlink()
        self.pair.unlink()
        for exe in ("./app", "./linked"):
            self.assertEqual(self.command(exe, "--samples", ".25,.75"), "11\n")
            self.assertEqual(self.command(exe, "--samples", ".75,.25"), "00\n")
