"""ABI checks use real Lean objects, including fixtures written by plain Lean."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from llvqm import abi
from llvqm.abi import inventory_digest
from llvqm.core import BUILD, ROOT, VERSION

CLI, LINK = ROOT/"bin/llvqm", ROOT/"bin/qlink"


def digest(path):
    return "sha256:" + hashlib.sha256(path.read_bytes()).hexdigest()


class ABI(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name).resolve()
        self.env = dict(os.environ, ELAN_TOOLCHAIN=(ROOT/"lean-toolchain").read_text().strip(),
                        LEAN_PATH=os.pathsep.join([str(BUILD/"lib/lean"), str(self.dir)]),
                        LLVM_BIN=str(self.dir))

    def cli(self, *args, error=None):
        p = subprocess.run(args, cwd=self.dir, env=self.env, capture_output=True, text=True)
        if error is None:
            self.assertEqual(p.returncode, 0, (p.stderr + p.stdout)[:2000])
            return p.stdout
        self.assertNotEqual(p.returncode, 0)
        self.assertIn(error, p.stderr)
        return p.stderr

    def lean(self, name, body, ext="olean"):
        (self.dir/f"{name}.lean").write_text(body)
        self.cli("lean", "-o", f"{name}.{ext}", f"{name}.lean")

    def test_cached_inventory_still_checks_every_artifact(self):
        prefix = self.dir/"Lean SDK"
        names = ["bin/lean", "lib/lean/Init.olean", "lib/lean/A/B/判定.olean.private",
                 "lib/lean/A/B/c.ir.sig", "lib/lean/A/B/c.dylib"]
        for name in names + ["lib/lean/A/B/ignored.c"]:
            path = prefix/name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"one")
        with patch.object(abi, "BUILD", self.dir):
            original = abi._toolchain(prefix)
            self.assertEqual(original, {n: digest(prefix/n)[7:] for n in names})
            with patch.object(abi, "_sha", side_effect=AssertionError("unexpected cache miss")):
                self.assertEqual(abi._toolchain(prefix), original)
            # Replace an artifact of the same size and preserve its timestamp.
            target = prefix/names[2]
            date = target.stat().st_mtime_ns
            replacement = self.dir/"replacement"
            replacement.write_bytes(b"two")
            os.utime(replacement, ns=(date, date))
            replacement.replace(target)
            current = abi._toolchain(prefix, cache_write=False)
            self.assertNotEqual(current[names[2]], original[names[2]])
            self.assertEqual(current, abi._toolchain(prefix))
            (prefix/names.pop()).unlink()
            names.append("lib/lean/new.olean.server")
            (prefix/names[-1]).write_bytes(b"new")
            self.assertEqual(abi._toolchain(prefix), {n: digest(prefix/n)[7:] for n in names})

    def test_relocatable_lean_object(self):
        src = ROOT/"examples/qlink"
        self.cli(CLI, "-c", src/"Bell.llq", src/"Prepare.llq")
        dest = self.dir/"moved"
        dest.mkdir()
        for name in ("Prepare.oq", "Bell.oq"):
            (self.dir/name).rename(dest/name)
        self.env["LLVQM_ROOT"] = os.path.relpath(ROOT, self.dir)
        report = json.loads(self.cli(LINK, "--check-abi", dest/"Bell.oq", "-I", dest))
        inventory = json.loads(self.cli(LINK, "--abi-profile"))
        self.assertEqual(report["schema"], "llvqm.abi/1")
        self.assertEqual(report["profile"], inventory_digest(inventory["records"]))
        self.assertEqual(report["profile"], inventory["profile"])
        objects = {tuple(obj["manifest"]["module"]): obj for obj in report["objects"]}
        self.assertEqual(set(objects), {("Bell",), ("Prepare",)})
        self.assertEqual(objects[("Bell",)]["digest"], digest(dest/"Bell.oq"))
        bell = objects[("Bell",)]["manifest"]
        self.assertEqual(bell["profile"], report["profile"])
        self.assertEqual(bell["producer"]["llvqm"], VERSION)
        self.assertEqual(bell["requires"], ["llvqm.ir/1"])
        self.assertEqual(bell["imports"], [dict(module=["Prepare"], kind="oq",
                                               digest=digest(dest/"Prepare.oq"))])
        self.assertFalse((self.dir/"a.out").exists())
        shutil.copyfile(dest/"Prepare.oq", self.dir/"Prepare.olean")
        self.lean("Import", "import Prepare\nexample : String := LLVQM.ABI.Manifest.Prepare\n")
        self.cli(LINK, "--check-abi", dest/"Prepare.oq", "--root", ".", error="ABI module name mismatch")

    def test_changed_transitive_object(self):
        (self.dir/"A.llq").write_text("llq 1\ndef enabled : Bool := true\n")
        (self.dir/"B.llq").write_text("llq 1\nimport A\nexample : enabled = true := rfl\n")
        (self.dir/"C.llq").write_text("llq 1\nimport B\n")
        self.cli(CLI, "-c", "C.llq", "B.llq", "A.llq")
        old = digest(self.dir/"A.oq")
        (self.dir/"Other.oq").write_bytes(b"irrelevant")
        self.cli(CLI, "--check-abi", "C.oq", "-I", ".")
        (self.dir/"A.llq").write_text("llq 1\ndef enabled : Bool := false\n")
        self.cli(CLI, "-c", "A.llq")
        (self.dir/"app").write_bytes(b"old app")
        err = self.cli(LINK, "C.oq", "-I", ".", "--entry", "unknownEntry", "-o", "app",
                       error="ABI import mismatch for A")
        for detail in ("C → B", old, digest(self.dir/"A.oq"), "rebuild", "B.oq"):
            self.assertIn(detail, err)
        self.assertEqual((self.dir/"app").read_bytes(), b"old app")
        (self.dir/"kept.llqir").write_bytes(b"previous")
        self.cli(CLI, "-S", "C.oq", "-I", ".", "--entry", "unknownEntry", "-o", "kept.llqir",
                 error="ABI import mismatch for A")
        self.assertEqual((self.dir/"kept.llqir").read_bytes(), b"previous")
        (self.dir/"Main.llq").write_text('llq 1\nimport C\nrun_cmd IO.FS.writeFile "ran" "oops"\n')
        self.cli(CLI, "-c", "Main.llq", "-I", ".", error="ABI import mismatch for A")
        self.assertFalse((self.dir/"ran").exists())
        self.assertFalse((self.dir/"Main.oq").exists())

    def test_check_does_not_run_initializers(self):
        (self.dir/"CircuitLib.llq").write_text(
            'llq 1\ninitialize IO.FS.writeFile "loaded" "yes"\n'
            'def readOne : Circuit Bool := do\n  let a ← qubit\n  measure a\n')
        self.cli(CLI, "-c", "CircuitLib.llq")
        self.cli(LINK, "--check-abi", "CircuitLib.oq")
        self.assertFalse((self.dir/"loaded").exists())
        self.cli(CLI, "compile", "CircuitLib.oq", "--entry", "readOne", "-o", "circuit.llqir")
        self.assertEqual((self.dir/"loaded").read_text(), "yes")

    def test_external_lean_closure(self):
        self.lean("Base", "def abiFlag : Bool := true\n")
        self.lean("Via", "import Base\ndef fromBase := abiFlag\n")
        (self.dir/"Top.llq").write_text("llq 1\nimport Via\ndef derived := fromBase\n")
        self.cli(CLI, "-c", "Top.llq", "-I", ".")
        report = json.loads(self.cli(LINK, "--check-abi", "Top.oq", "-I", "."))
        self.assertEqual(report["objects"][0]["manifest"]["imports"], [
            dict(module=[name], kind="olean", digest=digest(self.dir/f"{name}.olean"))
            for name in ("Base", "Via")])
        self.lean("Base", "def abiFlag : Bool := false\n")
        self.cli(LINK, "--check-abi", "Top.oq", "-I", ".", error="ABI import mismatch for Base")

    def test_split_lean_module(self):
        self.lean("Split", "module\npublic def splitBool : Bool := true\n")
        (self.dir/"Top.llq").write_text("llq 1\nimport Split\ndef flag := splitBool\n")
        self.cli(CLI, "-c", "Top.llq", "-I", ".")
        report = json.loads(self.cli(LINK, "--check-abi", "Top.oq", "-I", "."))
        parts = {ext: digest(self.dir/("Split." + ext)).split(":")[1]
                 for ext in ("olean", "olean.server", "olean.private", "ir.sig", "ir")}
        self.assertEqual(report["objects"][0]["manifest"]["imports"][0]["digest"],
                         inventory_digest(parts, b"llvqm.parts/1\0"))
        with (self.dir/"Split.ir").open("ab") as f:
            f.write(b"changed")
        self.cli(LINK, "--check-abi", "Top.oq", "-I", ".", error="ABI import mismatch for Split")

    def test_legacy_only_by_explicit_opt_in(self):
        self.lean("Old", "import LLVQM\ndef oldEntry : Circuit Unit := pure ()\n", "oq")
        for args in (("--check-abi",), ("--entry", "oldEntry")):
            self.cli(LINK, "Old.oq", *args, error="legacy .oq without ABI manifest")
        self.cli(LINK, "--allow-legacy", "--check-abi", "Old.oq", error="--check-abi accepts only")
        self.cli(CLI, "-c", "--allow-legacy", "Old.llq", error="-c requires verified")
        err = self.cli(LINK, "--allow-legacy", "Old.oq", "--entry", "missingEntry",
                       error="unverified legacy .oq")
        self.assertIn("missingEntry", err)

    def test_invalid_declarations_and_reserved_prefix(self):
        (self.dir/"Bad.oq").write_bytes(b"invalid header")
        self.cli(LINK, "--check-abi", "Bad.oq", error="Bad.oq")
        prefix = "import LLVQM\ndef LLVQM.ABI.Manifest.Bad"
        for suffix, error in [
                (" : Nat := 1", "invalid ABI manifest type"),
                (' : String := "a" ++ "b"', "must be a string literal"),
                (' : String := "invalid"', "invalid JSON"),
                (' : String := "{\\"schema\\":0,\\"schema\\":1}"', "duplicate JSON field"),
                (' : String := "{}"\ndef LLVQM.ABI.Manifest.Other := "{}"', "duplicate ABI manifest")]:
            with self.subTest(suffix=suffix):
                self.lean("Bad", prefix + suffix + "\n", "oq")
                self.cli(LINK, "--allow-legacy", "Bad.oq", "--entry", "missing", error=error)
        (self.dir/"Bad.llq").write_text('llq 1\ndef LLVQM.ABI.Manifest.Other := "{}"\n')
        before = digest(self.dir/"Bad.oq")
        self.cli(CLI, "-c", "Bad.llq", error="ABI")
        self.assertEqual(digest(self.dir/"Bad.oq"), before)

    def test_manifest_compatibility(self):
        (self.dir/"Lib.llq").write_text("llq 1\n")
        self.cli(CLI, "-c", "Lib.llq")
        report = json.loads(self.cli(LINK, "--check-abi", "Lib.oq"))
        doc = report["objects"][0]["manifest"]
        doc.update(minor=7, optional=True, producer=dict(doc["producer"], llvqm="older"))

        def write(header="import LLVQM", **changes):
            literal = json.dumps(json.dumps(dict(doc, **changes)))
            self.lean("Lib", header + "\ndef LLVQM.ABI.Manifest.Lib : String := " + literal + "\n", "oq")

        write()
        self.cli(LINK, "--check-abi", "Lib.oq")
        write(header="")
        self.cli(LINK, "--check-abi", "Lib.oq", error="missing LLVQM SDK import")
        self.lean("Hidden", "def hiddenValue := 1\n")
        write(header="import LLVQM\nimport Hidden")
        self.cli(LINK, "--check-abi", "Lib.oq", "-I", ".", error="ABI import mismatch for Hidden")
        extra = dict(module=["Absent"], kind="oq", digest=doc["profile"])
        for patch, error in [
                (dict(schema="llvqm.abi/2"), "unsupported ABI schema"),
                (dict(minor=True), "invalid ABI minor"),
                (dict(module=["Renamed"]), "ABI module mismatch"),
                (dict(requires=["llvqm.ir/1", "new"]), "unsupported ABI requirements"),
                (dict(profile="sha256:" + "0"*64), "ABI profile mismatch"),
                (dict(imports=[extra]), "ABI import mismatch for Absent"),
                (dict(imports=[extra, extra]), "duplicate ABI import")]:
            with self.subTest(patch=patch):
                write(**patch)
                self.cli(LINK, "--check-abi", "Lib.oq", error=error)
