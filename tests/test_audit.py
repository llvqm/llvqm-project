"""Check the proof audit in a separate tree. The real build is only linked."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
PROOFS = ROOT/"proofs"
LIB = ".lake/build/lib/lean"
MARKED = {
    "unused axiom": ("axiom pending : True\n", "project axiom pending"),
    "unfinished proof": ("theorem pending : True := by sorry\n", "pending uses sorry"),
    "replacement type": ("def f (n : Nat) := n\ndef g (n : Nat) := n\naxiom same : @f = @g\n",
                         "same can replace"),
    "implemented_by": ("def other (n : Nat) : Nat := n + 1\n@[implemented_by other] def f (n : Nat) : Nat := n\n",
                       "f has compiled code other than its kernel term"),
    "extern": ('@[extern "other"] def f (n : Nat) : Nat := n\n', "f has compiled code other than its kernel term"),
    "export": ('@[export other] def f (n : Nat) : Nat := n\n', "f has compiled code other than its kernel term"),
    "init": ("def g : IO Nat := pure 1\n@[init g] opaque f : Nat\n", "f has compiled code other than its kernel term"),
    "csimp": ("def f (n : Nat) : Nat := n\ndef g (n : Nat) : Nat := n\n@[csimp] theorem same : @f = @g := rfl\n",
              "same replaces constants in compiled code"),
    # This attribute is not stored, but the theorem is.
    "local csimp": ("def f (n : Nat) : Nat := n\ndef g (n : Nat) : Nat := n\n@[local csimp] theorem same : @f = @g := rfl\n",
                    "same can replace"),
}


def link(source, target):
    shutil.copytree(source, target, copy_function=os.link, dirs_exist_ok=True)


def audit_source(*imports):
    source = (PROOFS/"Audit.lean").read_text()
    # Negative fixtures stop before proof replay. Use a real, lightweight
    # module from the proof package so they do not load all of mathlib in
    # each concurrent subprocess. The positive CI run uses the full graph.
    source = source.replace("#[`LLVQMProofs, `LLVQM, `Checker]",
                            "#[`LLVQMProofs.Equations, `LLVQM, `Checker]")
    marker = "private def auditRoots : Array Name := #["
    assert source.count(marker) == 1
    return source.replace(marker, marker + "".join(f"`{name}, " for name in imports))


class Audit(unittest.TestCase):
    def setUp(self):
        # Hard links need the same file system as the build.
        tmp = tempfile.TemporaryDirectory(dir=ROOT/".lake", prefix="audit-test-")
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name).resolve()

    def tree(self, name):
        root = self.work/name
        proofs = root/"proofs"
        link(ROOT/LIB, root/LIB)
        link(PROOFS/LIB, proofs/LIB)
        shutil.copyfile(ROOT/"Checker.lean", root/"Checker.lean")
        for path in PROOFS.iterdir():
            if path.is_file():
                shutil.copyfile(path, proofs/path.name)
        packages = proofs/".lake/packages"
        packages.mkdir()
        for path in (PROOFS/".lake/packages").iterdir():
            if path.is_dir():
                (packages/path.name).symlink_to(path.resolve())
        return proofs

    def lean(self, proofs, *args, **options):
        libraries = [proofs.parent/LIB, proofs/LIB, *(p/LIB for p in (proofs/".lake/packages").iterdir())]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libraries)),
                   LLVQM_AUDIT_OUTPUT=str(proofs/"audit.json"))
        return subprocess.run(["lean", *map(str, args)], cwd=proofs, env=env, capture_output=True, text=True, **options)

    def module(self, proofs, library, name, source):
        path = proofs/"Extra.lean"
        path.write_text(source)
        target = (library/name.replace(".", "/")).with_suffix(".olean")
        built = self.lean(proofs, "-o", target, path)
        self.assertEqual(built.returncode, 0, built.stdout + built.stderr)

    def refuse(self, proofs, message, *imports):
        run = self.lean(proofs, "--stdin", input=audit_source(*imports))
        self.assertNotEqual(run.returncode, 0)
        self.assertIn(message, run.stdout + run.stderr)
        self.assertFalse((proofs/"audit.json").exists())

    def test_module_origins(self):
        helper = "theorem bad : True := trivial\n"

        def library():
            proofs = self.tree("library")
            self.module(proofs, proofs/LIB, "Helper", helper)
            self.refuse(proofs, "module Helper is outside the replay roots", "Helper")

        def redirected():
            # leanLibDir can move every module of the proof project into a dependency.
            proofs = self.tree("redirected")
            package = proofs/".lake/packages/plausible"
            real = package.resolve()
            package.unlink()
            link(real/LIB, package/LIB)
            link(proofs/LIB, package/LIB)
            shutil.rmtree(proofs/LIB)
            (proofs/LIB).mkdir()
            self.module(proofs, package/LIB, "Helper", helper)
            self.refuse(proofs, "project module LLVQMProofs", "Helper")

        def shared():
            proofs = self.tree("shared")
            shutil.rmtree(proofs/LIB)
            (proofs/LIB).symlink_to(proofs/".lake/packages/plausible"/LIB)
            package = proofs/".lake/packages/plausible"
            real = package.resolve()
            package.unlink()
            link(real/LIB, package/LIB)
            link(PROOFS/LIB, package/LIB)
            self.refuse(proofs, "share a directory with a trusted package")

        def local():
            proofs = self.tree("local")
            path = proofs/"lake-manifest.json"
            manifest = json.loads(path.read_text())
            manifest["packages"].append(dict(type="path", name="helper", dir="../helper"))
            path.write_text(json.dumps(manifest))
            self.refuse(proofs, "unexpected local package helper")

        def program():
            proofs = self.tree("program")
            (proofs/"lakefile.lean").write_text("import Lake\n")
            self.refuse(proofs, "unexpected ./lakefile.lean")

        with ThreadPoolExecutor(3) as pool:
            for job in [pool.submit(f) for f in (library, redirected, shared, local, program)]:
                job.result()

    def test_compiled_code(self):
        def run(item):
            i, (source, message) = item
            proofs = self.tree(f"marked-{i}")
            self.module(proofs, proofs.parent/LIB, "LLVQM.Marked", source)
            self.refuse(proofs, message, "LLVQM.Marked")
        with ThreadPoolExecutor(3) as pool:
            list(pool.map(run, enumerate(MARKED.values())))

    def test_repeated_declaration(self):
        proofs = self.tree("repeated")
        modules = ["LLVQM.First", "LLVQM.Second"]
        for module in modules:
            self.module(proofs, proofs.parent/LIB, module, "theorem duplicate : True := trivial\n")
        self.refuse(proofs, "repeated project declaration duplicate", *modules)

    def test_checker_imports_are_current(self):
        proofs = self.tree("checker")
        path = proofs.parent/"Checker.lean"
        path.write_text("import LLVQM\n" + path.read_text())
        self.refuse(proofs, "checker imports differ")

    def test_compiled_tag_bodies_contribute_to_the_digest(self):
        proofs = self.tree("readers")
        source = audit_source().split("run_cmd do")[0] + """
run_cmd do
  let rows ← tagRows (← projectEnvironment)
  IO.FS.writeFile "tags.json" (Json.arr rows).compress
"""
        run = self.lean(proofs, "--stdin", input=source)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        tags = dict(json.loads((proofs/"tags.json").read_bytes()))
        hashes = dict(json.loads((proofs/"definitions.json").read_bytes()))
        for name in ("LLVQM.Target.H2.File.Last.ctorIdx._impl", "LLVQM.Control.Ty.ctorIdx._impl"):
            row = json.loads(tags[name])
            self.assertEqual(sha256(tags[name].encode()).hexdigest(), hashes[name])
            self.assertEqual(row[0], "ctorIdx")
            self.assertIn("getObjTagNat", json.dumps(row[-1]))
            row[-1] = ["nat", 0]
            changed = json.dumps(row, separators=(",", ":"), ensure_ascii=False)
            self.assertNotEqual(sha256(changed.encode()).hexdigest(), hashes[name])

    def test_toolchain_only_parser(self):
        imports = [line.split()[1] for line in audit_source().splitlines() if line.startswith("import ")]
        self.assertTrue(imports and all(m.split(".")[0] == "Lean" for m in imports))
        proofs = self.tree("notation")
        self.module(proofs, proofs.parent/LIB, "LLVQM.Language",
                    'notation:max "auditSyntaxExample" => True\ntheorem placeholder : True := by sorry\n')
        self.refuse(proofs, "placeholder uses sorry", "LLVQM.Language")

    def test_kernel_rejects_mistyped_data(self):
        # Feed the kernel a typed data structure directly, without modifying
        # kernel checking in the producer or writing any declaration to disk.
        proofs = self.tree("replay")
        source = audit_source().split("run_cmd do")[0] + """
run_cmd do
  let item : Lean.ConstantInfo := .defnInfo {
    name := `mismatchedData, levelParams := [], type := mkConst ``Nat,
    value := mkConst ``Bool.true, hints := .opaque, safety := .safe }
  let base ← Lean.importModules #[{ module := `Init }] {}
  discard <| base.toKernelEnv.replay (Std.HashMap.ofList [(item.name, item)])
"""
        result = self.lean(proofs, "--stdin", input=source)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("type mismatch", result.stdout + result.stderr)
        self.assertIn("mismatchedData", result.stdout + result.stderr)

    def test_configuration_pin(self):
        spec = importlib.util.spec_from_file_location("pins", PROOFS/"statement_hashes.py")
        pins = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(pins)
        root = self.work
        for name in (*pins.CONFIGURATION, "configuration.json"):
            shutil.copyfile(PROOFS/name, root/name)
        self.assertEqual(set(pins.check(pins.configuration(root), root, "configuration")), set(pins.CONFIGURATION))
        for name in pins.CONFIGURATION:
            path = root/name
            original = path.read_bytes()
            path.write_bytes(original + b"\n")
            with self.assertRaisesRegex(ValueError, "configuration changed"):
                pins.check(pins.configuration(root), root, "configuration")
            path.write_bytes(original)


if __name__ == "__main__":
    unittest.main()
