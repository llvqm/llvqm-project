"""Exercise native installation checks on small local fixture inventories."""
import copy
import hashlib
import json
from pathlib import Path
import os
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
with patch.object(sys, "path", [str(ROOT/"ci"), *sys.path]):
    import native_bundle as bundle


def lines(files):
    return "".join(f"{name}\t{row['mode']}\t{row['bytes']}\t{row['sha256']}\n"
                   for name, row in sorted(files.items()))


class NativeInventory(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="installation with spaces ")
        self.addCleanup(tmp.cleanup)
        self.top = Path(tmp.name).resolve()
        self.root = self.top/"standalone"
        sdk = self.root/"lean/lib/lean"
        sdk.mkdir(parents=True)
        self.mod = sdk/"Init.olean"
        self.mod.write_bytes(b"approved")
        self.mod.chmod(0o644)
        # Cross the parallel verifier's threshold and its read buffer size.
        for i in range(20):
            path = sdk/f"Part{i:02}.olean"
            path.write_bytes(bytes([i]) * (131073 if i == 3 else 12))
            path.chmod(0o644)
        self.helper = self.root/bundle.CHECKER
        self.helper.parent.mkdir()
        self.binary = self.helper.parent/"llvqm"
        self.binary.write_bytes(b"fixture")
        self.binary.chmod(0o755)
        self.identity = "a"*64
        self.common = bundle.tree(self.root/"lean")
        core = bundle.tree(self.root, component=True)
        args = ["cc", "-std=c11", "-Werror", "-Wall", "-Wextra", "-pthread", str(ROOT/"native/inventory.c"),
                f'-DLLVQM_BUILD_ID="{self.identity}"',
                f'-DLLVQM_LEAN_ID="{bundle.inventory_hash(self.common)}"',
                f'-DLLVQM_COMPONENT_ID="{bundle.inventory_hash(core)}"', "-o", str(self.helper), "-lz"]
        if sys.platform != "darwin":
            args.append("-lcrypto")
        subprocess.run(args, check=True)
        self.component = bundle.tree(self.root, component=True)
        self.text = lines(self.common)+lines(self.component)

    def check(self, *, layout="standalone", files=None, fail=False, identity=None):
        p = subprocess.run([self.helper, "verify", self.root, layout, identity or self.identity],
                           text=True, input=files or self.text, capture_output=True, env={})
        if fail:
            self.assertNotEqual(p.returncode, 0)
            self.assertIn("llvqm-inventory", p.stderr)
            self.assertEqual(p.stdout, "")
        else:
            self.assertEqual(p.returncode, 0, p.stderr)
            self.assertEqual(p.stdout.splitlines(), [bundle.inventory_hash(self.common),
                             bundle.inventory_hash(self.component), self.identity])
        return p

    def test_every_digest_and_ordered_failures(self):
        self.check()
        for i in (19, 3):
            part = self.mod.with_name(f"Part{i:02}.olean")
            stat = part.stat()
            with part.open("r+b") as stream:
                stream.seek(-1, os.SEEK_END)
                stream.write(b"\xff")
            os.utime(part, ns=(stat.st_atime_ns, stat.st_mtime_ns))
            for _ in range(3):
                self.assertIn(part.name, self.check(fail=True).stderr)

    def test_component_and_shared_build(self):
        self.check()
        self.check(identity="b"*64, fail=True)
        self.mod.write_bytes(b"substitute")
        self.check(fail=True)
        modified = bundle.tree(self.root/"lean")
        self.check(files=lines(modified)+lines(self.component), fail=True)
        self.mod.write_bytes(b"approved")
        self.binary.chmod(0o644)
        self.check(fail=True)
        self.check(files=lines(self.common)+lines(bundle.tree(self.root, component=True)), fail=True)

    def test_no_hidden_modules(self):
        extra = self.mod.with_name("unlisted.olean")
        extra.write_bytes(b"other")
        self.check(fail=True)
        extra.unlink()
        os.link(self.mod, extra)
        self.check(fail=True)
        extra.unlink()
        extra.symlink_to(self.mod)
        self.check(fail=True)
        extra.unlink()
        self.mod.unlink()
        self.check(fail=True)

    def test_shared_layout(self):
        self.check()
        target = self.top/"combined/libexec/llvqm"
        target.parent.mkdir(parents=True)
        (self.root/"lean").rename(self.top/"combined/lean")
        self.root.rename(target)
        self.root = target
        self.helper = target/bundle.CHECKER
        self.check(layout="embedded")
        (target/"lean").mkdir()
        self.check(layout="embedded", fail=True)

    def test_binary_hash_and_cache_stamp(self):
        binary = b"\0\xff" * 200000
        p = subprocess.run([self.helper, "sha256"], input=binary, capture_output=True, check=True)
        self.assertEqual(p.stdout.strip().decode(), hashlib.sha256(binary).hexdigest())
        inputs = b"".join(os.fsencode(path)+b"\0" for path in (self.binary, self.mod))

        def scan(command):
            return subprocess.check_output([self.helper, command], input=inputs).decode().splitlines()

        self.assertEqual(scan("files"), [bundle.sha(self.binary), bundle.sha(self.mod)])
        original = scan("stamp")
        self.assertEqual(scan("stamp"), original)
        date = self.mod.stat().st_mtime_ns
        replacement = self.mod.with_name("different")
        replacement.write_bytes(b"replaced")
        os.utime(replacement, ns=(date, date))
        replacement.replace(self.mod)
        self.assertNotEqual(scan("stamp"), original)

    def test_archives_and_modes(self):
        host = bundle.platform_id()
        archive = self.top/(bundle.archive_name(host)+".tar.gz")
        bundle.pack(self.root, archive, host)
        identity = dict(schema=bundle.RECORD, archiveSha256=bundle.sha(archive),
                        name=archive.name, host=host)
        destination = self.top/"out"
        with self.assertRaisesRegex(ValueError, "archive or target"):
            bundle.extract(archive, dict(identity, host="another-host"), destination, host)
        with self.assertRaisesRegex(ValueError, "archive or target"):
            bundle.extract(archive, dict(identity, archiveSha256="0"*64), destination, host)
        self.assertFalse(destination.exists())
        rows = copy.deepcopy(self.common)
        rows["lib/lean/Init.olean"]["mode"] = 0o755
        self.assertNotEqual(bundle.inventory_hash(rows), bundle.inventory_hash(self.common))
        for name in ("../Init", "/Init", "a/../b", "a\tb", "a\\b", "a\n"):
            with self.assertRaises(ValueError):
                bundle.relative(name)

    def test_no_python(self):
        foreign = self.root/"helper.py"
        foreign.write_text("pass\n")
        with self.assertRaisesRegex(ValueError, "Python"):
            bundle.tree(self.root, component=True)

    def test_cross_sdk_sources_are_ordered_and_relocatable(self):
        built = self.top/"staged source"/".lake/build"
        ir = built/"ir/LLVQM/Control"
        ir.mkdir(parents=True)
        (built/"lib").mkdir()
        (self.root/"lib").mkdir()
        response = Path("lib/libllvqm_LLVQM.a.rsp")
        items = [ir/"Standalone.c", built/"ir/LLVQM.c"]
        for path in items:
            path.write_text("/* generated */")
        (built/response).write_text("".join(f'"{p}.o.export"\n' for p in items))
        setup = dict(name="LLVQM.Control.PortableMain",
                     importArts={"LLVQM.Control.Standalone": [[str(self.top/"temporary")]]})
        (ir/"PortableMain.setup.json").write_text(json.dumps(setup))
        bundle.runtime_sources(self.top/"staged source", built, self.root)
        self.assertEqual((self.root/response).read_text().splitlines(), [
            "ir/LLVQM/Control/Standalone.c.o.export", "ir/LLVQM.c.o.export"])
        relocated = self.root/"ir/LLVQM/Control/PortableMain.setup.json"
        self.assertEqual(json.loads(relocated.read_text())["importArts"], {"LLVQM.Control.Standalone": []})
        (built/response).write_text(f'"{self.binary}.o.export"\n')
        with self.assertRaisesRegex(ValueError, "archive input"):
            bundle.runtime_sources(self.top/"staged source", built, self.root)

    def test_tool_launchers_with_empty_path(self):
        self.binary.write_text("#!/bin/sh\nprintf '%s\\n' \"$@\"\n")
        for name in bundle.LAUNCHERS:
            wrapper = self.binary.parent/name
            bundle.copy(ROOT/"bin"/name, wrapper, True)
            link = self.top/(name+" symlink")
            link.symlink_to(wrapper.relative_to(self.top))
            args = [link, "file with spaces.oq", "--", "-leading"]
            result = subprocess.check_output(args, env={"PATH": ""}, text=True)
            self.assertEqual(result.splitlines(), [name, *args[1:]])


if __name__ == "__main__":
    unittest.main()
