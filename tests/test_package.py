"""Check distribution identity independently of local build and virtualenv caches."""
from __future__ import annotations

import gzip
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import tracemalloc
import unittest
from unittest.mock import patch

import llvqm
from llvqm.core import ROOT

spec = importlib.util.spec_from_file_location("packaging_script", ROOT/"ci/package.py")
package = importlib.util.module_from_spec(spec)
spec.loader.exec_module(package)
with patch.object(sys, "path", [str(ROOT/"ci"), *sys.path]):
    import linux_bundle as linux
    import linker_bundle as linker


def member(name, data, kind=tarfile.REGTYPE):
    entry = tarfile.TarInfo(name)
    entry.type, entry.size = kind, len(data)
    return entry.tobuf(tarfile.GNU_FORMAT) + data + bytes(-len(data) % 512)


def suite_runs(suite):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        for name in ("ci", "proofs", ".lake", "stub"):
            (root/name).mkdir()
        (root/"native/qlink").mkdir(parents=True)
        shutil.copy(ROOT/"ci/check.sh", root/"ci/check.sh")
        for name, body in (("lake", 'test "$*" != "env lean Audit.lean" || echo record > "$LLVQM_AUDIT_OUTPUT"'),
                           ("cargo", 'mkdir -p target/debug && cp "$0" target/debug/llvqm-link'),
                           ("python", 'case "$*" in "-m unittest "*) echo "$*" ;; esac')):
            (root/"stub"/name).write_text(f"#!/bin/sh\n{body}\n")
            (root/"stub"/name).chmod(0o755)
        env = dict(os.environ, PATH=f"{root/'stub'}{os.pathsep}{os.environ['PATH']}",
                   LLVQM_PYTHON=str(root/"stub/python"))

        output = subprocess.check_output([root/"ci/check.sh", suite], env=env, text=True)
        return [line.split() for line in output.splitlines() if line.startswith("-m unittest ")]


class Distribution(unittest.TestCase):
    def test_linux_linking_runtime(self):
        sources = set(package.source_names())
        copies, modules = linux.payload_paths(sources)
        self.assertIn("native/qlink.c", copies)
        self.assertIn("python/llvqm/rust_link.py", copies)
        self.assertIn("native/qlink/Cargo.toml", sources)
        self.assertFalse(any(path.startswith("native/qlink/") for path in copies))
        self.assertIn(linker.HELPER, linux.binaries(sources))
        self.assertIn(linker.HELPER, linux.EXECUTABLES)
        self.assertNotIn(linker.HELPER, linux.binaries(sources - {linker.PIN}))
        self.assertNotIn(linux.CONTROL_ARCHIVE+".rsp", modules)
        self.assertIn(".lake/build/lib/libllvqm_LLVQM.so", modules)
        old = sources - {"python/llvqm/control_runtime.py"}
        self.assertNotIn(".lake/build/lib/libllvqm_LLVQM.so", linux.payload_paths(old)[1])
        for host in ("macos-arm64", "macos-x86_64"):
            _, sdk = linux.payload_paths(sources, host)
            self.assertIn(linux.CONTROL_ARCHIVE+".rsp", sdk)
            self.assertIn(".lake/build/lib/libllvqm_LLVQM.dylib", sdk)
            self.assertIn(".lake/build/ir/LLVQM/Control/Standalone.c", sdk)
        for tool in ("llvqm", "qlink", "qar", "qnm", "qobjdump", "qsize", "qstrip"):
            self.assertIn("bin/" + tool, copies & linux.EXECUTABLES & package.EXECUTABLES)
        for suffix in (".olean", ".ilean"):
            self.assertIn(".lake/build/lib/lean/LLVQM/Control/Device" + suffix, modules)
        self.assertIn(linux.CONTROL_ARCHIVE, modules)
        self.assertIn(linux.PORTABLE_DRIVER, modules)
        self.assertIn(linux.HOST_DRIVER, modules)
        self.assertNotIn(linux.HOST_DRIVER, linux.payload_paths(sources - {"LLVQM/Control/HostMain.lean"})[1])
        self.assertNotIn(linux.PORTABLE_DRIVER, linux.payload_paths(sources - {"LLVQM/Control/PortableMain.lean"})[1])
        self.assertNotIn(linux.CONTROL_ARCHIVE, linux.payload_paths(sources - {"python/llvqm/standalone.py"})[1])

    def test_linker_inventory_checks_host_lock_and_licenses_without_running_tools(self):
        import tomllib
        pin, lock = (ROOT/linker.PIN).read_bytes(), (ROOT/linker.LOCK).read_bytes()
        sources = {linker.PIN: package.sha(pin), linker.LOCK: package.sha(lock)}
        deps = [dict(name=p["name"], version=p["version"], license="MIT", notices={"LICENSE": "example"})
                for p in tomllib.loads(lock.decode())["package"] if "source" in p]
        parts = {name: b"test" for name in linker.FILES}
        parts[linker.NOTICES+"Cargo.lock"] = lock
        parts[linker.NOTICES+"rust-toolchain.toml"] = pin
        parts[linker.CRATES] = json.dumps(deps).encode()
        with patch.object(linker.host_image, "_parse", return_value=({"os":"macos","cpu":"arm64"}, {})), \
                patch.object(subprocess, "run", side_effect=AssertionError("unexpected execution")):
            def inspect(host="macos-arm64"):
                return linker.inventory(parts, sources, host)
            info = inspect()
            self.assertEqual(len(info["dependencies"]), len(deps))
            self.assertEqual(info["files"][linker.HELPER], package.sha(parts[linker.HELPER]))
            with self.assertRaisesRegex(ValueError, "host mismatch"):
                inspect("macos-x86_64")
            parts[linker.CRATES] = json.dumps(deps[:-1]).encode()
            with self.assertRaisesRegex(ValueError, "missing Rust dependencies"):
                inspect()
            parts[linker.NOTICES+"Cargo.lock"] += b" "
            with self.assertRaisesRegex(ValueError, "source mismatch"):
                inspect()
            del parts[linker.HELPER]
            with self.assertRaisesRegex(ValueError, "incomplete"):
                inspect()

    def test_round_trip(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp).resolve()
            archive = folder/package.NAME
            digest = package.write(archive)
            self.assertEqual(package.check(archive), digest)
            # No flags, zero timestamp, maximum compression in the gzip header.
            self.assertEqual(archive.read_bytes()[3:9], bytes.fromhex("00 00000000 02"))
            self.assertEqual(archive.name, "llvqm-" + llvqm.__version__ + ".tar.gz")
            with tarfile.open(archive) as tar:
                tar.extractall(folder, filter="data")
            root = folder/package.ROOT
            index = json.loads((root/package.MANIFEST).read_text())
            self.assertEqual(index["version"], llvqm.__version__)
            self.assertEqual(index["ir"], "llvqm.ir/1")
            self.assertEqual(index["supportedIR"], ["llvqm.ir/1", "llvqm.ir/2"])
            example = json.loads((root/"examples/first-hit-v2.llqir").read_bytes())
            self.assertIn(example["format"], index["supportedIR"])
            self.assertEqual(index["schema"], "llvqm.source/1")
            self.assertEqual(set(index["files"]), set(package.source_names()))
            for name, sha in index["files"].items():
                self.assertEqual(package.sha((root/name).read_bytes()), sha)
            for relative in package.EXECUTABLES:
                self.assertTrue((root/relative).stat().st_mode & 0o111)
            self.assertFalse((root/".git").exists())
            (root/"examples"/"user.llq").write_text("-- private\n")
            with patch.object(package, "BASE", root):
                repacked = folder/"repacked.tar.gz"
                self.assertEqual(package.write(repacked), digest)
                self.assertEqual(archive.read_bytes(), repacked.read_bytes())
                checksum_list = (root/package.MANIFEST).read_bytes()
                (root/package.MANIFEST).write_bytes(checksum_list + b" ")
                with self.assertRaisesRegex(ValueError, "inventory mismatch"):
                    package.check(archive)
                (root/package.MANIFEST).write_bytes(checksum_list)
                (root/"profiles/forte.json").write_text("{}")
                with self.assertRaisesRegex(ValueError, "mismatch"):
                    package.check(archive)

    def test_legacy_source_inventory(self):
        files = package.source_files()
        inventory = json.loads(files[package.MANIFEST])
        inventory.pop("supportedIR", None)
        inventory["version"] = "0.1.3"
        def encode():
            return (json.dumps(inventory, sort_keys=True, indent=2) + "\n").encode()
        files[package.MANIFEST] = encode()
        with tempfile.TemporaryDirectory() as tmp, patch.object(package, "VERSION", "0.1.3"), \
                patch.object(package, "ROOT", "llvqm-0.1.3"):
            folder = Path(tmp).resolve()
            archive = folder/"legacy.tar.gz"
            package.write_payload(archive, package.ROOT, files, package.EXECUTABLES)
            with tarfile.open(archive) as tar:
                tar.extractall(folder, filter="data")
            root = folder/package.ROOT
            with patch.object(package, "BASE", root):
                repacked = folder/"repacked.tar.gz"
                self.assertEqual(package.check(archive), package.write(repacked))
                self.assertEqual(archive.read_bytes(), repacked.read_bytes())
                inventory["supportedIR"] = ["llvqm.ir/1"]
                (root/package.MANIFEST).write_bytes(encode())
                with self.assertRaisesRegex(ValueError, "inventory mismatch"):
                    package.write(repacked)
                del inventory["supportedIR"], inventory["files"]["python/llvqm/rust_link.py"]
                (root/package.MANIFEST).write_bytes(encode())
                with self.assertRaisesRegex(ValueError, "inventory mismatch"):
                    package.check(archive)

    def test_extension_records_stay_unread(self):
        with tempfile.TemporaryDirectory() as tmp:
            source, bad = Path(tmp)/package.NAME, Path(tmp)/"bad.tar.gz"
            package.write(source)
            for kind in (tarfile.GNUTYPE_LONGNAME, tarfile.GNUTYPE_LONGLINK, tarfile.XHDTYPE, tarfile.XGLTYPE):
                bad.write_bytes(gzip.compress(member("long", bytes(2**25), kind) + member("file", b"x"), 1))
                for check in (lambda: package.check(bad), lambda: linux.inspect(bad, source, "0"*40)):
                    tracemalloc.start()
                    try:
                        with self.assertRaisesRegex(ValueError, "archive member"):
                            check()
                        self.assertLess(tracemalloc.get_traced_memory()[1], 2**24)
                    finally:
                        tracemalloc.stop()
            with patch.object(package, "MAX_SOURCE", 4096), self.assertRaisesRegex(ValueError, "size limit"):
                package.check(source)

    def test_damaged_archives_end_in_one_line(self):
        with tempfile.TemporaryDirectory() as tmp:
            source, bad = Path(tmp)/package.NAME, Path(tmp)/"bad.tar.gz"
            package.write(source)
            data = source.read_bytes()
            inventory = linux.ROOT + "/" + linux.MANIFEST
            nested = gzip.compress(member(inventory, b"["*200000))
            cut = gzip.compress(member(inventory, os.urandom(100000)))[:50000]
            for script, damaged in [("package", data[:len(data)//2]), ("package", b"text"),
                                    ("package", data[:5000] + bytes(5000) + data[10000:]),
                                    ("linux_bundle", nested), ("linux_bundle", cut)]:
                bad.write_bytes(damaged)
                args = ["--check", bad] if script == "package" else [source, "--commit", "0"*40, "--check", bad]
                attempt = subprocess.run([sys.executable, ROOT/"ci"/(script + ".py"), *args],
                                         capture_output=True, text=True)
                with self.subTest(script=script, size=len(damaged)):
                    self.assertEqual((attempt.returncode, attempt.stdout), (2, ""))
                    self.assertNotIn("Traceback", attempt.stderr)
                    self.assertIn("error: ", attempt.stderr.splitlines()[-1])

    def test_suite_summaries(self):
        """The candidate and release checks read one test summary for each of four suites."""
        runs = suite_runs("all")
        self.assertEqual(len(runs), 4)
        for run, name in zip(runs, ("test_flow.Core", "test_flow.Interop", "test_flow.Native", "test_release")):
            self.assertIn(name, run)
        self.assertIn("test_audit", runs[-1])
        [run] = suite_runs("proofs")
        self.assertIn("test_audit", run)

    def test_git_archive_without_generated_manifest(self):
        names = package.source_names()
        self.assertEqual((ROOT/package.INDEX).read_text().splitlines(), names,
                         "after staging source paths, run python3 ci/package.py --list > ci/source-files.txt")
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp).resolve()
            archive = folder/package.NAME
            digest = package.write(archive)
            with tarfile.open(archive) as tar:
                tar.extractall(folder, filter="data")
            exported = folder/package.ROOT
            (exported/package.MANIFEST).unlink()
            (exported/"examples"/"private.llq").write_text("local")
            (exported/"python"/"llvqm"/"cache.pyc").write_bytes(b"generated")
            with patch.object(package, "BASE", exported):
                self.assertEqual(package.check(archive), digest)
                self.assertEqual(package.write(folder/"export.tar.gz"), digest)
                index = exported/package.INDEX
                index.write_text(index.read_text() + "../outside\n")
                with self.assertRaisesRegex(ValueError, "invalid export"):
                    package.source_files()
                index.unlink()
                with self.assertRaisesRegex(ValueError, "Git checkout.*SOURCE.json.*exported tree"):
                    package.source_files()

    def test_incomplete_sources(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(package, "BASE", Path(tmp)):
            (Path(tmp)/package.MANIFEST).write_text('{"files":{}}')
            with self.assertRaisesRegex(ValueError, "missing required"):
                package.source_files()
        for name in ("profiles/../../outside", "/python/x", "python//module", "proofs/.lake/p",
                     "python/one.pyc", "python/two.pyo", "docs/releases/v0.1.0.md",
                     "evaluation/records.json", "output.bin", "ci\\other"):
            self.assertFalse(package.allowed(name), name)

    def test_version(self):
        self.assertEqual(package.VERSION, llvqm.__version__)
        help_text = subprocess.check_output([ROOT/"bin/llvqm", "--help"], text=True)
        self.assertIn("LLVQM " + llvqm.__version__, help_text)
        self.assertIn("verify-build bell.json", help_text)
        self.assertEqual(subprocess.check_output([ROOT/"bin/llvqm", "--version"], text=True).strip(),
                         "llvqm " + llvqm.__version__)


if __name__ == "__main__":
    unittest.main()
