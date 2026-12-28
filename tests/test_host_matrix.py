"""Checks for the reproducible build and transfer protocol."""
from copy import deepcopy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from llvqm import macos
from llvqm.core import Error, ROOT

sys.path.insert(0, str(ROOT/"ci"))
import check_hosts as hosts
import host_trials as builder


class Protocol(unittest.TestCase):
    def test_macos_sandbox_includes_all_xcodes_and_resolved_paths(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            apps = root/"Applications"
            apps.mkdir()
            versioned = apps/"Xcode_16.4.app"
            alias = apps/"Xcode.app"
            beta = apps/"Xcode Beta.app"
            external = root/"SDK"
            for directory in (versioned, external):
                directory.mkdir()
                (directory/"tool").touch()
            alias.symlink_to(versioned)
            beta.symlink_to(external)
            paths = [p for p in hosts.mac_paths(apps) if p.parent == apps]
            self.assertEqual(set(paths), {alias, beta, versioned})
            expected = {alias, beta, versioned, external}
            probed = set()

            def stat(command, **kwargs):
                if command[0] == "/usr/bin/sandbox-exec" and command[-1] != "/usr/bin/stat":
                    probed.add(Path(command[-1]))
                    return subprocess.CompletedProcess(command, 1, stderr="stat: Operation not permitted\n")
                return subprocess.CompletedProcess(command, 0)

            with patch.object(hosts.subprocess, "run", side_effect=stat):
                wrapper = hosts.mac_isolation(paths)
            self.assertEqual(probed, {p/"tool" for p in expected})
            for path in expected:
                self.assertIn(f"(subpath {json.dumps(str(path))})", wrapper[-1])
            with patch.object(hosts.subprocess, "run", return_value=subprocess.CompletedProcess([], 0)):
                with self.assertRaisesRegex(ValueError, "did not deny"):
                    hosts.mac_isolation(paths)

    def test_portable_sdk_members_and_optional_initializer(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            setup = root/"ir/LLVQM/Control/PortableMain.setup.json"
            setup.parent.mkdir(parents=True)
            runtime = root/"lib/lean"/macos.host_aot.MINIMAL_INIT
            runtime.parent.mkdir(parents=True)
            src = {1: root/"ir/LLVQM/Gate.c", 2: root/"ir/LLVQM/Warnings.c",
                   5: root/"ir/LLVQM/Control/Standalone.c"}
            imports = {"LLVQM.Control.Standalone": [["/old/location"]], "LLVQM.Gate": []}
            with patch.object(macos.host_aot, "BUILD", root):
                self.assertEqual(macos._portable_sources(src), src)
                setup.write_text(json.dumps(dict(name="LLVQM.Control.PortableMain", importArts=imports)))
                self.assertEqual(list(macos._portable_sources(src)), [1, 5])
                imports["LLVQM.Missing"] = []
                setup.write_text(json.dumps(dict(name="LLVQM.Control.PortableMain", importArts=imports)))
                self.assertEqual(macos._portable_sources(src), src)
                setup.write_text("not JSON")
                self.assertEqual(macos._portable_sources(src), src)
            env = dict(LEAN_SYSROOT=str(root))
            self.assertIsNone(macos.host_aot._portable_init(env))
            runtime.touch()
            self.assertEqual(macos.host_aot._portable_init(env), runtime)
            with patch("llvqm.host_aot.invoke", side_effect=Error("no compiler")):
                self.assertIsNone(macos.host_aot._portable_init({}))

    def test_sdk_cache_tracks_preprocessed_inputs_and_toolchain(self):
        # Exercise the same protocol on machines without Apple's tools.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cc = root/"clang"
            cc.write_bytes(b"compiler")
            header = root/"nested.h"
            header.write_bytes(b"one")
            sources = [root/"first.c", root/"second.c"]
            for src in sources:
                src.write_bytes(src.name.encode())
            archive = root/"library.a"
            (root/"library.a.rsp").write_text("\n".join(f'"{src}.o.export"' for src in sources))
            built = []

            def run(args, text, env):
                if "--find" in args:
                    return str(cc)
                if "--show-sdk-path" in args:
                    return str(root)
                if "--version" in args:
                    return "same banner"
                if "ar" in args:
                    args[3].write_bytes(b"".join(obj.read_bytes() for obj in args[4:]))
                else:
                    src, _, out = args[-3:]
                    data = src.read_bytes()
                    if src == sources[0]:
                        data += header.read_bytes()
                    if "-c" in args:
                        built.append(out.name)
                    out.write_bytes(data)
                return ""

            def build(minimum="15.0", arch="arm64", count=0):
                built.clear()
                compiler, _ = macos.commands(root, arch, minimum)
                with tempfile.TemporaryDirectory(dir=root) as work:
                    actual = macos.target_archive(compiler, Path(work), arch).read_bytes()
                self.assertEqual(actual, sources[0].read_bytes()+header.read_bytes()+sources[1].read_bytes())
                self.assertEqual(len(built), count)

            with patch("llvqm.core._run", side_effect=run), patch.dict(os.environ, LLVQM_MACOS_CACHE="1"), \
                    patch.object(macos.host_aot, "ARCHIVE", archive), patch.object(macos.host_aot, "BUILD", root):
                build(count=2)
                build()
                header.write_bytes(b"two")
                build(count=1)
                self.assertEqual(built, ["sdk0.o"])
                sources[1].write_bytes(b"changed")
                build(count=1)
                self.assertEqual(built, ["sdk1.o"])
                slot = root/"llvqm-macos-arm64/sdk1.o.cache"
                slot.write_bytes(slot.read_bytes()[:-1] + b"!")
                build(count=1)
                self.assertEqual(built, ["sdk1.o"])
                build(arch="x86_64", count=2)
                build()
                cc.write_bytes(b"upgraded")
                build(count=2)
                build("16.0", count=2)
                build("16.0")
                with patch.dict(os.environ, LLVQM_MACOS_CACHE="0"):
                    build("16.0", count=2)
                build("16.0")
                with patch.object(macos, "_fingerprint", side_effect=OSError("no compiler identity")):
                    build("16.0", count=2)
                slot.unlink()
                slot.mkdir()  # Cache cannot be written. Linking still works.
                build("16.0", count=1)

    def test_coverage(self):
        self.assertEqual(set(hosts.ROUTES), {
            ("macos-arm64","macos-arm64"), ("macos-arm64","macos-x86_64"),
            ("macos-x86_64","macos-arm64"), ("macos-x86_64","macos-x86_64"),
            ("linux-x86_64","linux-x86_64")})
        variants = list(hosts.variants())
        self.assertEqual(len(variants),len(set(variants)))
        self.assertEqual(len(variants),13)
        self.assertEqual({k for flags,k in variants if flags=="L1H1"}, {"first","second","reuse"})
        self.assertEqual(hosts.target_spec(hosts.LINUX)["minimum"],None)
        revision = {"revision": "1"*40}
        with patch.object(hosts,"identity",return_value=revision):
            with self.assertRaisesRegex(ValueError,"incomplete runs"):
                hosts.validate_route(dict(build=dict(developer=hosts.LINUX,target=hosts.LINUX,
                                                       identity=revision,programs={}),
                                          isolation="linux-network-namespace", results={}))
            with self.assertRaisesRegex(ValueError,"missing isolation"):
                hosts.validate_route(dict(build=dict(developer=hosts.LINUX,target=hosts.LINUX,
                                                       identity=revision),isolation="empty-path"))
            with self.assertRaisesRegex(ValueError,"missing host routes"):
                hosts.reconcile([],None)

    def test_variation_and_wrong_host_fail(self):
        with self.assertRaisesRegex(ValueError,"a.oq"):
            builder.same({"a.oq":b"foo"},{"a.oq":b"fo "},"trial")
        with self.assertRaisesRegex(ValueError,"missing.c"):
            builder.same({},{"missing.c":b""},"trial")
        with patch.object(hosts.sys,"platform","darwin"), patch.object(hosts.platform,"machine",
                 return_value="x86_64"), patch.object(hosts.subprocess,"check_output",return_value="1\n"):
            with self.assertRaisesRegex(ValueError,"Intel Mac"):
                hosts.machine()

    def test_macos_minimum_diagnostics(self):
        for diagnostic in ["libllvqm_LLVQM.a[4](Angle.c.o.export) was built for newer 'macOS' version (27.3)",
                           "libllvqm_LLVQM.a(Angle.c.o.export) has version 27.3.0, which is newer than target minimum of 15.0.0"]:
            message = str(macos.explain(Error("\n".join([diagnostic]*5)),"arm64","15.0"))
            self.assertIn("arm64 macOS 15.0",message)
            self.assertEqual(message.count("libllvqm_LLVQM.a requires 27.3"),1)
            self.assertIn("--lean-sdk",message)
        err = Error("unrelated")
        self.assertIs(macos.explain(err,"arm64","15.0"),err)


class Native(unittest.TestCase):
    def test_relocated_library_and_trace(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp).resolve()
            inputs, profile, directory = builder.compile_fixture(base/"common")
            self.assertFalse(Path(directory).exists())
            self.assertEqual(builder.relink_inputs(base/"raw",inputs),profile)
            target = hosts.machine()
            sdk = Path(builder.command(ROOT,"lean","--print-prefix"))
            row,_ = builder.link(base/"common",base/"build",inputs,target,sdk,"L1H1","first")
            image = row["executable"]
            with self.assertRaisesRegex(ValueError,"retained flags"):
                hosts.verify_index(image["image"],image["index"],target,"L1H0")
            app = base/"isolated/app"
            app.parent.mkdir()
            shutil.copyfile(base/"build/app",app)
            self.assertEqual(hosts.inspect_app(app,target,"L1H1"),image)
            app.chmod(0o500)
            observations = hosts.exercise(app,image["index"],[])
            self.assertEqual([x["result"]["bits"] for x in observations],
                             [[False,False,False],[True,True,False],[False,True,True],[True,False,True]])
            result = deepcopy(observations[0]["result"])
            calls = [e for e in result["events"] if e["kind"]=="host"]
            calls[0]["out"],calls[1]["out"] = calls[1]["out"],calls[0]["out"]
            with self.assertRaisesRegex(ValueError,"invocation order"):
                hosts.validate_trace(result,image["index"],*hosts.CASES[0])
            retry = base/"portable/app"
            retry.parent.mkdir()
            row = builder.portable_link(base/"common",retry,target,sdk)
            self.assertEqual(row["minimal"],(sdk/"lib/lean"/macos.host_aot.MINIMAL_INIT).is_file())
            result, = hosts.exercise(retry,row["executable"]["index"],[])
            self.assertEqual(result["resumes"], 10)
