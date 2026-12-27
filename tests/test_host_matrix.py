"""Checks for the reproducible build and transfer protocol."""
from copy import deepcopy
from pathlib import Path
import shutil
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
