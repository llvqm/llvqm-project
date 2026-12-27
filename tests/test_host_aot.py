"""Compile actual Lean callbacks, transfer C, then run a single native file."""
import json
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
import unittest

from llvqm.core import Error, ROOT
from llvqm import host_aot as host

EX = ROOT/"examples/qlink/host"


class Native(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.target = self.root/"target"
        self.target.mkdir()
        self.app = self.target/"app"

    def run_app(self, *args, stdin="", code=0, init=False):
        # Only the executable travels to the run directory.
        self.assertEqual(list(self.target.iterdir()), [self.app])
        p = subprocess.run([self.app, *args], cwd=self.target, input=stdin, text=True,
                           capture_output=True, env={"PATH": ""}, timeout=30)
        self.assertEqual(p.returncode, code, p.stderr)
        if init:
            self.assertEqual(p.stderr.splitlines(), ["init Decide", "init Shared"])
        return p

    def test_shared_host_feedback(self):
        transfer = self.root/"transferred C"
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp).resolve()
            helper, shared, entry = src/"Decide.lean", src/"Shared.lean", src/"Hit.llq"
            helper.write_text('initialize IO.eprintln "init Decide"\n' + (EX/"Decide.lean").read_text())
            shared.write_text('import Decide\ninitialize IO.eprintln "init Shared"\n')
            body = (EX/"Hit.llq").read_text()
            entry.write_text(body.replace("import Decide", "import Decide\nimport Shared"))
            # Reverse dependency order. Decide is imported directly and via Shared.
            manifest = host.generate(entry, [shared, helper], src/"generated")
            shutil.copytree(src/"generated", transfer)
        self.assertFalse(src.exists())
        self.assertEqual({p.name for p in transfer.iterdir()},
                         {"modules.json", "unit0.c", "unit1.c", "unit2.c", "unit3.c"})
        self.assertEqual(json.loads((transfer/"modules.json").read_bytes()), manifest)
        self.assertEqual([(u["module"], u["imports"]) for u in manifest["units"]],
                         [("Decide", []), ("Shared", ["Decide"]),
                          ("Hit", ["Decide", "Shared"]), (host.RUNNER, ["Hit"])])
        consumer = (transfer/"unit2.c").read_text()
        self.assertIn("l_decideHit", consumer)
        self.assertIn("initialize_Decide", consumer)
        self.assertNotIn("int main(", consumer)
        self.assertNotIn(str(src), consumer)
        self.assertIn("int main(", (transfer/"unit3.c").read_text())

        with tempfile.TemporaryDirectory() as tmp:
            archive = Path(tmp)/host.ARCHIVE.name
            shutil.copyfile(host.ARCHIVE, archive)
            linked = Path(tmp)/"linked"
            host.link(transfer, linked, archive=archive)
            shutil.copy2(linked, self.app)
        if sys.platform == "darwin":
            libs = subprocess.check_output(["otool", "-L", self.app], text=True)
            for line in libs.splitlines()[1:]:
                self.assertTrue(line.strip().startswith(("/usr/lib/", "/System/Library/")), line)
            info = subprocess.check_output(["otool", "-l", self.app], text=True)
            self.assertNotIn("minos 99.0", info)
            sdk = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()
            other = "x86_64" if platform.machine() == "arm64" else "arm64"
            wrong = subprocess.run([sys.executable, ROOT/"ci/check_host_macos.py", transfer,
                                    "--sdk", sdk, "--arch", other, "-o", self.app],
                                   capture_output=True, text=True)
            self.assertNotEqual(wrong.returncode, 0)
            self.assertIn("expected macOS SDK for " + other, wrong.stderr)
        elif sys.platform == "linux":
            libs = subprocess.check_output(["ldd", self.app], text=True)
            self.assertNotIn("not found", libs)
            self.assertNotRegex(libs.lower(), "lib(lean|python|llvqm)")

        inputs = ["--inputs", '{"want":true}']
        args = [*inputs, "--samples", ".75,.25"]
        self.assertEqual(self.run_app(*args, init=True).stdout, "0\n")
        self.assertEqual(self.run_app(*inputs, "--samples", ".25", init=True).stdout, "1\n")
        trace = [*args, "--trace-limit", "12"]
        result = json.loads(self.run_app(*trace, init=True).stdout)
        self.assertEqual((result["bits"], result["draws"], result["steps"]), ([False], 2, 12))
        self.assertEqual([e["index"] for e in result["events"] if e["kind"] == "host"], [4, 9])
        self.assertEqual([e["index"] for e in result["events"] if e["kind"] == "measure"], [2, 7])
        seeded = []
        for seed in [0, 2**64]:
            event = self.run_app(*inputs, "--seed", str(seed), "--trace-limit", "12", init=True)
            seeded.append(json.loads(event.stdout))
        self.assertEqual(seeded[0], seeded[1])
        self.assertEqual([e["sample"] for e in seeded[0]["events"] if e["kind"] == "measure"],
                         [.8833108082136426, .43152799704850997])
        resumed = self.run_app(*trace, "--session", stdin="2\n1\n1\n1\n2\n1\n1\n1\n2\n", init=True)
        states = list(map(json.loads, resumed.stdout.splitlines()))
        self.assertEqual([s["steps"] for s in states], [2, 3, 4, 5, 7, 8, 9, 10, 12])
        self.assertEqual(states[-1], result)
        limited = self.run_app(*trace, "--max-steps", "4", code=3)
        self.assertFalse(limited.stdout)
        self.assertEqual(json.loads(limited.stderr.splitlines()[-1])["status"], "step_limit")
        self.assertIn("missing input", self.run_app(code=1).stderr)
        self.assertIn("samples", self.run_app(*inputs, "--samples", "1", code=1).stderr)

        before = self.app.stat()
        with self.assertRaisesRegex(Error, "missing LLVQM static library"):
            host.link(transfer, self.app, archive=self.root/"missing.a")
        modified = dict(manifest, units=list(reversed(manifest["units"])))
        (transfer/"modules.json").write_text(json.dumps(modified))
        with self.assertRaisesRegex(Error, "invalid host dependency order"):
            host.link(transfer, self.app)
        (transfer/"modules.json").write_text(json.dumps(manifest))
        (transfer/"unit0.c").rename(self.root/"unit0.c")
        with self.assertRaisesRegex(Error, "missing generated C for Decide"):
            host.link(transfer, self.app)
        (transfer/"unit0.c").write_text("changed")
        with self.assertRaisesRegex(Error, "generated C mismatch for Decide"):
            host.link(transfer, self.app)
        self.assertEqual(self.app.stat().st_mtime_ns, before.st_mtime_ns)
        self.assertEqual(self.run_app(*args, init=True).stdout, "0\n")

    def test_classical_host(self):
        transfer = self.root/"generated"
        host.generate(ROOT/"examples/host-v2.llc", [], transfer)
        host.link(transfer, self.app)
        for n, expected in [(25, "1"), (29, "0"), (2**80 + 2, "1")]:
            p = self.run_app("--inputs", json.dumps({"n": str(n)}))
            self.assertEqual(p.stdout, expected + "\n")
        self.assertIn("classical", self.run_app("--samples", "0", code=1).stderr)

    def test_module_identity_and_relocation(self):
        def generate(name, invert=False):
            dest = self.root/name
            with tempfile.TemporaryDirectory() as tmp:
                src = Path(tmp)/("別のパス " + name)
                shutil.copytree(EX, src)
                helper = src/"Decide.lean"
                if invert:
                    helper.write_text(helper.read_text().replace("want == bit", "want != bit"))
                host.generate(src/"Hit.llq", [helper], dest)
            return dest

        first = generate("build 1")
        second = generate("build 2")
        self.assertEqual({p.name: p.read_bytes() for p in first.iterdir()},
                         {p.name: p.read_bytes() for p in second.iterdir()})
        opposite = generate("build 3", invert=True)
        self.assertNotEqual((first/"unit0.c").read_bytes(), (opposite/"unit0.c").read_bytes())
        for directory, expected in [(first, "0\n"), (opposite, "1\n")]:
            host.link(directory, self.app)
            result = self.run_app("--inputs", '{"want":true}', "--samples", ".75,.25")
            self.assertEqual(result.stdout, expected)
