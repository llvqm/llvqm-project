"""Compare the Rust linker and the reference driver at the private and public boundaries."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from llvqm import executable, host_aot, qir, qlink
from llvqm.core import ROOT
from llvqm.debug_info import read_info
from test_driver import CLI, LINK, Project
import test_host_lto

HELPER = ROOT / "native/qlink/target/debug/llvqm-link"
EXAMPLES = ROOT / "examples/qlink"
SOURCES = ("host.c", "part0.qir", "part1.qir", "index.json")
PORTABLE = ROOT/"examples/first-hit-v2.llqir"


def snapshot(folder):
    return {p.relative_to(folder): p.read_bytes() for p in folder.rglob("*") if p.is_file()}


@unittest.skipUnless(HELPER.is_file(), "build native/qlink/Cargo.toml first")
class RustDriver(Project):
    def setUp(self):
        super().setUp()
        self.env["LLVQM_RUST_LINKER"] = str(HELPER)

    def compare_control(self, args, units, tool):
        flags = [*args, "-g", "-save-temps"]
        preview = self.cli("--linker=rust", "-###", *flags, "-o", "candidate", tool=tool).stderr
        self.assertIn("llvqm-link preview control/2", preview)
        self.assertFalse((self.root/"candidate.temps").exists())
        self.assertFalse((self.root/"candidate").exists())
        self.cli("--linker=python", *flags, "-o", "reference", tool=tool)
        log = self.cli("--linker=rust", "-v", *flags, "-o", "candidate", tool=tool).stderr
        self.assertIn("llvqm-link build control/2", log)
        self.assertIn("-O2 -ffp-contract=off", log)
        saved = self.root/"candidate.temps"
        self.assertEqual(json.loads((saved/"units.json").read_bytes()), units)
        self.assertTrue(snapshot(saved) == snapshot(self.root/"reference.temps"))
        index = executable.read_index(self.root/"reference")
        self.assertEqual(index["abi"]["runtime"], "control/2")
        executable.verify(self.root/"candidate", index)
        self.assertEqual(read_info(self.root/"candidate")["locations"],
                         read_info(self.root/"reference")["locations"])
        if index["hosts"]:
            self.assertEqual(index["hosts"], [dict(module=["Decide"], name="decideHit", out="v6")])
            for text in (log, preview):
                self.assertIn("leanc out/unit0.o out/unit1.o out/unit2.o", text)
                self.assertNotIn(host_aot.MINIMAL_INIT, text)
        else:
            self.assertIn("-ffp-contract=off in/unit0.c", log)
            self.assertNotIn("out/unit0.o", log)

        def run(name, samples, session=False):
            cmd = [self.root/name, "--inputs", '{"want":true}', "--samples", samples, "--trace-limit", "12"]
            if session:
                cmd.append("--session")
            return subprocess.check_output(cmd, input="2\n1\n1\n1\n2\n1\n1\n1\n2\n" if session else "",
                                           env={"PATH": ""}, text=True, cwd=self.root, timeout=40)

        for samples in (".25", ".75,.25"):
            self.assertEqual(run("candidate", samples), run("reference", samples))
        if index["hosts"]:
            session = run("candidate", ".75,.25", True)
            self.assertEqual(session, run("reference", ".75,.25", True))
            rows = [json.loads(line) for line in session.splitlines()]
            self.assertEqual([r["steps"] for r in rows], [2, 3, 4, 5, 7, 8, 9, 10, 12])
            events = rows[-1]["events"]
            self.assertEqual([e["index"] for e in events if e["kind"] == "host"], [4, 9])
            self.assertEqual([e["index"] for e in events if e["kind"] == "measure"], [2, 7])

    def test_archived_lean_callback(self):
        self.cli("-c", "-g", EXAMPLES/"host/Hit.llq", EXAMPLES/"host/Decide.lean")
        self.cli("rcs", "libdecisions.aq", "Decide.oq", tool=ROOT/"bin/qar")
        (self.root/"Decide.oq").unlink()
        self.compare_control(["Hit.oq", "-L.", "-ldecisions", "-Og"], ["Hit", "Decide", host_aot.RUNNER], LINK)

    def test_portable_control(self):
        self.compare_control([PORTABLE], [host_aot.RUNNER], CLI)

    def test_source_prefix_and_callback(self):
        # The frontend composes the coherent prefix before handing over C.
        sources = [EXAMPLES/"lto/HostRead.llq", EXAMPLES/"lto/Prep2.llq"]
        self.cli("--linker=rust", "-O1", "-flto", "-MD", "--stage", "prep2", *sources, "-o", "app")
        app = self.root/"app"
        self.assertFalse((self.root/"app.temps").exists())
        deps = (self.root/"app.d").read_text()
        for src in sources:
            self.assertIn(src.name, deps)
        index = executable.read_index(app)
        self.assertTrue(index["optimization"]["lto"])
        self.assertEqual([h["name"] for h in index["hosts"]], ["selectBit"])
        for keep in (False, True):
            p = self.cli("--inputs", json.dumps({"keep": keep}), "--samples", ".25,.9", "--trace-limit", "20",
                         tool=app)
            trace = json.loads(p.stdout)
            self.assertEqual(trace["bits"], [True, keep])
            self.assertEqual([e["out"] for e in trace["events"] if e["kind"] == "host"], [index["hosts"][0]["out"]])

    def test_explicit_selection_and_unsupported_modes(self):
        self.env["LLVQM_RUST_LINKER"] = str(self.root/"missing")
        self.cli("--linker=rust", "-###", PORTABLE, tool=LINK, error="Rust linker unavailable")
        self.cli("--linker=rust", "-###", "-fhost-lto", PORTABLE, tool=LINK, error="Rust linker unavailable")
        self.cli("--linker=rust", "-S", "-###", EXAMPLES/"Bell.llq", error="requires a host executable link")
        self.cli("--linker=rust", "-###", "-march=h2", PORTABLE, tool=LINK, error="requires a host executable link")
        for flags in ([], ["--linker=python"], ["-S", "--stage", "qir"]):
            log = self.cli("-###", *flags, EXAMPLES/"Bell.llq").stderr
            self.assertNotIn("llvqm-link", log)
        self.assertEqual(list(self.root.iterdir()), [])

    def test_target_sdk_preview_and_checks(self):
        native = executable.Target.select().cpu
        sdk = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        if sys.platform != "darwin":
            args = ["--linker=rust", "-arch", native, "-fhost-lto", PORTABLE, "-o", "app"]
            for flags in (["--lean-sdk", sdk], ["-mmacosx-version-min=15.0"]):
                self.cli(*args, *flags, error="requires macOS")
                self.cli("-###", *args, *flags, error="requires macOS")
            log = self.cli("-###", *args).stderr
            self.assertIn("llvqm-link preview control/2", log)
            self.assertNotIn("xcrun", log)
            self.assertEqual(list(self.root.iterdir()), [])
            return

        other = "x86_64" if native == "arm64" else "arm64"
        args = ["--linker=rust", "-arch", other, "-mmacosx-version-min=15.0", "-fhost-lto", PORTABLE, "-o", "app"]
        self.cli(*args, error="missing target Lean SDK")
        self.cli(*args, "--lean-sdk", sdk, error=f"expected macOS SDK for {other}")
        log = self.cli("-###", *args, "--lean-sdk", "unavailable").stderr
        self.assertIn(f"xcrun --sdk macosx clang -arch {other} -mmacosx-version-min=15.0", log)
        self.assertIn("unavailable/lib/lean/libInit.a", log)
        self.assertNotIn("unavailable/bin/", log)
        self.assertEqual(list(self.root.iterdir()), [])
        for cpu, path in [(native, sdk), (other, os.getenv("CROSS_SDK"))]:
            if path:
                app = self.root/cpu
                log = self.cli("--linker=rust", "-v", "-arch", cpu, "--lean-sdk", path,
                               "-mmacosx-version-min=15.0", "-fhost-lto", PORTABLE, "-o", app).stderr
                self.assertIn(f"host-lto verified macos {cpu}", log)
                self.assertEqual(executable.read_index(app)["target"], dict(os="macos", cpu=cpu, minimum="15.0"))
                self.assertFalse((self.root/(cpu+".temps")).exists())
                if cpu == native:
                    self.assertEqual(self.cli("--inputs", '{"want":true}', "--samples", ".25", tool=app).stdout, "1\n")

    def test_failures_preserve_public_outputs(self):
        args = ["--linker=rust", "-v", "-g", "-MD", "-save-temps", PORTABLE, "-o", "app"]
        self.cli("--linker=rust", "-g", PORTABLE, "-o", "app")
        (self.root/"app.d").write_text("old")
        (self.root/"app.temps").mkdir()
        (self.root/"app.temps/previous").write_text("old")
        leanc = self.root/"leanc"
        leanc.write_text("#!/bin/sh\necho 'failed leanc' >&2\nexit 17\n")
        leanc.chmod(0o755)
        self.env["PATH"] = str(self.root) + os.pathsep + self.env["PATH"]
        before = snapshot(self.root)
        fail = self.cli(*args, error="failed leanc")
        self.assertIn("llvqm-link link", fail.stderr)
        self.assertEqual(snapshot(self.root), before)
        fake = self.root/"broken linker"
        self.env["LLVQM_RUST_LINKER"] = str(fake)
        for reply, error in [
            ("{", "invalid JSON"),
            ('{"schema":"llvqm.link-result/1","status":"ok","program":"../app","artifacts":[]}',
             "unexpected output files")
        ]:
            fake.write_text(f"#!/bin/sh\ncat >/dev/null\necho '{reply}'\n")
            fake.chmod(0o755)
            before = snapshot(self.root)
            self.cli(*(arg for arg in args if arg != "-v"), error=error)
            self.assertEqual(snapshot(self.root), before)


@unittest.skipUnless(HELPER.is_file(), "build native/qlink/Cargo.toml first")
class RustHostLto(test_host_lto.Native):
    """Run the reference host LTO assertions through the Rust driver."""

    def cli(self, *args, tool=CLI, **kwargs):
        if tool in (CLI, LINK) and "-c" not in args:
            self.env["LLVQM_RUST_LINKER"] = str(HELPER)
            args = ("--linker=rust", *args)
        return super().cli(*args, tool=tool, **kwargs)

    def test_require_native_product(self):
        # Simulate a successful compiler and linker with no usable receipt.
        # Even without -save-temps the previous application must survive.
        app = self.root/"keep"
        app.write_bytes(b"previous")
        leanc = self.root/"leanc"
        self.env["PATH"] = str(self.root) + os.pathsep + self.env["PATH"]
        for receipt, error in [(":", "did not produce"), ("echo invalid > out/host-lto.o", "native object")]:
            leanc.write_text("#!/bin/sh\ncase \"$*\" in\n"
                             "  *-emit-llvm*) cat >/dev/null; printf 'BC\\300\\336' > out/unit0.bc ;;\n"
                             f"  *) echo program > out/program; {receipt} ;;\nesac\n")
            leanc.chmod(0o755)
            self.cli("-fhost-lto", PORTABLE, "-o", app, tool=LINK, error=error)
            self.assertEqual(app.read_bytes(), b"previous")


class Replay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not HELPER.is_file():
            raise unittest.SkipTest("build native/qlink/Cargo.toml before running the Rust replay")
        tmp = tempfile.TemporaryDirectory(prefix="rust link ")
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        subprocess.run([ROOT/"bin/llvqm", "-c", EXAMPLES/"Prepare.llq", EXAMPLES/"Read.llq"],
                       cwd=cls.root, check=True)
        subprocess.run([ROOT/"bin/qlink", "Prepare.oq", "Read.oq", "--stage", "prep",
                        "--entry", "outputPair", "-save-temps", "-o", "pair"], cwd=cls.root, check=True)
        cls.saved = cls.root/"pair.temps"
        cls.index = json.loads((cls.saved/"index.json").read_bytes())

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="candidate 二 ", dir=self.root)
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.inputs = self.work/"in"
        self.out = self.work/"out"
        self.request = dict(schema="llvqm.link/1", action="build", target=self.index["target"],
                            input=dict(kind="qir/1", parts=2), hostLto=False, saveTemps=True,
                            verbose=True, tools=dict(clang=qir.llvm("clang"),
                                                     llvmLink=qir.llvm("llvm-link"), opt=qir.llvm("opt")))

    def stage(self):
        self.inputs.mkdir()
        for name in SOURCES:
            shutil.copyfile(self.saved/name, self.inputs/name)

    def invoke(self, error=None):
        result = subprocess.run([HELPER], input=json.dumps(self.request), text=True,
                                capture_output=True, cwd=self.work, env=qir._llvm_env(), timeout=180)
        self.assertEqual(result.stderr, "")
        doc = json.loads(result.stdout)
        self.assertEqual(doc["schema"], "llvqm.link-result/1")
        if error:
            self.assertNotEqual(result.returncode, 0, doc)
            self.assertEqual(doc["status"], "error")
            self.assertEqual(doc["error"]["phase"], error, doc)
            self.assertNotIn("program", doc)
        else:
            self.assertEqual(result.returncode, 0, doc)
        return doc

    def test_plan_and_two_part_replay(self):
        self.request["action"] = "preview"
        preview = self.invoke()
        self.assertEqual(preview["status"], "preview")
        self.assertEqual(list(self.work.iterdir()), [])
        commands = qlink._host_commands(Path("out"), 2, qlink.HOST_STAGES, True,
                                        qir.llvm, executable.Target.select())
        self.assertEqual([(j["argv"], j["stdin"]) for j in preview["jobs"]],
                         [(list(map(str, argv)), "in/"+name if name else None) for argv, name in commands])
        self.stage()
        self.request["action"] = "build"
        doc = self.invoke()
        self.assertEqual(doc["status"], "ok")
        self.assertEqual(doc["jobs"], preview["jobs"])
        expected = ["host.bc", "part0.bc", "part1.bc", "linked.bc", "linked.ll", "program.s"]
        self.assertEqual(doc["artifacts"], expected)
        self.assertEqual(doc["program"], "program")
        self.assertEqual({p.name for p in self.out.iterdir()}, {"program", *expected})
        for name in expected:
            self.assertTrue((self.out/name).read_bytes() == (self.saved/name).read_bytes(), name)
        self.assert_program()

    def test_public_qlink(self):
        args = [CLI, "qlink", "--linker=rust", "Prepare.oq", "Read.oq", "--stage", "prep",
                "--entry", "outputPair", "-save-temps", "-o", self.work/"pair"]
        env = dict(os.environ, LLVQM_RUST_LINKER=str(HELPER))
        for flag in ("-###", "-v"):
            log = subprocess.check_output([*args, flag], cwd=self.root, env=env, stderr=subprocess.STDOUT, text=True)
            self.assertIn("llvqm-link " + ("preview" if flag == "-###" else "build") + " qir/1", log)
            self.assertIn("out/host.bc out/part0.bc out/part1.bc", log)
            if flag == "-###":
                self.assertEqual(list(self.work.iterdir()), [])
        self.assertTrue(snapshot(self.work/"pair.temps") == snapshot(self.saved))
        self.assert_program(self.work/"pair")

    def test_cross_cpu_qir(self):
        other = "x86_64" if self.index["target"]["cpu"] == "arm64" else "arm64"
        env = dict(os.environ, LLVQM_RUST_LINKER=str(HELPER))
        app = self.work/"app"
        args = ["-flto", "-save-temps", "Prepare.oq", "Read.oq", "--stage", "prep",
                "--entry", "outputPair", "-o", app]
        if sys.platform == "darwin":
            target = dict(os="macos", cpu=other, minimum="15.0")
            flags = ["-mmacosx-version-min=15.0"]
        else:
            # A foreign CPU must not silently fall back to a native link.
            rejected = subprocess.run([LINK, "--linker=rust", "-arch", other, *args],
                                      cwd=self.root, env=env, capture_output=True, text=True)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("requires macOS", rejected.stderr)
            self.assertEqual(list(self.work.iterdir()), [])
            target = self.index["target"]
            flags = []
        for full in (False, True):
            subprocess.run([LINK, "--linker=rust", "-arch", target["cpu"], *flags,
                            "-fhost-lto" if full else "-fno-host-lto", *args],
                           cwd=self.root, check=True, env=env)
            index = executable.read_index(app)
            self.assertEqual(index["target"], target)
            self.assertEqual(index["optimization"]["hostLto"], full)
            self.assertTrue(index["optimization"]["lto"])
            receipt = self.work/"app.temps/host-lto.json"
            self.assertEqual(receipt.exists(), full)
            if full:
                data = json.loads(receipt.read_bytes())
                self.assertEqual(data["cpu"], target["cpu"])
                self.assertEqual([x["module"] for x in data["inputs"]], ["host.c", "part0.qir"])

    def assert_program(self, program=None):
        program = program or self.out/"program"
        executable.verify(program, self.index)
        self.assertEqual(self.index["entry"], "outputPair")
        self.assertEqual(self.index["staticInstructions"], 7)
        for row, bits in [(".25,.75", "11"), (".75,.25", "00")]:
            actual = subprocess.check_output([program, "--samples", row], text=True, timeout=10)
            self.assertEqual(actual, bits+"\n")

    def test_no_temps_and_no_overwrite(self):
        self.stage()
        self.request.update(saveTemps=False, verbose=False)
        doc = self.invoke()
        self.assertNotIn("jobs", doc)
        self.assertEqual(doc["artifacts"], [])
        self.assertEqual(list(self.out.iterdir()), [self.out/"program"])
        saved = (self.out/"program").read_bytes()
        self.invoke(error="input")
        self.assertEqual((self.out/"program").read_bytes(), saved)
        self.assert_program()

    def test_missing_and_extra_parts_before_tools(self):
        self.stage()
        self.request["tools"]["clang"] = "/no/such/clang"
        for count in (3, 1):
            self.request["input"]["parts"] = count
            self.assertEqual(self.invoke(error="input")["jobs"], [])
            self.assertFalse(self.out.exists())

    def test_invalid_qir_uses_input_order(self):
        self.stage()
        for part in ("part0.qir", "part1.qir"):
            (self.inputs/part).write_text("not LLVM IR\n")
        doc = self.invoke(error="compile")
        self.assertEqual(doc["error"]["job"], 1)
        self.assertNotEqual(doc["error"]["toolStatus"], 0)
        self.assertEqual(len(doc["jobs"]), 3)
        self.assertFalse(self.out.exists())

    def test_failed_verifier(self):
        self.stage()
        tool = self.work/"failed opt"
        tool.write_text("#!/bin/sh\necho 'verification failed' >&2\nexit 17\n")
        tool.chmod(0o755)
        self.request["tools"]["opt"] = str(tool)
        doc = self.invoke(error="verify")
        self.assertEqual(doc["jobs"][-1]["phase"], "verify")
        self.assertEqual(doc["error"]["toolStatus"], 17)
        self.assertIn("verification failed", doc["error"]["diagnostic"])
        self.assertFalse(self.out.exists())

    def test_index_disagrees_with_program(self):
        self.stage()
        (self.inputs/"index.json").write_bytes(executable.encode(dict(self.index, entry="another")))
        self.assertIn("disagrees", self.invoke(error="image")["error"]["diagnostic"])
        self.assertFalse(self.out.exists())
