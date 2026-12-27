"""LLVM full LTO must leave both logical decisions and native observations intact."""
from hashlib import sha256
import json
from pathlib import Path
import shlex

from llvqm import executable, host_lto
from llvqm.core import Error, ROOT
from llvqm.debug_info import read_info, sidecar
from test_driver import EX, LINK, Project


class Native(Project):
    def build(self, *args, modules, name="full", tool=LINK):
        app = self.root/name
        saved = self.root/(name+".temps")
        flags = ["-g", "-save-temps", *args, "-fhost-lto", "-o", name]
        plan = self.cli("-###", *flags, tool=tool).stderr
        self.assertFalse(app.exists() or saved.exists())
        self.assertNotIn("host-lto verified", plan)
        actual = self.cli("-v", *flags, tool=tool).stderr
        index = executable.read_index(app)
        self.assertTrue(index["optimization"]["hostLto"])
        self.assertIn("host-lto verified", actual)
        for log in [plan, actual]:
            selection, = [shlex.split(line) for line in log.splitlines() if line.startswith(" host-lto full ")]
            self.assertEqual(selection[2:], [index["target"]["os"], index["target"]["cpu"], *modules])
            commands = [shlex.split(line) for line in log.splitlines() if " -flto=full " in line]
            self.assertEqual(len(commands), len(modules)+1)
            self.assertTrue(all("-c" in row for row in commands[:-1]))
            self.assertIn("-Xlinker", commands[-1])
            self.assertNotIn("linked.bc", " ".join(commands[-1]))
        receipt = json.loads((saved/"host-lto.json").read_bytes())
        self.assertEqual((receipt["schema"], receipt["mode"]), ("llvqm.host-lto/1", "full"))
        self.assertEqual([row["module"] for row in receipt["inputs"]], modules)
        for row in [*receipt["inputs"], receipt["output"]]:
            data = (saved/row["file"]).read_bytes()
            self.assertEqual(row["sha256"], sha256(data).hexdigest())
            if row in receipt["inputs"]:
                self.assertIn(data[:4], [b"BC\xc0\xde", b"\xde\xc0\x17\x0b"])
                self.assertTrue(any(Path(arg).name == row["file"] for arg in commands[-1]))
            else:
                self.assertEqual(row["file"], "host-lto.o")
                self.assertIn(data[:4], [b"\xcf\xfa\xed\xfe", b"\x7fELF"])
        return saved

    def assert_same_logical(self, app, plain, paths):
        left, right = read_info(app), read_info(plain)
        for key in ("ir", "locations", "changes"):
            self.assertEqual(left[key], right[key])
        a, b = executable.read_index(app), executable.read_index(plain)
        self.assertTrue(a["optimization"].pop("hostLto"))
        self.assertFalse(b["optimization"].pop("hostLto"))
        self.assertEqual(a, b)
        for name in paths:
            self.assertEqual((self.root/(app.name+".temps")/name).read_bytes(),
                             (self.root/(plain.name+".temps")/name).read_bytes())
        self.assertFalse((self.root/(plain.name+".temps")/"host-lto.json").exists())

    def test_qir_parts_reach_linker_separately(self):
        src = EX/"qlink"
        self.cli("-c", "-g", src/"Prepare.llq", src/"Read.llq")
        args = ["-O1", "Prepare.oq", "Read.oq", "--stage", "prep", "--entry", "outputPair"]
        self.cli("-g", "-save-temps", *args, "-fhost-lto", "-fno-host-lto", "-o", "plain")
        saved = self.build("-fno-host-lto", *args, tool=ROOT/"bin/llvqm",
                           modules=["host.c", "part0.qir", "part1.qir"])
        self.assertTrue((saved/"linked.bc").stat().st_size)
        self.assert_same_logical(self.root/"full", self.root/"plain",
                                 ["part0.optimized.llqir", "part1.optimized.llqir", "part0.qir", "part1.qir"])
        for name in ("full", "plain"):
            for samples, bits in [(".25,.75", "11"), (".75,.25", "00")]:
                self.assertEqual(self.cli("--samples", samples, tool=self.root/name).stdout, bits+"\n")

    def test_host_calls_and_stops(self):
        src = EX/"qlink/host"
        self.cli("-c", "-g", src/"Hit.llq", src/"Decide.lean")
        self.cli("rcs", "libdecisions.aq", "Decide.oq", tool=ROOT/"bin/qar")
        (self.root/"Decide.oq").unlink()
        args = ["-Og", "-flto", "Hit.oq", "-L.", "-ldecisions"]
        self.cli("-g", "-save-temps", *args, "-o", "plain", tool=LINK)
        self.build(*args, modules=["Hit", "Decide", "LLVQMHostMain"])
        self.assertTrue(executable.read_index(self.root/"full")["optimization"]["lto"])
        self.assert_same_logical(self.root/"full", self.root/"plain",
                                 ["checked.host.json", "optimized.host.json", "opt-trace.json", "units.json"])
        results = [json.loads(self.cli("--inputs", '{"want":true}', "--samples", ".75,.25",
                                       "--trace-limit", "12", tool=self.root/name).stdout)
                   for name in ("full", "plain")]
        self.assertEqual(results[0], results[1])
        self.assertEqual([e["index"] for e in results[0]["events"] if e["kind"] == "host"], [4, 9])
        self.assertEqual([e["index"] for e in results[0]["events"] if e["kind"] == "measure"], [2, 7])

    def test_portable_driver(self):
        self.build(EX/"first-hit-v2.llqir", modules=["LLVQMHostMain"], name="with space,and comma/app")
        self.assertEqual(self.cli("--inputs", '{"want":true}', "--samples", ".25",
                                  tool=self.root/"with space,and comma/app").stdout, "1\n")

    def test_missing_linker_preserves_previous_outputs(self):
        self.env["LLVQM_LTO_LINKER"] = str(self.root/"missing-linker")
        app = self.root/"keep"
        app.write_bytes(b"previous binary")
        sidecar(app).write_bytes(b"previous debug info")
        for src in [EX/"bell.llq", EX/"first-hit-v2.llqir"]:
            with self.subTest(src=src):
                failed = self.cli("-g", "-save-temps", "-fhost-lto", src, "-o", app, error="missing-linker")
                self.assertIn("target linker", failed.stderr)
                self.assertIn("-fno-host-lto", failed.stderr)
                self.assertEqual(app.read_bytes(), b"previous binary")
                self.assertEqual(sidecar(app).read_bytes(), b"previous debug info")
                self.assertFalse((self.root/"keep.temps").exists())
        self.cli("-fhost-lto", "-march=h2", EX/"bell.llq", "-o", app, error="host executable")
        self.cli("-fhost-lto", "-S", EX/"bell.llq", error="host executable")

    def test_require_native_product(self):
        target = executable.Target.select()
        with self.assertRaisesRegex(Error, "did not produce"):
            host_lto.finish_qir(self.root, 1, target, None)
        (self.root/"host-lto.o").write_bytes(b"BC\xc0\xde")
        with self.assertRaisesRegex(Error, "native object"):
            host_lto.finish_qir(self.root, 1, target, None)
