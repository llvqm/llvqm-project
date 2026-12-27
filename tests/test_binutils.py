"""Offline readers never elaborate a definition or launch the inspected program."""
from contextlib import redirect_stdout
from io import StringIO
import json
import shutil
import sys
from unittest.mock import patch
import zipfile

from llvqm import binutils, executable, objects
from llvqm.core import ROOT
from llvqm.debug_info import sidecar
from test_driver import EX, LINK, Project

NM, DUMP, SIZE, STRIP, QAR = (ROOT/"bin"/tool for tool in ("qnm", "qobjdump", "qsize", "qstrip", "qar"))
HOST = EX/"qlink/host"


class Reader(Project):
    def report(self, tool, *files):
        doc = json.loads(self.cli("--json", *files, tool=tool).stdout)
        self.assertEqual(doc["schema"], f"llvqm.{tool.name}/1")
        self.assertEqual([f["file"] for f in doc["files"]], list(map(str, files)))
        return doc["files"]


class Tools(Reader):
    def test_no_initializers_or_sdk(self):
        marker = self.root/"loaded"
        (self.root/"Decide.lean").write_text('initialize IO.FS.writeFile "loaded" "yes"\n'
                                             + (HOST/"Decide.lean").read_text())
        retry = (EX/"first-hit-v2.llq").read_text().partition("#run")[0].replace("firstHit", "retry")
        (self.root/"Feedback.llq").write_text(retry.replace("llq 2\n", "llq 2\nimport Decide\n") + """
control def classifyResult (b : Bool) : Bool := do
  let r ← host decideHit true b
  return r
""")
        self.cli("-c", "-g", "Feedback.llq", "Decide.lean")
        self.cli("rcs", "libFeedback.aq", "Feedback.oq", "Decide.oq", tool=QAR)
        for name in ("Feedback.llq", "Decide.lean", "Decide.oq"):
            (self.root/name).unlink()
        marker.unlink(missing_ok=True)
        lib = self.root/"libFeedback.aq"
        with patch("subprocess.Popen", side_effect=AssertionError("no Lean or compiler calls")), redirect_stdout(StringIO()):
            for tool in (NM, SIZE, DUMP):
                binutils.command(tool.name, ["--json", str(lib), str(self.root/"Feedback.oq")])
            binutils.command(STRIP.name, [str(lib), "-o", str(self.root/"libcopy.aq")])
        row, = self.report(NM, "libFeedback.aq")
        definitions = {s["name"]: s["type"] for s in row["symbols"] if s["kind"] == "control"}
        self.assertEqual(definitions, dict(retry="Bool → Bool", classifyResult="Bool → Bool"))
        host, = [s for s in row["symbols"] if s["kind"] == "host"]
        self.assertEqual(host, dict(name="decideHit", kind="host", module=["Decide"],
                                   caller="classifyResult", type="Bool → Bool → Bool"))
        # The same archive can be inspected after moving the launcher and Python
        # package without any Lean modules, compiler, SDK, or source code.
        toolroot = self.root/"offline"
        for rel in ("lakefile.toml", ".lake/build/bin/llvqm", ".lake/build/bin/llvqm-checker",
                    "bin/llvqm", "bin/qnm", "bin/qobjdump", "bin/qsize", "bin/qstrip"):
            (toolroot/rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT/rel, toolroot/rel)
        shutil.copytree(ROOT/"python", toolroot/"python", ignore=shutil.ignore_patterns("__pycache__"))
        self.env = dict(PATH="/usr/bin:/bin", HOME=str(self.root), LLVQM_PYTHON=sys.executable)
        self.assertEqual(self.report(toolroot/"bin/qnm", "libFeedback.aq"), [row])
        self.cli("libFeedback.aq", "-g", "-o", "shipped/libFeedback.aq", tool=toolroot/"bin/qstrip")
        copy = self.root/"shipped/libFeedback.aq"
        self.assertEqual((self.root/"libcopy.aq").read_bytes(), copy.read_bytes())
        before, after = self.report(toolroot/"bin/qobjdump", lib, copy)
        self.assertEqual([r["module"] for r in after["members"]], [["Decide"], ["Feedback"]])
        for old, new in zip(before["members"], after["members"], strict=True):
            self.assertEqual(old["index"], new["index"])
            self.assertNotEqual(old["digest"], new["digest"])
            self.assertEqual(old["linkDigest"], new["linkDigest"])
            self.assertEqual(new["linkDigest"], new["digest"])
            self.assertGreater(old["debugPathBytes"], 0)
            self.assertEqual(new["debugPathBytes"], 0)
        info, ir = self.report(toolroot/"bin/qsize", lib, EX/"parity-v2.llcir")
        self.assertNotIn("staticInstructions", info)
        self.assertEqual(info["bytes"], lib.stat().st_size)
        self.assertEqual(info["generatedCBytes"], sum(r["index"]["c"]["size"] for r in after["members"]))
        self.assertEqual(ir["staticInstructions"], 7)
        self.assertFalse(marker.exists())

    def test_classical_and_quantum_ir(self):
        self.cli("-S", "-g", EX/"feedback.llq")
        self.cli("-S", EX/"parity.llc")
        report = self.report(SIZE, "parity.llcir", "feedback.llqir", EX/"parity-v2.llcir", EX/"first-hit-v2.llqir")
        irs = self.report(DUMP, *(f["file"] for f in report))
        self.assertEqual([r["format"] for r in irs], ["llvqm.ir/1"]*2 + ["llvqm.ir/2"]*2)
        self.assertEqual(report[0]["staticInstructions"], 1)
        for r, info in zip(report, irs, strict=True):
            ir = json.loads((self.root/r["file"]).read_bytes())
            self.assertEqual(ir, info["ir"])
            self.assertEqual(r["staticInstructions"], sum(1+len(b["ops"]) for b in ir["blocks"]))
        text = self.cli("feedback.llqir", "parity.llcir", EX/"first-hit-v2.llqir", tool=DUMP).stdout
        for label in ("br m", "return [true]", "%bit = measure q[0]", "br %hit", "block 1(%w : Bool"):
            self.assertIn(label, text)
        src, copy = self.root/"feedback.llqir", self.root/"release/feedback.llqir"
        original = sidecar(src).read_bytes()
        self.cli("-o", copy, "--strip-debug", src, tool=STRIP)
        self.assertEqual(src.read_bytes(), copy.read_bytes())
        self.assertEqual(sidecar(src).read_bytes(), original)
        self.assertFalse(sidecar(copy).exists())
        self.cli(src, tool=NM, error="Use qobjdump")
        self.cli(EX/"feedback.llq", tool=DUMP, error="unsupported")
        self.cli("-o", sidecar(src), src, tool=STRIP, error="separate output")
        self.assertEqual(sidecar(src).read_bytes(), original)
        malformed = self.root/"invalid.llqir"
        malformed.write_text('{"format":"llvqm.ir/1","format":"llvqm.ir/2"}')
        for tool in (DUMP, SIZE):
            self.assertFalse(self.cli(src, malformed, "--json", tool=tool, error="duplicate JSON").stdout)
        self.cli(malformed, "-o", copy, tool=STRIP, error="duplicate JSON")
        self.assertEqual(src.read_bytes(), copy.read_bytes())
        sidecar(copy).write_text("unrelated")
        self.cli(src, "-o", copy, tool=STRIP, error="unrelated debug file")
        self.assertEqual(sidecar(copy).read_text(), "unrelated")
        sidecar(copy).write_bytes(original)
        self.cli(src, "-o", copy, tool=STRIP)
        self.assertFalse(sidecar(copy).exists())
        self.assertEqual(sidecar(src).read_bytes(), original)

    def test_sparse_labels_and_nonterminating_ir(self):
        ir = json.loads((EX/"first-hit-v2.llqir").read_bytes())
        begin, loop, finish = ir["blocks"]
        finish["id"] = 42
        finish["term"] = dict(op="fail", message="unreached")
        loop["term"]["one"]["target"] = 42
        loop["term"]["cond"] = dict(bool=False)
        begin["ops"] = [dict(op="gate", name="rz", wires=[0], angles=["pi/2"]),
                        dict(op="barrier", wires=[0]), dict(op="reset", wire=0)]
        ir["blocks"] = [loop, finish, begin]
        path = self.root/"retry.llqir"
        path.write_text(json.dumps(ir))
        text = self.cli(path, tool=DUMP).stdout
        for label in ("entry block 0", "br false one block 42", 'fail "unreached"',
                      "reset q[0]", "barrier q[0]", "rz(pi/2) q[0]"):
            self.assertIn(label, text)
        row, = self.report(SIZE, path)
        self.assertEqual(row["staticInstructions"], 10)
        self.cli(path, "-o", "wrong.llcir", tool=STRIP, error="suffix")

    def test_references_and_failures_are_atomic(self):
        self.cli("-c", EX/"qlink/Bell.llq", EX/"qlink/Prepare.llq")
        defs = self.cli("Bell.oq", tool=NM).stdout
        self.assertIn("D bell", defs)
        self.assertIn("U prepare  [Prepare]  used by bell", defs)
        src = self.root/"Bell.oq"
        raw = src.read_bytes()
        output = self.root/"out.oq"
        self.cli(src, "-o", output, tool=STRIP)
        self.assertEqual(output.read_bytes(), raw)
        alias = self.root/"link.oq"
        alias.hardlink_to(src)
        self.cli(src, "-o", alias, tool=STRIP, error="separate output")
        self.cli(src, "-o", src, tool=STRIP, error="separate output")
        self.assertEqual(src.read_bytes(), raw)
        old = b"previous"
        output.write_bytes(old)
        invalid = self.root/"invalid.oq"
        pos = raw.rindex(objects._MAGIC) + objects._HEADER.size
        future = objects._seal(raw.replace(b"llvqm.oq/1", b"llvqm.oq/2"), pos)
        abi = objects._seal(raw.replace(b"llvqm.abi/1", b"llvqm.abi/9"), pos)
        for value, msg in ((raw[:-1], "SHA-256"), (raw.replace(objects._MAGIC, b"x"*16), "unsupported"),
                           (future, "unsupported .oq schema"), (abi, "unsupported ABI schema")):
            invalid.write_bytes(value)
            for tool in (NM, SIZE, DUMP):
                self.cli(invalid, tool=tool, error=msg)
            self.cli(invalid, "-o", output, tool=STRIP, error=msg)
            self.assertEqual(output.read_bytes(), old)
        # A member whose own checksums are correct can still have the wrong module name.
        lib = self.root/"libbad.aq"
        member = "objects/Fake.oq"
        with zipfile.ZipFile(lib, "w") as z:
            z.writestr(member, raw)
            z.writestr("manifest.json", json.dumps(dict(schema="llvqm.aq/1", modules=[
                dict(module=["Fake"], path=member, digest=objects.digest(raw))])))
        self.cli(lib, tool=SIZE, error="archive module disagrees")
        target = self.root/"out.aq"
        target.write_bytes(old)
        self.cli(lib, "-o", target, tool=STRIP, error="archive module disagrees")
        self.assertEqual(target.read_bytes(), old)

    def test_repackaged_c_does_not_match_the_consumer(self):
        self.cli("-c", "-g", HOST/"Decide.lean")
        self.cli("rcs", "liboriginal.aq", "Decide.oq", tool=QAR)
        self.cli("-c", HOST/"Hit.llq", "-loriginal")
        self.cli("Hit.oq", "--check-abi", "-loriginal", tool=LINK)
        # Change only generated C, then refresh its size-preserving digest,
        # the enclosing object checksum and both archive checksums.
        path = self.root/"Decide.oq"
        before = objects.Object.read(path)
        data = path.read_bytes()
        changed = before.c.replace(b" == 0)", b" != 0)", 1)
        self.assertNotEqual(changed, before.c)
        data = data.replace(before.c, changed)
        data = data.replace(before.index["c"]["digest"].encode(), objects.digest(changed).encode())
        path.write_bytes(objects._seal(data, data.rindex(objects._MAGIC) + objects._HEADER.size))
        after = objects.Object.read(path)
        self.assertEqual(after.index["abi"], before.index["abi"])
        self.assertEqual(after.index["declarations"], before.index["declarations"])
        self.assertNotEqual(after.link_digest, before.link_digest)
        self.cli("rcs", "libnew.aq", "Decide.oq", tool=QAR)
        self.cli("libnew.aq", "-o", "libshipped.aq", tool=STRIP)
        doc, = self.report(DUMP, "libshipped.aq")
        self.assertEqual(doc["members"][0]["digest"], after.link_digest)
        path.unlink()
        previous = self.root/"app"
        previous.write_text("keep")
        for flags in (["--check-abi"], ["-o", previous]):
            p = self.cli("Hit.oq", "-lshipped", *flags, tool=LINK, error="ABI import mismatch for Decide")
            for fragment in ("Hit → Decide", "rebuild Hit.oq", before.link_digest, after.link_digest):
                self.assertIn(fragment, p.stderr)
            self.assertEqual(previous.read_text(), "keep")


class Native(Reader):
    def test_early_consumer_and_runtime(self):
        self.cli("-c", "-g", HOST/"Decide.lean")
        self.cli("rcs", "libdebug.aq", "Decide.oq", tool=QAR)
        self.cli("-c", "-g", HOST/"Hit.llq", "-ldebug")
        before = {n: (self.root/n).read_bytes() for n in ("Decide.oq", "Hit.oq", "libdebug.aq")}
        for src, dst in (("Decide.oq", "release/Decide.oq"), ("libdebug.aq", "libplain.aq")):
            self.cli("-o", dst, src, tool=STRIP)
        original = objects.Object.read(self.root/"Decide.oq")
        self.assertEqual((self.root/"release/Decide.oq").read_bytes(), original.core)
        for flags in (["-ldebug", "-lplain"], ["-lplain", "-ldebug"], ["-lplain"], ["-Irelease"]):
            abi = json.loads(self.cli("--check-abi", "Hit.oq", *flags, tool=LINK).stdout)
            provider, = [r for r in abi["objects"] if r["manifest"]["module"] == ["Decide"]]
            self.assertEqual(provider["linkDigest"], original.link_digest)
            self.assertEqual(provider["digest"], original.digest if len(flags) == 2 else original.link_digest)
        for i, flags in enumerate((["-lplain"], ["-Irelease"])):
            app = self.root/"linked"
            self.cli("Hit.oq", *flags, "-g", "-o", app, tool=LINK)
            index = executable.read_index(app)
            result = self.cli("--inputs", '{"want":true}', "--samples", ".75,.25", tool=app)
            self.assertEqual(result.stdout, "0\n")
            if i:
                self.assertEqual(index, expected)
            expected = index
        for name, data in before.items():
            self.assertEqual((self.root/name).read_bytes(), data)
        copy = self.root/"release/app"
        debug = sidecar(app).read_bytes()
        self.cli(app, "-o", "-", tool=STRIP, error="regular output file")
        self.cli(app, "-o", copy, tool=STRIP)
        self.assertEqual(self.cli("--inputs", '{"want":true}', "--samples", ".25", tool=copy).stdout, "1\n")
        self.assertFalse(sidecar(copy).exists())
        self.assertEqual(sidecar(app).read_bytes(), debug)
        copy.chmod(0o600)
        with patch("subprocess.Popen", side_effect=AssertionError("cannot run application")), redirect_stdout(StringIO()):
            for tool in (NM, SIZE, DUMP):
                binutils.command(tool.name, [str(copy)])
        symbols, = self.report(NM, copy)
        self.assertEqual(symbols["symbols"], [dict(kind="entry", name="firstHit")])
        doc, = self.report(DUMP, copy)
        self.assertEqual(doc["index"], expected)
        size, = self.report(SIZE, copy)
        self.assertEqual(size["staticInstructions"], 7)
        self.assertEqual(size["bytes"], copy.stat().st_size)
        # Corrupt just the retained index, then try to replace an existing file.
        with copy.open("r+b") as f:
            pos = f.read().index(executable.encode(expected))
            f.seek(pos)
            f.write(b"!")
        previous = self.root/"keep"
        previous.write_text("keep")
        for tool in (NM, SIZE, DUMP):
            self.cli(copy, tool=tool, error="checksum mismatch")
        self.cli(copy, "-o", previous, tool=STRIP, error="checksum mismatch")
        self.assertEqual(previous.read_text(), "keep")
