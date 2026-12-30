"""End-to-end native driver checks, with only the selected lean on PATH."""
import hashlib
import json
import os
from pathlib import Path
import random
import subprocess
import tempfile
import unittest

from llvqm.core import DRIVER, ROOT

EX = ROOT / "examples"


class NativeDriver(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="native driver ")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin/lean"
        (self.root / "lean").symlink_to(lean)
        self.env = dict(PATH=str(self.root), HOME=str(self.root), LEAN_SYSROOT="/absent",
                        LEAN_PATH="/absent", LLVQM_PYTHON="/absent", LLVQM_OUTPUT="/absent")

    def invoke(self, *args, text=None, status=0):
        result = subprocess.run([DRIVER, *args], cwd=self.root, env=self.env,
                                input=text, text=True, capture_output=True, timeout=60)
        self.assertEqual(result.returncode, status, (args, result.stdout, result.stderr))
        self.assertEqual(result.stderr if status == 0 else result.stdout, "")
        return result.stderr if status else result.stdout

    def test_capabilities(self):
        data = json.loads(self.invoke("--version", "--json"))
        self.assertEqual(data["driver"], "lean")
        self.assertFalse(data["python"])
        self.assertEqual(data["lean"]["pin"], (ROOT / "lean-toolchain").read_text().strip())
        self.assertIn("llc 1", data["formats"])
        self.assertIn("llvqm.ir/2", data["formats"])
        self.assertIn("compile", data["commands"])
        self.assertTrue(data["hostABI"])
        self.assertEqual(data["executableSha256"], hashlib.sha256(DRIVER.read_bytes()).hexdigest())
        self.assertTrue({"qjit", "reduce", "reproduce", "h2", "LLQ 1 host link"}
                        <= set(data["integrations"]["llvm"]))
        self.assertEqual(set(data["integrations"]["leanc"]), {"LLC 2 host link", "LLQ 2 host link"})
        self.assertEqual(data["defaultLinker"], "lean")
        self.assertEqual(data, json.loads(self.invoke("--capabilities")))
        for command in data["commands"]:
            with self.subTest(command=command):
                help_text = self.invoke("-S" if command == "driver" else command, "--help")
                self.assertIn("usage:", help_text)
                self.assertIn("--help", help_text)

    def test_public_launcher_without_python(self):
        for tool, args in (("llvqm", ["run", EX/"parity.llc"]), ("qlink", ["--help"])):
            p = subprocess.run([ROOT/"bin"/tool, *args], cwd=self.root, env=self.env,
                               text=True, capture_output=True, timeout=60)
            self.assertEqual(p.returncode, 0, p.stderr)
            if tool == "llvqm":
                self.assertEqual(p.stdout, "1\n")
            else:
                self.assertIn("--linker", p.stdout)

    def test_parity_and_selection(self):
        for file, old, new in [("parity.llc", "true false", "true true"),
                               ("select.llc", "1)) false", "1)) true")]:
            src = EX / file
            changed = src.read_text().replace(old, new)
            with self.subTest(file=file):
                self.assertEqual(self.invoke("run", src), "1\n")
                self.assertEqual(self.invoke("run", "-", "--from", "llc", text=changed), "0\n")
                self.invoke("compile", "-", "--from", "llc", "-o", "new.llcir", text=changed)
                result = json.loads((self.root/"new.llcir").read_bytes())
                self.assertEqual(result["blocks"][0]["output"], [-1])
                self.assertIn("valid:", self.invoke("verify", "new.llcir"))
                self.assertIn("evaluated result", self.invoke("run", "new.llcir", status=2))

    def test_whole_source_and_atomicity(self):
        output = self.root / "previous.llcir"
        output.write_bytes(b"preserve me")
        entry = "#run (pure true : Circuit Bool)\n"
        hidden = "def q := qubit\n"
        for body in [entry + hidden, hidden + entry, entry * 2, "#run (pure 4 : Circuit Nat)",
                     '#run (LLVQM.Circuit.fail "bad selection" : Circuit Bool)', "def b := false"]:
            err = self.invoke("compile", "-", "--from", "llc", "-o", output,
                              text="llc 1\n" + body, status=1)
            self.assertTrue(err.strip())
            self.assertEqual(output.read_bytes(), b"preserve me")
        bad = "llc 1\n#run (pure 4 : Circuit Nat)"
        sarif = self.invoke("run", "-", "--from", "llc", "-fdiagnostics-format=sarif-stderr",
                            text=bad, status=1)
        problem = json.loads(sarif)["runs"][0]["results"][0]
        self.assertEqual(problem["locations"][0]["physicalLocation"]["region"]["startLine"], 2)
        self.assertIn("Readout", problem["message"]["text"])

    def test_legacy_shots(self):
        self.assertEqual(self.invoke("run", EX / "adaptive.llq", "--samples", ".25,.75,.25,.75"), "111\n")
        self.invoke("export", EX / "bell.llq", "-o", "bell.llqir")
        self.assertEqual(self.invoke("run", "bell.llqir", "--samples", ".25,.25"), "11\n")
        for seed in (0, 17, 2**90 + 7):
            rows = self.invoke("run", "bell.llqir", "--shots", "705", "--seed", str(seed)).splitlines()
            rng = random.Random(seed)
            expected = []
            for _ in rows:
                expected.append("11" if rng.random() < .5 else "00")
                rng.random()
            self.assertEqual(len(rows), 705)
            self.assertEqual(rows, expected)

    def test_count_fractions_preserve_binary64(self):
        for filename, options, expected in [
            ("bell.llq", ["--shots", "3"], [("00", 2), ("11", 1)]),
            ("first-hit-v2.llqir", ["--inputs", '{"want":true}', "--shots", "6"],
             [("0", 1), ("1", 5)]),
        ]:
            with self.subTest(filename=filename):
                args = ["run", EX / filename, *options, "--seed", "0", "--counts"]
                total = sum(count for _, count in expected)
                self.assertEqual(json.loads(self.invoke(*args, "--json")), [
                    {"bits": bits, "count": count, "fraction": count / total}
                    for bits, count in expected
                ])
                self.assertEqual(self.invoke(*args), "".join(
                    f"{bits}\t{count}\t{count / total:.10g}\n" for bits, count in expected
                ))

    def test_text_exports_from_stdin(self):
        from llvqm import export
        for filename, options in [("first-hit-v2.llqir", ["--inputs", '{"want":true}']),
                                  ("parity-v2.llcir", ["--input-bits", "12"])]:
            data = (EX / filename).read_text()
            for fmt in ("qasm", "cudaq"):
                cmd = ["export", "-", "--from", "llqir", "--to", fmt, *options]
                with self.subTest(source=filename, fmt=fmt):
                    opts = dict(inputs={"want": True}) if filename.startswith("first") else dict(input_bits=12)
                    self.assertEqual(self.invoke(*cmd, text=data).encode(), export(json.loads(data), fmt, **opts))
        self.invoke("export", EX/"bell.llq", "-o", "output.cpp", status=2)
        self.assertFalse((self.root/"output.cpp").exists())

    def test_static_openqasm(self):
        src = """OPENQASM 3.0;
include "stdgates.inc";
const int n = 3;
gate rotate(t) a { rx(t) a; }
qubit[n] q;
for int i in [0:n-2] { inv @ rotate(pi) q[i]; }
ctrl(2) @ x q[0], q[1], q[2];
bit[n] data = measure q;
output bit[2] value;
value[0] = data[2];
if (data[0]) { value[1] = data[0]; } else { value[1] = 0; }
"""
        self.assertEqual(self.invoke("run", "-", "--from", "qasm", "--seed", "2", text=src), "11\n")
        out = self.invoke("compile", "-", "--from", "qasm", text=src)
        self.assertEqual(json.loads(out)["registers"], [{"name": "value", "width": 2}])
        for bad in ("bit c; qubit q; if (c) x q;", "qubit q; gate r a { r a; } r q;",
                    "qubit q; rx(1.0e3000) q;", "qubit q; for int i in [0:200000] { x q; }"):
            self.invoke("verify", "-", "--from", "qasm", text=bad, status=1)

    def test_control_integer_tokens(self):
        from test_control_ir import graph
        doc = graph(term=dict(op="fail", message='quoted "1.25" and 7e0'))
        doc["entry"] = doc["blocks"][0]["id"] = 10**20 - 1
        for fmt in ("llqir", "llcir"):
            args = ("verify", "-", "--from", fmt)
            self.invoke(*args, text=json.dumps(doc))
            for token in ("7.0", "7e0", "1"*21):
                with self.subTest(fmt=fmt, token=token):
                    data = json.dumps(graph()).replace('"entry": 7', '"entry": ' + token)
                    self.assertIn("JSON integer", self.invoke(*args, text=data, status=1))

    def test_branch_assignments(self):
        def blocks(arms):
            source = ("OPENQASM 3; qubit q; bit m; output bit[2] c; m = measure q; c[0] = 0; "
                      + arms + " x q;")
            return json.loads(self.invoke("compile", "-", "--from", "qasm", text=source))["blocks"]

        same = blocks("if (m) { c[0] = 1; c[1] = c[0]; c[0] = 0; } else { c[1] = 1; }")
        self.assertEqual(same[-1]["one"], same[-1]["zero"])
        self.assertEqual(same[0]["output"], [-1, -2])
        split = blocks("if (m) { c[0] = 1; c[1] = measure q; } else { c[1] = c[0]; }")
        self.assertEqual(split[split[-1]["one"]]["output"], [-2, 1])
        self.assertEqual(split[split[-1]["zero"]]["output"], [-1, -1])

    def test_device_width_before_specialization(self):
        from llvqm.profiles import profile
        from test_control_feedback import measure, single
        width = profile("forte")["qubits"]
        ir = single(measure("m"), bits=["m"], width=width + 1)
        args = (DRIVER, "build", "-", "--from", "llqir", "--target", "forte", "--budget", "1",
                "--json", "--inputs", '{"unused":true}')
        # An unused input would be rejected by the scheduler. The width
        # check comes first only if none of the selected devices can fit.
        for targets, size, code in [((), width + 1, "capacity"),
                                    (("--target", "h2"), width + 1, "llvqm.device.control"),
                                    ((), width, "llvqm.device.control")]:
            with self.subTest(targets=targets, size=size):
                p = subprocess.run([*args, *targets], cwd=self.root, env=self.env, text=True,
                                   input=json.dumps(dict(ir, qubits=size)), capture_output=True, timeout=30)
                self.assertEqual(p.returncode, 1, p.stderr)
                report = json.loads(p.stdout)
                self.assertEqual(report["diagnostics"][0]["code"], code)
                self.assertIn("capacity" if code == "capacity" else "unused", p.stderr)
                self.assertIsNone(report["directory"])

    def test_device_width_during_replay(self):
        from llvqm.core import digest
        from llvqm.profiles import profile
        from test_control_device import aliases
        record = json.loads(self.invoke("build", "-", "--from", "llqir", "--target", "forte",
                                        "--budget", "1", "--json", text=json.dumps(aliases())))
        ir = record["input"]["ir"]
        ir["qubits"] = profile("forte")["qubits"] + 1
        record["input"]["hash"] = digest(ir)
        for args in [("verify-build", "-"), ("report", "-", "--path-samples", ".25", "-o", "extra.htm")]:
            self.assertIn("capacity", self.invoke(*args, text=json.dumps(record), status=1))
        self.assertFalse((self.root / "extra.htm").exists())

    def test_physical_joins(self):
        flags = ("check-isa", "-", "--target", "ibm-kingston-composer-v1")
        text = """OPENQASM 3.0;
include "stdgates.inc";
bit a;
bit b;
a = measure $1;
if (a) { b = measure $2; }
if (b) { x $0; }
"""
        self.assertIn("uninitialized condition bit", self.invoke(*flags, text=text, status=1))
        complete = text.replace("if (b)", "else { b = measure $0; } if (b)")
        result = subprocess.run([DRIVER, *flags], cwd=self.root, env=self.env,
                                input=complete, text=True, capture_output=True, timeout=20)
        report = json.loads(result.stdout)
        self.assertEqual(result.returncode, report["status"], result.stderr)
        self.assertNotIn("uninitialized", result.stdout)

    def test_structured_control_import(self):
        data = self.invoke("export", EX/"first-hit-v2.llqir", "--to", "qasm")
        restored = self.invoke("compile", "-", "--from", "qasm-ir2", text=data)
        original = json.loads((EX/"first-hit-v2.llqir").read_bytes())
        self.assertEqual(json.loads(restored)["inputs"], original["inputs"])
        args = ("--inputs", '{"want":true}', "--samples", ".25,.75")
        self.assertEqual(self.invoke("run", "-", "--from", "llqir", *args, text=restored),
                         self.invoke("run", EX/"first-hit-v2.llqir", *args))
        src = 'OPENQASM 3.0; input uint[8] n; output bit ok; ok = bit(n < uint[64](256));'
        self.invoke("compile", "-", "--from", "qasm-ir2", "-o", "ports.llcir", text=src)
        self.assertEqual(self.invoke("run", "ports.llcir", "--inputs", '{"n":"255"}'), "1\n")
        self.assertIn("input exceeds port width",
                      self.invoke("run", "ports.llcir", "--inputs", '{"n":"256"}', status=1))

    def test_adaptive_qir_import(self):
        text = self.invoke("export", EX/"first-hit-v2.llqir", "--to", "qir", "--inputs", '{"want":true}')
        args = ("compile", "-", "--from", "qir-ir2")
        ir = self.invoke(*args, text=text)
        self.assertEqual(self.invoke("run", "-", "--from", "llqir", "--samples", ".25,.75", text=ir), "1\n")
        for bad in (text.replace("%entry ]", "%missing ]", 1),
                    text.replace(" = phi", " = load", 1),
                    text.replace("ret i64 0", "%z = sub i64 0, 1\n  ret i64 0", 1)):
            self.assertNotEqual(text, bad)
            self.assertIn("line", self.invoke(*args, text=bad, status=1))

    def test_live_control(self):
        self.assertEqual(self.invoke("run", EX/"host-v2.llc", "--inputs", '{"n":"21"}'), "1\n")
        self.assertEqual(self.invoke("run", EX/"host-v2.llc", "--inputs", '{"n":"13"}'), "0\n")
        args = ("run", EX/"parity-v2.llcir", "--inputs", '{"n":"7"}')
        self.assertEqual(json.loads(self.invoke(*args, "--max-steps", "2", "--json", status=3))["status"],
                         "step_limit")
        rows = self.invoke(*args, "--session", text="0\n5\n34\n").splitlines()
        self.assertEqual([json.loads(row)["steps"] for row in rows], [0, 5, 39])
        self.assertEqual(json.loads(rows[-1])["bits"], [True])
        self.assertEqual(self.invoke("run", EX/"first-hit-v2.llq", "--inputs", '{"want":true}',
                                     "--samples", ".25,.75"), "1\n")

    def test_inspection_cycle_and_partial_output(self):
        a, b = self.root/"A.llq", self.root/"B.llq"
        a.write_text("llq 1\nimport B\n")
        b.write_text("llq 1\nimport A\n")
        report = self.invoke("-fsyntax-only", a.name, b.name, "-fdiagnostics-format=sarif", status=1)
        problem, = json.loads(report)["runs"][0]["results"]
        self.assertIn("cyclic import", problem["message"]["text"])
        self.assertEqual({location["physicalLocation"]["artifactLocation"]["uri"] for location in
                          problem["locations"]+problem["relatedLocations"]}, {"A.llq", "B.llq"})
        b.write_text("llq 1\nimport Missing\n")
        self.assertIn("unresolved module", self.invoke("-E", EX/"bell.llq", a.name, b.name, status=1))
        b.write_text("llq 1\n#eval IO.FS.writeFile \"unwanted\" \"bad\"\n")
        self.invoke("-fsyntax-only", a.name, b.name)
        self.assertFalse((self.root/"unwanted").exists())
        self.assertIn("LLVQM.emitEntry bell", self.invoke("-E", EX/"bell.llq"))

    def test_source_free_callbacks_and_dependencies(self):
        from llvqm.objects import Object
        source = self.root/"Split.llc"
        source.write_bytes((EX/"host-v2.llc").read_bytes())
        self.assertEqual(self.invoke("-M", source.name), "Split.oq: Split.llc\n")
        self.invoke("-c", "-g", "-MD", source.name)
        source.unlink()
        self.assertEqual((self.root/"Split.d").read_text(), "Split.oq: Split.llc\n")
        obj = Object.read(self.root/"Split.oq")
        self.assertEqual(obj.debug_file, "Split.llc")
        data = json.loads(self.invoke("--check-abi", "Split.oq"))
        self.assertEqual(data["objects"][0]["index"], obj.index)
        self.assertEqual(self.invoke("run", "Split.oq", "--inputs", '{"n":"21"}'), "1\n")
        self.assertEqual(self.invoke("run", "Split.oq", "--inputs", '{"n":"13"}'), "0\n")
        self.assertIn("host-only", self.invoke("compile", "Split.oq", "-o", "out.llcir", status=1))
        self.assertFalse((self.root/"out.llcir").exists())

    def test_library_and_offline_readers(self):
        from llvqm.objects import Object
        import zipfile
        for name in ("Prepare", "Bell"):
            (self.root/f"{name}.llq").write_bytes((EX/f"qlink/{name}.llq").read_bytes())
        self.invoke("-c", "-g", "Prepare.llq")
        obj = Object.read(self.root/"Prepare.oq")
        self.invoke("qar", "rcs", "libpair.aq", "Prepare.oq")
        (self.root/"Prepare.llq").unlink()
        (self.root/"Prepare.oq").unlink()
        self.invoke("-c", "-MMD", "Bell.llq", "-lpair")
        self.assertEqual((self.root/"Bell.d").read_text(), "Bell.oq: Bell.llq libpair.aq\n")
        self.assertEqual(self.invoke("run", "Bell.oq", "-lpair", "--samples", ".25,.75"), "11\n")
        (self.root/"lean").unlink()
        self.assertIn("U prepare", self.invoke("qnm", "Bell.oq"))
        self.invoke("qstrip", "libpair.aq", "-o", "plain.aq")
        with zipfile.ZipFile(self.root/"plain.aq") as archive:
            self.assertEqual(archive.read("objects/Prepare.oq"), obj.core)
        original, plain = json.loads(self.invoke("qobjdump", "--json", "libpair.aq", "plain.aq"))["files"]
        self.assertEqual(original["members"][0]["linkDigest"], plain["members"][0]["digest"])
        self.assertEqual(plain["members"][0]["debugPathBytes"], 0)
        self.assertIn("static insns", self.invoke("qsize", EX/"parity-v2.llcir"))

    def test_optimization_history(self):
        from llvqm import load, optimization
        from llvqm.debug_info import read_info
        src = EX/"levels.llq"
        self.invoke("opt", src, "-Oz", "-g", "-o", "small.llqir", "--trace", "edits.json")
        before = load(src)
        expected, log = optimization.run(before, "z")
        self.assertEqual(json.loads((self.root/"edits.json").read_bytes()), log.trace)
        self.assertEqual(read_info(self.root/"small.llqir")["ir"], expected)
        again = self.invoke("replay", src, "--trace", "edits.json")
        self.assertEqual(json.loads(again), expected)
        log.trace[-1]["after"] = "0"*64
        (self.root/"edits.json").write_text(json.dumps(log.trace))
        self.assertIn("rewrite result mismatch", self.invoke("replay", src, "--trace", "edits.json",
                                                             "-o", "small.llqir", status=1))
        self.assertEqual(read_info(self.root/"small.llqir")["ir"], expected)

    def test_stage_round_trip_without_llvm(self):
        from llvqm import export, load
        self.env["LLVM_BIN"] = str(self.root)
        self.invoke("-S", "--stage", "checked", "--stage", "qir", "-MD", EX/"feedback.llq")
        qir = self.root/"feedback.qir"
        self.assertEqual(qir.read_bytes(), export(load(EX/"feedback.llq"), "qir"))
        self.assertEqual((self.root/"feedback.qir.d").read_text(), f"feedback.qir: {EX/'feedback.llq'}\n")
        for draws in (".25,.75", ".75,.25"):
            self.assertEqual(self.invoke("run", qir, "--samples", draws),
                             self.invoke("run", "feedback.checked.llqir", "--samples", draws))
        previous = qir.read_bytes()
        self.assertIn("LLVM tool clang not found",
                      self.invoke("-S", "--stage", "all", EX/"feedback.llq", status=1))
        self.assertEqual(qir.read_bytes(), previous)

    def test_checkpoint_cross_reader_and_multichunk_state(self):
        from llvqm import ControlSession
        from test_control_feedback import gate, measure, single

        src = self.root/"large.llqir"
        ir = single(gate("h", 12), gate("s", 12), measure("m", 12), bits=["m"], width=13)
        src.write_text(json.dumps(ir))
        saved = self.root/"paused.json"
        draws = [0.750000000001, 1e-7, 0.0]
        args = ["run", src, "--json"]
        cursor = self.invoke(*args, "--samples", ",".join(map(str, draws)),
                             "--max-steps", "2", "--save-checkpoint", saved)
        self.assertEqual(json.loads(cursor)["steps"], 2)
        self.assertEqual(json.loads(saved.read_bytes())["row"]["samples"], draws)
        with ControlSession.restore(ir, saved) as live:
            result = live.run()
        with ControlSession(ir, samples=draws) as live:
            live.advance(2)
            live.save_checkpoint(saved)
        self.assertEqual(json.loads(self.invoke(*args, "--restore-checkpoint", saved)), result)
        data = json.loads(saved.read_bytes())
        data["cursor"]["draws"] += 1
        saved.write_text(json.dumps(data))
        previous = saved.read_bytes()
        self.assertIn("checkpoint checksum", self.invoke(*args, "--restore-checkpoint", saved,
                      "--save-checkpoint", saved, "--max-steps", "0", status=1))
        self.assertEqual(saved.read_bytes(), previous)

    def test_historical_device_records(self):
        fixtures = ROOT/"tests/fixtures"
        for case in ("v0.1.1/zero-debt", "v0.1.1/retest", "v0.1.2/empty-if", "v0.1.3/merged-phase"):
            with self.subTest(case=case):
                folder = fixtures/case
                result = self.invoke("verify-build", folder/"manifest.json", "--directory", folder, "--json")
                self.assertEqual(json.loads(result)["rechecked"], 1)
        self.assertIn("v0.1.0 verify-build", self.invoke("verify-build", fixtures/"v0.1.0/manifest.json", status=1))
        folder = fixtures/"v0.1.1/zero-debt"
        data = json.loads((folder/"manifest.json").read_bytes())
        data["devices"]["forte"]["search"]["candidates"][0]["phase"]["corrected"] = 1
        message = self.invoke("verify-build", "-", "--directory", folder, text=json.dumps(data), status=1)
        self.assertIn("corrected", message)

    def test_offline_build_and_report(self):
        import llvqm
        for source in (EX/"bell.llq", EX/"device/bell.llq"):
            with self.subTest(source=source):
                data = self.invoke("build", source, "--seed", "15", "--target", "forte", "--budget", "1",
                                   "--simulate", "--json", "--report", "report.html")
                doc = json.loads(data)
                self.assertTrue(doc["execution"]["matches"])
                self.assertEqual(doc["files"], ["forte.json"])
                metrics = doc["performance"]
                self.assertGreater(metrics["elapsedNs"], 0)
                if metrics["peakRssBytes"] is None:
                    self.assertTrue(metrics["memory"]["unavailable"])
                else:
                    self.assertGreater(metrics["peakRssBytes"], 0)
                self.assertEqual(llvqm.recheck_build(doc)["rechecked"], 1)
                self.assertEqual((self.root/"report.html").read_text(), llvqm.render_report(doc))
                self.invoke("report", "-", "--path-samples", ".75,.1", "-o", "extra.htm", text=data)
                self.assertEqual((self.root/"extra.htm").read_text(), llvqm.render_report(doc, paths=[[.75, .1]]))
                self.invoke("verify-build", "-", "--json", text=data)
                doc["verdict"] = "failed"
                self.assertIn("inconsistent", self.invoke("report", "-", "-o", "bad.htm", text=json.dumps(doc), status=1))
                self.assertFalse((self.root/"bad.htm").exists())

    def test_response(self):
        (self.root/"a.rsp").write_text('run @b.rsp --samples=".25,.25"')
        (self.root/"b.rsp").write_text(f'"{EX / "bell.llq"}"')
        self.assertEqual(self.invoke("@a.rsp"), "11\n")
        (self.root/"b.rsp").write_text("@a.rsp")
        self.assertIn("cyclic response", self.invoke("@a.rsp", status=1))
        self.assertIn("unrecognized", self.invoke("run", "not-used", "--unknown", status=2))
        os.link(self.root/"b.rsp", self.root/"c.rsp")
        (self.root/"b.rsp").write_text("@c.rsp")
        self.assertIn("cyclic response", self.invoke("@b.rsp", status=1))


if __name__ == "__main__":
    unittest.main()
