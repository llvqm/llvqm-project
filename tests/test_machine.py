"""Compiler driver selection of pinned devices and independent cost models."""
import json
from pathlib import Path

from llvqm import Debugger, load
from llvqm.core import ROOT, block, flow, instruction as op
from llvqm.metrics import metrics
from llvqm.profiles import profile
from test_driver import EX, LINK, Project


class Targets(Project):
    def test_preview_and_diagnostics(self):
        for name, suffix in (("kingston", ".qasm"), ("forte", ".json"), ("h2", ".bc")):
            result = self.cli("-###", "-march=" + name, EX/"bell.llq", "-MD", "-g", "-O2")
            for fragment in ("device -march=" + name, "-mtune=" + name,
                             "write a" + suffix, "write a" + suffix + ".debug.json"):
                self.assertIn(fragment, result.stderr)
            self.assertNotIn("clang", result.stderr)
        self.cli("-march=other", EX/"bell.llq", error="invalid choice")
        self.cli("-mtune=other", EX/"bell.llq", error="invalid choice")
        self.cli("-march=h2", "--max-qubits", "2", EX/"bell.llq", error="simulator limit")
        self.cli("-S", "--stage", "device", EX/"bell.llq", error="requires -march")
        self.cli("-march=forte", EX/"bell.llq", "-o", "bad.oq", error="device output")
        self.cli("-march=forte", EX/"bell.llq", "-o", ROOT/"profiles/forte.json", error="pinned")
        self.assertFalse(list(self.root.iterdir()))

    def test_logical_tuning_and_trace(self):
        # The long independent chain fixes depth. Only a pair of Rz gates
        # can merge. Kingston discounts these rotations, Forte counts both.
        rz = op("rz", 0, angles=["pi/4"])
        ir = flow(2, [block([rz, op("h", 1), rz, op("x", 1), op("h", 1)])], 0)
        path = self.root/"input.llqir"
        path.write_text(json.dumps(ir))
        for name, count in (("generic", 5), ("kingston", 5), ("forte", 4), ("h2", 4)):
            with self.subTest(name=name):
                opts = ["-O3", "-mtune=" + name]
                self.cli("-S", "--stage", "llqir", path, *opts, "-o", "out.llqir")
                result = load(self.root/"out.llqir")
                self.assertEqual(metrics(result)["gates"], count)
                traced = self.cli("opt", *opts, path, "--trace", "trace.json")
                self.assertEqual(json.loads(traced.stdout), result)
                replayed = self.cli("replay", path, "--trace", "trace.json")
                self.assertEqual(json.loads(replayed.stdout), result)
        self.cli("-S", "--stage", "llqir", path, "-march=forte", "-mtune=kingston", "-O3", "-o", "custom.llqir")
        self.assertEqual(metrics(load(self.root/"custom.llqir"))["gates"], 5)

    def test_forte_object_link_and_debug(self):
        src = EX/"qlink"
        self.cli("-c", "-march=h2", "-g", src/"Prepare.llq", src/"Read.llq")
        args = ["Read.oq", "Prepare.oq", "--stage", "prep", "--entry", "outputPair"]
        self.cli(*args, "-march=forte", "-mtune=h2", "-O1", "-g", "-save-temps", tool=LINK)
        data = json.loads((self.root/"a.json").read_bytes())
        self.assertEqual(data["gateset"], "native")
        self.assertIn("zz", [op["gate"] for op in data["circuit"]])
        session = Debugger(self.root/"a.json", [.25, .75])
        self.assertEqual(session.current["event"]["source"]["file"], str(src/"Prepare.llq"))
        self.assertEqual(session.result["bits"], [True, True])
        report = json.loads((self.root/"a.json.temps/device.json").read_bytes())
        self.assertEqual(report["revision"], profile("forte")["revision"])
        self.assertEqual(report["search"]["objective"], "h2")
        self.assertEqual(report["artifact"]["readout"]["output"], [0, 1])
        self.assertEqual((self.root/"a.json.temps/forte.json").read_bytes(), (self.root/"a.json").read_bytes())

    def test_physical_search_respects_levels(self):
        # Device search must not turn on inverse cancellation at -O0.
        self.cli("-S", EX/"levels.llq", "-o", "levels.llqir")
        counts = []
        for level in (0, 3):
            path = self.root/f"out{level}.json"
            self.cli("-march=forte", "-O" + str(level), "levels.llqir", "-o", path, "-MD", "-save-temps")
            self.assertIn("profiles/forte.json", path.with_suffix(".d").read_text())
            report = json.loads(Path(str(path)+".temps/device.json").read_bytes())
            trials = report["search"]["candidates"]
            self.assertTrue(all(c["plan"]["passes"] == [] for c in trials))
            counts.append(metrics(report["transformation"]["optimized"])["gates"])
        self.assertEqual(counts, [7, 2])

    def test_target_fails_without_publication(self):
        output = self.root/"old.json"
        output.write_bytes(b"previous")
        args = ["-march=forte", "-mtune=h2", "-MD", "-save-temps", "-g", "-o", output]
        self.cli(*args, EX/"feedback.llq", error="conditional execution")
        self.cli(*args, EX/"rotations.llq", error="theta")
        self.assertEqual(output.read_bytes(), b"previous")
        self.assertEqual(list(self.root.iterdir()), [output])
        large = self.root/"wide.llqir"
        large.write_text(json.dumps(flow(37, [block([])], 0)))
        self.cli(*args, large, error="capacity")
        self.assertEqual(output.read_bytes(), b"previous")

    def test_build_manifest(self):
        source = self.root/"single.llqir"
        source.write_text(json.dumps(flow(1, [block([op("x", 0), op("measure", 0)], [0])], 1)))
        run = self.cli("build", "-march=forte", "-mtune=kingston", source, "--budget", "1", "--json")
        manifest = self.root/"build.json"
        manifest.write_text(run.stdout)
        item = json.loads(run.stdout)["devices"]["forte"]
        self.assertEqual(item["search"]["objective"], "kingston")
        self.assertIn("non_rz_gates", item["search"]["candidates"][0]["metrics"])
        self.cli("verify-build", manifest)

    def test_device_stage_multiple_inputs(self):
        self.cli("-S", "-march=forte", "--stage", "checked", "--stage", "device",
                 EX/"bell.llq", EX/"levels.llq", "-O2", "-MD")
        for name in ("bell", "levels"):
            self.assertTrue((self.root/f"{name}.checked.llqir").is_file())
            self.assertTrue((self.root/f"{name}.device.json").is_file())
            self.assertIn("profiles/forte.json", (self.root/f"{name}.device.json.d").read_text())


class Kingston(Project):
    def test_independent_ranking(self):
        # Without room for a phase wire the two CX decompositions trade
        # off pulse count against depth. A spare can improve both on Bell.
        width = profile("kingston")["qubits"]
        circuit = flow(width, [block([op("cx", 0, 1), op("measure", 0),
                                      op("measure", 1, slot=1)], [0, 1])], 2)
        (self.root/"full.llqir").write_text(json.dumps(circuit))
        winners = {}
        for tune in ("kingston", "h2"):
            result = self.cli("-march=kingston", "-mtune=" + tune, "-O1", "full.llqir", "-o",
                              tune+".qasm", "-v", "-save-temps")
            self.assertIn("selected", result.stderr)
            self.assertIn("OPENQASM 3.0", (self.root/(tune+".qasm")).read_text())
            info = json.loads((self.root/(tune+".qasm.temps/device.json")).read_bytes())
            self.assertEqual(info["device"], "kingston")
            self.assertEqual(info["search"]["objective"], tune)
            self.assertEqual(info["artifact"]["checks"]["openqasm"], "checked")
            search = info["search"]
            winners[tune] = search["candidates"][search["selected"]]["metrics"]
        native = (self.root/"kingston.qasm").read_text()
        other = (self.root/"h2.qasm").read_text()
        self.assertNotEqual(native, other)
        self.assertLess(native.count("sx "), other.count("sx "))
        self.assertLess(winners["kingston"]["pulses"], winners["h2"]["pulses"])
        self.assertLess(winners["h2"]["path_depth_bound"], winners["kingston"]["path_depth_bound"])

    def test_bell_prefers_cheaper_spare(self):
        self.cli("-march=kingston", "-O1", EX/"bell.llq", "-o", "bell.qasm", "-save-temps")
        info = json.loads((self.root/"bell.qasm.temps/device.json").read_bytes())
        search = info["search"]
        winner = search["candidates"][search["selected"]]
        self.assertEqual(winner["ancillas"], 1)
        for metric in ("pulses", "path_depth_bound"):
            self.assertLess(winner["metrics"][metric], search["candidates"][0]["metrics"][metric])


class Native(Project):
    def test_tune_alone_is_local(self):
        self.cli("-march=forte", "-march=generic", "-mtune=forte", "-O3", EX/"feedback.llq")
        self.assertEqual(self.cli("--samples", ".25,.75", tool="./a.out").stdout, "11\n")
        self.assertFalse((self.root/"a.json").exists())

    def test_h2_and_missing_validator(self):
        self.cli("-march=h2", "-mtune=forte", EX/"feedback.llq", "-g", "-save-temps")
        binary = self.root/"a.bc"
        self.assertTrue(binary.read_bytes().startswith(b"BC\xc0\xde"))
        self.assertEqual(Debugger(binary, [.25, .75]).result["bits"], [True, True])
        info = json.loads((self.root/"a.bc.temps/device.json").read_bytes())
        self.assertEqual(info["artifact"]["checks"]["h2"], "checked")
        self.env["LLVM_BIN"] = str(self.root)
        res = self.cli("-march=h2", EX/"bell.llq", "-o", "new.bc", error="unverified")
        self.assertEqual(res.returncode, 3)
        self.assertFalse((self.root/"new.bc").exists())
