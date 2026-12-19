from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from llvqm import h2, qir
from llvqm.artifacts import Artifacts, Rounding, recheck, verify
from llvqm.core import Error, ROOT, ToolUnavailable, block, flow, instruction as op, load
from llvqm.native import lower
from llvqm.profiles import UnknownCapability
from test_targets import all_gates


def program():
    g = flow(2, [
        block([op("reset", 0)], [0, 5, -2]),
        block([op("x", 1)], [5, 0, -1]),
        block([op("rz", 0, angles=["pi/3"]), op("barrier", 0, 1),
               op("measure", 0), op("measure", 1, slot=5)], test=0, one=0, zero=1)
    ], 3)
    return lower(g, "h2")["program"]


class Contract(unittest.TestCase):
    def test_projection(self):
        p = program()
        rounding = Rounding()
        expected = h2.expected(p, rounding)
        self.assertEqual(expected["results"], 2)
        self.assertEqual(expected["width"], 3)
        self.assertEqual(expected["blocks"][1]["output"], [1, 0, -1])
        self.assertEqual(rounding.entries[0]["exactRadians"], "pi/3")
        self.assertEqual(rounding.entries[0]["unit"], "radian")
        with self.assertRaises(UnknownCapability):
            h2.expected(dict(p, revision="different"), Rounding())

    def test_llvm_doubles(self):
        for s in ("0x3FF0000000000000", "f0x3FF0000000000000", "1.000000e+00"):
            self.assertEqual(float(qir._double_angle(s)), 1)
        for s in ("f0x7FF0000000000000", "f0x3FF"):
            with self.assertRaises(Error):
                qir._double_angle(s)

    def test_missing_tools(self):
        with patch.object(qir, "disassemble", side_effect=ToolUnavailable("LLVM tool llvm-dis not found")):
            with self.assertRaises(UnknownCapability):
                h2.read(b"")
        with patch.object(qir, "disassemble", side_effect=Error("entry point not found")):
            with self.assertRaisesRegex(Error, "^LLVM verification failed") as caught:
                h2.read(b"")
            self.assertNotIsInstance(caught.exception, UnknownCapability)
        with patch.dict("sys.modules", {"quantinuum_qircheck": None}):
            with self.assertRaises(UnknownCapability):
                h2.check(b"", {})


class Files(unittest.TestCase):
    def test_individual_files(self):
        with tempfile.TemporaryDirectory() as folder, Artifacts(folder) as store:
            for i, p in enumerate([program(), lower(all_gates(), "h2")["program"],
                                   lower(load(ROOT/"examples/adaptive.llq"), "h2")["program"],
                                   lower(flow(0, [block([])], 0), "h2")["program"]]):
                receipt = store.stage(p, h2.CODEC)
                self.assertEqual(receipt.checks, dict(llvm="checked", qirVersion="checked",
                                 h2="checked", isa="checked", readback="checked"))
                report = store.publish(receipt, f"image{i}.bc")
                self.assertEqual(report["tools"]["quantinuum-qircheck"], "0.9.0")
                for tool in ("llvm-as", "opt", "llvm-dis"):
                    self.assertRegex(report["tools"][tool], r"^\d+\.")
                path = Path(folder)/report["file"]
                text = qir.disassemble(path.read_bytes())
                self.assertNotIn("llvqm.registers", text)
                self.assertNotIn("@llvqm", text)
                recheck(p, h2.CODEC, path, report)
                path.write_bytes(path.read_bytes()[:16])
                with self.assertRaisesRegex(Error, "stale"):
                    recheck(p, h2.CODEC, path, report)
                with self.assertRaisesRegex(Error, "LLVM verification"):
                    h2.read(path.read_bytes())

    def test_llvm_valid_changes(self):
        p = program()
        src = qir.render_h2(p)
        ptr = "ptr inttoptr (i64 1 to ptr)"
        for kind, old, new in [
            ("edges", "label %b0, label %b1", "label %b1, label %b0"),
            ("test", "read_result(ptr null)", f"read_result({ptr})"),
            ("order", "ptr null, ptr @exit0_0", f"{ptr}, ptr @exit0_0"),
            ("constant", "i1 1, ptr @exit0_2", "i1 0, ptr @exit0_2"),
            ("measurement", f"mz__body({ptr}, {ptr})", f"mz__body({ptr}, ptr null)"),
            ("barrier", "barrier2", "barrier1"),
            ("qubits", 'required_num_qubits"="2"', 'required_num_qubits"="4"'),
            ("results", 'required_num_results"="2"', 'required_num_results"="4"'),
            ("version", '!"qir_major_version", i32 2', '!"qir_major_version", i32 1'),
            ("minor", '!"qir_minor_version", i32 0', '!"qir_minor_version", i32 1'),
            ("profile", "adaptive_profile", "base_profile"),
            ("entry", "@main", "@other"),
            ("label", 'c"exit0_1', 'c"exit0_0'),
            ("initialization", "initialize(ptr null)", f"initialize({ptr})"),
            ("helper", "entry:", "entry:\n  call void @llvqm_step()"),
            ("other function", "entry:", "entry:")
        ]:
            with self.subTest(kind=kind):
                self.assertIn(old, src)
                mutated = src.replace(old, new)
                if kind == "order":
                    mutated = mutated.replace(f"{ptr}, ptr @exit0_1", "ptr null, ptr @exit0_1")
                if kind == "helper":
                    mutated += "\ndeclare void @llvqm_step()\n"
                if kind == "other function":
                    mutated += "\ndefine void @helper() { ret void }\n"
                data = qir.assemble(mutated)
                qir.disassemble(data)
                with self.assertRaises(Error):
                    verify(p, h2.CODEC, data)

    def test_rounded_angle(self):
        p = program()
        source = qir.render_h2(p)
        value = h2.expected(p, Rounding())["blocks"][-1]["ops"][0]["angles"][0]
        data = qir.assemble(source.replace(format(value, ".17e"), "0.000000e+00"))
        with self.assertRaisesRegex(Error, "number mismatch"):
            verify(p, h2.CODEC, data)
