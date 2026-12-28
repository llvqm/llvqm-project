from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
import math
from pathlib import Path
import random
import tempfile
import unittest
from unittest.mock import patch

from llvqm import core, h2, qir
from llvqm.artifacts import Artifacts, Rounding, radians, recheck, verify
from llvqm.core import Error, ROOT, ToolUnavailable, block, flow, instruction as op, load
from llvqm.native import lower
from llvqm.profiles import UnknownCapability
from test_kingston_codec import random_flow
from test_targets import all_gates


def program():
    g = flow(2, [
        block([op("reset", 0)], [0, 5, -2]),
        block([op("x", 1)], [5, 0, -1]),
        block([op("rz", 0, angles=["pi/3"]), op("barrier", 0, 1),
               op("measure", 0), op("measure", 1, slot=5)], test=0, one=0, zero=1)
    ], 3)
    return lower(g, "h2")["program"]


def lean(program, text, table={}):
    """Ask the checker executable directly. No LLVM tool takes part."""
    angles = {t: format(radians(t), ".17e") for b in program["flow"]["blocks"] for u in b["ops"] for t in u["angles"]}
    return core.check(dict(program=program, angles=list({**angles, **table}.items()), text=text), "--h2")


def refused(program, text, table={}):
    try:
        lean(program, text, table)
    except Error:
        return True
    return False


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

    def test_lean_every_character(self):
        p = program()
        text = qir.render_h2(p)
        self.assertEqual(lean(p, text), 2)
        edits = [text[:i] + text[i+1:] for i in range(0, len(text), 7)]
        edits += [text[:i] + ("0" if text[i] != "0" else "1") + text[i+1:] for i in range(3, len(text), 7)]
        edits += [text + "\n", "\n" + text, text.replace("\n", "\r\n"), "; note\n" + text,
                  'source_filename = "h2"\n' + text, text + "declare void @other()\n"]
        with ThreadPoolExecutor(4) as pool:
            results = list(pool.map(lambda t: refused(p, t), edits))
        self.assertEqual([t for t, ok in zip(edits, results, strict=True) if not ok], [])

    def test_lean_structure(self):
        p = program()
        text = qir.render_h2(p)
        for old, new in (("label %b0, label %b1", "label %b1, label %b0"), ("x__body", "y__body"),
                         ("br label %b2", "br label %b1"), ("barrier2", "barrier1"),
                         ("read_result(ptr null)", "read_result(ptr inttoptr (i64 1 to ptr))"),
                         ("i1 1, ptr @exit0_2", "i1 0, ptr @exit0_2"), ("i64 3, ptr @exit0", "i64 2, ptr @exit0"),
                         ('num_qubits"="2"', 'num_qubits"="3"'), ('num_results"="2"', 'num_results"="3"'),
                         ("(double, ptr)", "(ptr, double)"), (" #1\n", "\n"), ("adaptive_profile", "base_profile"),
                         ("ret i64 0", "ret i64 1"), ("exit:\n", "exit:\n  call void @__quantum__qis__x__body(ptr null)\n")):
            with self.subTest(old=old):
                self.assertIn(old, text)
                self.assertTrue(refused(p, text.replace(old, new)))
        adjoint = lower(flow(1, [block([op("sdg", 0), op("tdg", 0)], [])], 0), "h2")["program"]
        source = qir.render_h2(adjoint)
        lean(adjoint, source)
        for name in "st":
            self.assertTrue(refused(adjoint, source.replace(f"{name}__adj", f"{name}__body")))
        for key, value in (("device", "kingston"), ("angleUnit", "turn")):
            with self.assertRaisesRegex(Error, "closed H2 target"):
                lean(dict(p, **{key: value}), text)
        # A gate without an H2 intrinsic, and results in another order than their measurements.
        other = dict(p, flow=flow(1, [block([op("sx", 0)], [])], 0))
        with self.assertRaisesRegex(Error, "unexpected gate"):
            lean(other, qir.render_h2(other))
        other = dict(p, flow=flow(2, [block([op("measure", 0, slot=1), op("measure", 1)], [0, 1])], 2))
        with self.assertRaisesRegex(Error, "result allocation"):
            lean(other, qir.render_h2(other))

    def test_lean_angles(self):
        p = lower(flow(1, [block([op("rz", 0, angles=["pi/3"]), op("ry", 0, angles=["-9*pi/7"])], [])], 0), "h2")["program"]
        text = qir.render_h2(p)
        exact = [t for u in p["flow"]["blocks"][0]["ops"] for t in u["angles"]]
        self.assertEqual(len(exact), 2)
        for t in exact:
            x = radians(t)
            written = format(x, ".17e")
            self.assertIn(f"double {written},", text)
            changed = [format(x + d, ".17e") for d in (2**-40, -2**-40, 2*math.pi, -2*math.pi)]
            changed += [format(-x, ".17e"), "+" + written, written + "x", written[:-3], "0x3FF0000000000000", "nan", ""]
            for new in changed:
                with self.subTest(exact=t, new=new):
                    self.assertTrue(refused(p, text.replace(written, new), {t: new}))
            self.assertTrue(refused(p, text, {t: format(math.nextafter(x, 0), ".17e")}))
        with self.assertRaisesRegex(Error, "missing angle"):
            core.check(dict(program=p, angles=[], text=text), "--h2")

    def test_lean_random_flows(self):
        def compare(seed):
            rng = random.Random(seed)
            p = lower(random_flow(rng), "h2")["program"]
            text = qir.render_h2(p)
            blocks = p["flow"]["blocks"]
            self.assertEqual(lean(p, text), sum(u["name"] == "measure" for b in blocks for u in b["ops"]))
            i = rng.randrange(len(text))
            self.assertTrue(refused(p, text[:i] + text[i+1:]), seed)
            return len(blocks)

        with ThreadPoolExecutor(4) as pool:
            self.assertGreater(max(pool.map(compare, range(80))), 5)


class Files(unittest.TestCase):
    def test_native_receipt_still_runs_upstream_validator(self):
        from quantinuum_qircheck import qircheck

        p = program()
        with tempfile.TemporaryDirectory() as folder, Artifacts(folder) as store:
            report = store.publish(store.stage(p, h2.CODEC), "native.bc")
            tools = report["tools"]
            tools["llvqm-h2-readback"] = "1"
            tools["quantinuum-qircheck-profile"] = tools.pop("quantinuum-qircheck")
            path = Path(folder)/report["file"]
            with patch("quantinuum_qircheck.qircheck", wraps=qircheck) as validator:
                self.assertEqual(recheck(p, h2.CODEC, path, report)["tools"], tools)
                validator.assert_called_once_with(path.read_bytes())
            for key in ("llvqm-h2-readback", "quantinuum-qircheck-profile", "llvm-as"):
                with self.subTest(key=key), patch.dict(tools, {key: "other"}):
                    with self.assertRaisesRegex(UnknownCapability, "version differs"):
                        recheck(p, h2.CODEC, path, report)

    def test_another_build_of_the_assembler(self):
        """The same LLVM version can come from a build that writes other bytes. That is no violation."""
        from llvqm import build, recheck_build
        assemble = qir.assemble
        with tempfile.TemporaryDirectory() as folder:
            result = build(ROOT/"examples/bell.llq", targets="h2", budget=1, output_dir=folder)
            self.assertEqual(recheck_build(result)["rechecked"], 1)
            with patch.object(qir, "assemble", lambda text: assemble('source_filename = "other"\n' + text)):
                with self.assertRaisesRegex(UnknownCapability, "differs from what this llvm-as writes"):
                    recheck_build(result)

    def test_codec_requires_lean_and_the_same_bytes(self):
        p = program()
        text = qir.render_h2(p)
        data = h2.write(p)
        verify(p, h2.CODEC, data)
        with patch.object(h2, "kernel_check", side_effect=Error("refused")):
            with self.assertRaisesRegex(Error, "refused"):
                verify(p, h2.CODEC, data)
        # llvm-dis and the reader see the target here, but the bytes come from another text.
        other = qir.assemble('source_filename = "other"\n' + text)
        self.assertEqual(h2.read(other), h2.read(data))
        with self.assertRaisesRegex(UnknownCapability, "differs from what this llvm-as writes"):
            verify(p, h2.CODEC, other)
        # The reader cannot stand in for Lean either: here both see a wrong text.
        wrong = text.replace("label %b0, label %b1", "label %b1, label %b0")
        blind = replace(h2.CODEC, read=lambda _: h2.read(data))
        with patch.object(qir, "render_h2", return_value=wrong):
            with self.assertRaisesRegex(Error, "text of the exact target"):
                verify(p, blind, qir.assemble(wrong))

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
