import tempfile
from pathlib import Path
import unittest

from llvqm.artifacts import Artifacts, recheck, verify
from llvqm.core import ROOT, Error, block, flow, instruction as op, load
from llvqm.kingston import CODEC, check, logical_bits, qiskit_bits, read, write
from llvqm.native import lower
from llvqm.physical import check_physical
from llvqm.profiles import UnknownCapability, isa, profile


def adaptive():
    return flow(2, [
        block([op("measure", 1, slot=1)], [1, 0, 1, -2, -1]),
        block([op("x", 1)], test=-2),
        block([op("sx", 1)], test=-2),
        block([op("h", 0), op("measure", 0)], test=0, one=1, zero=2)], 5)


class KingstonCodec(unittest.TestCase):
    def test_atomic(self):
        from qiskit import qasm3
        ir = load(ROOT / "examples/bell.llq")
        p = lower(ir, "kingston", labels=[3, 16])["program"]
        with tempfile.TemporaryDirectory() as root, Artifacts(root) as store:
            staged = store.stage(p, CODEC)
            receipt = store.publish(staged, "bell.qasm")
            path = Path(root) / "bell.qasm"
            source = path.read_text()
            self.assertIn("cz $3, $16;", source)
            self.assertIn("llvqm_out[1] = measure $16;", source)
            self.assertEqual(qasm3.loads(source).count_ops()["cz"], 1)
            self.assertEqual(recheck(p, CODEC, path, receipt)["checks"]["readback"], "checked")
            self.assertEqual(len(receipt["rounding"]), 3)
            with self.assertWarnsRegex(UserWarning, "qiskit_bits"):
                self.assertEqual(logical_bits(p, "10"), "10")
            self.assertEqual(logical_bits(p, "10", order="classical"), "10")
            self.assertEqual(logical_bits(p, "01", order="qiskit"), "10")
            with self.assertRaisesRegex(Error, "order"):
                logical_bits(p, "01", order="unknown")
            self.assertEqual(qiskit_bits(p, "01"), "10")
            for key in ("10 11", "aa", "0"):
                with self.assertRaises(Error):
                    qiskit_bits(p, key)
            with self.assertRaises(Error):
                logical_bits(p, "2")

    def test_register_order_is_part_of_readout(self):
        from llvqm import build, recheck_build
        from llvqm.artifacts import sha256
        from llvqm.core import digest
        ir = flow(4, [
            block([], [3, 2]),
            block([op("measure", 2, slot=2), op("measure", 3, slot=3)], test=-2),
            block([op("x", 2)], test=-2, one=1, zero=1),
            block([op("x", 0), op("measure", 0), op("x", 1), op("measure", 1, slot=1)],
                  test=0, one=2, zero=1)], 2)
        with tempfile.TemporaryDirectory() as root:
            result = build(ir, targets="kingston", budget=1, output_dir=root)
            self.assertEqual(recheck_build(result)["rechecked"], 1)
            path = Path(result["directory"])/"kingston.qasm"
            mem, out = b"bit[2] llvqm_mem;", b"bit[2] llvqm_out;"
            swapped = path.read_bytes().replace(mem + b"\n" + out, out + b"\n" + mem)
            path.write_bytes(swapped)
            item = result["devices"]["kingston"]
            item["artifact"]["sha256"] = sha256(swapped)
            with self.assertRaisesRegex(Error, r"mismatch at \$\.artifact\.sha256"):
                recheck_build(result)
            # Even if the candidate names the new bytes, the reader rejects them.
            proof = item["search"]["candidates"][item["search"]["selected"]]["evidence"]
            proof["fields"]["artifact"] = sha256(swapped)
            proof["sha256"] = digest(proof["fields"])
            with self.assertRaisesRegex(Error, "declaration order"):
                recheck_build(result)

    def test_join_from_dsl(self):
        from llvqm import build, recheck_build
        from qiskit import qasm3
        with tempfile.TemporaryDirectory() as root:
            result = build(ROOT/"examples/feedback.llq", targets="kingston", budget=1, output_dir=root)
            self.assertEqual((result["status"], result["files"]), (0, ["kingston.qasm"]))
            self.assertEqual(recheck_build(result)["rechecked"], 1)
            text = (Path(result["directory"])/"kingston.qasm").read_text()
            self.assertEqual(text.count(" = measure "), 2)
            self.assertGreater(text.rfind(" = measure "), text.rfind("}"))
            self.assertEqual(qasm3.loads(text).count_ops()["if_else"], 1)

    def test_conditions(self):
        p = lower(adaptive(), "kingston")["program"]
        data = write(p)
        with self.assertRaisesRegex(UnknownCapability, "classical output assignment"):
            verify(p, CODEC, data)
        self.assertEqual(data.count(b"= measure $1;"), 1)
        self.assertEqual(logical_bits(p, "10", order="classical"), "01010")
        self.assertEqual(qiskit_bits(p, "01010 01"), "01010")
        from llvqm import build, recheck_build
        with tempfile.TemporaryDirectory() as root:
            result = build(adaptive(), targets="kingston", budget=1, output_dir=root)
            self.assertEqual((result["status"], result["files"]), (3, []))
            self.assertEqual(recheck_build(result)["status"], 3)
        self.assertEqual(check_physical(data.decode(), isa(profile("kingston")))["status"], 3)
        for old, new in [
            (b"measure $0", b"measure $1"),
            (b"mem[1] = measure", b"mem[0] = measure"),
            (b"if (llvqm_mem[0])", b"if (llvqm_mem[0] == 0)"),
            (b"if (llvqm_mem[0])", b"if (llvqm_mem[1])"),
            (b"x $1;", b"x $0;"),
            (b"sx $1;", b"x $1;"),
            (b"out[1] =", b"out[2] ="),
            (b"= llvqm_mem[0];", b"= llvqm_mem[1];"),
            (b"= 1;", b"= 0;"),
            (b"1.5707963267948966", b"1.5707963267948968"),
            (b"3.0;", b"3.1;"),
            (b"stdgates.inc", b"other.inc"),
            (b"sx $0;", b"inv @ sx $0;"),
        ]:
            with self.subTest(change=old):
                self.assertIn(old, data)
                with self.assertRaises(Error) as ctx:
                    verify(p, CODEC, data.replace(old, new, 1))
                self.assertNotIsInstance(ctx.exception, UnknownCapability)
        bad = data.replace(b"x $1;", b"reset $1;", 1)
        with self.assertRaisesRegex(Error, "conditional"):
            check(bad, read(bad))

    def test_exit_projection(self):
        ir = flow(2, [
            block([op("x", 1)], [0, -2]), block([], [0, -1]),
            block([op("measure", 0)], test=0, one=1)], 2)
        p = lower(ir, "kingston")["program"]
        data = write(p)
        with self.assertRaisesRegex(UnknownCapability, "classical output assignment"):
            verify(p, CODEC, data)
        self.assertEqual(logical_bits(p, "1"), "10")
        self.assertEqual(logical_bits(p, "0"), "01")
        self.assertEqual(check_physical(data.decode(), isa(profile("kingston")))["status"], 3)
        with self.assertRaises(Error):
            verify(p, CODEC, data.replace(b"= 0;", b"= 1;", 1))

    def test_direct_permutation_and_constants(self):
        ir = flow(2, [block([op("measure", 0), op("measure", 1, slot=1)], [1, 0])], 2)
        p = lower(ir, "kingston")["program"]
        data = write(p)
        self.assertIn(b"out[1] = measure $0", data)
        verify(p, CODEC, data)
        with self.assertRaises(Error):
            verify(p, CODEC, data.replace(b"out[1]", b"out[0]", 1))
        p = lower(flow(1, [block([], [-1, -2])], 2), "kingston")["program"]
        with self.assertRaisesRegex(UnknownCapability, "classical output assignment"):
            verify(p, CODEC, write(p))
        self.assertEqual(logical_bits(p, ""), "01")

    def test_sequential_feedback(self):
        from qiskit import qasm3
        from llvqm.core import export, kernel
        from llvqm.qiskit_io import read as load_external
        from llvqm.routing import control_graph
        rounds = 24
        blocks = [block([op("measure", 1, slot=rounds)], [rounds])]
        for i in reversed(range(rounds)):
            join = len(blocks)-1
            blocks.append(block([op("x", 1)], test=-2, one=join, zero=join))
            blocks.append(block([op("h", 0), op("measure", 0, slot=i)],
                                test=i, one=join+1, zero=join))
        ir = flow(2, blocks, 1)
        self.assertEqual(len(control_graph(ir)), len(blocks))
        source = export(ir, "qasm")
        self.assertEqual(source.count(b"if ("), rounds)
        self.assertEqual(source.count(b" = measure "), rounds+1)
        self.assertEqual(kernel(load_external(source, "qasm")), ir)
        p = lower(ir, "kingston")["program"]
        data = write(p)
        self.assertNotIn(b"== 1", data)
        self.assertEqual(data.count(b"if ("), rounds)
        self.assertEqual(data.count(b" = measure "), rounds+1)
        self.assertEqual(qasm3.loads(data.decode()).count_ops()["if_else"], rounds)
        self.assertEqual(verify(p, CODEC, data)["checks"]["control"], "checked")
        self.assertEqual(check_physical(data.decode(), isa(profile("kingston")))["status"], 0)
        self.assertEqual(qiskit_bits(p, "1 " + "0"*rounds), "1")
        self.assertEqual(logical_bits(p, "0"*rounds + "1", order="classical"), "1")
        with self.assertRaises(Error):
            verify(p, CODEC, data.replace(b"x $1;", b"x $0;", 1))

    def test_feedback_direct_output(self):
        from qiskit import qasm3
        ir = adaptive()
        ir["blocks"][0]["output"] = [0, 1]
        ir["registers"][0]["width"] = 2
        p = lower(ir, "kingston")["program"]
        data = write(p)
        self.assertIn(b"if (llvqm_out[0])", data)
        self.assertEqual(qasm3.loads(data.decode()).count_ops()["if_else"], 1)
        verify(p, CODEC, data)
        for changed in [b"if (llvqm_out[0] == 0)", b"if (llvqm_out[0] == 1)"]:
            with self.assertRaises(Error):
                verify(p, CODEC, data.replace(b"if (llvqm_out[0])", changed))
