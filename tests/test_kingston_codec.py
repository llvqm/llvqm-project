import tempfile
from pathlib import Path
import unittest

from llvqm.artifacts import Artifacts, recheck, verify
from llvqm.core import ROOT, Error, block, flow, instruction as op, load
from llvqm.kingston import CODEC, check, logical_bits, read, write
from llvqm.native import lower
from llvqm.physical import check_physical
from llvqm.profiles import isa, profile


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
            self.assertEqual(logical_bits(p, "10"), "10")
            with self.assertRaises(Error):
                logical_bits(p, "2")

    def test_conditions(self):
        p = lower(adaptive(), "kingston")["program"]
        data = write(p)
        self.assertEqual(verify(p, CODEC, data)["checks"]["control"], "checked")
        self.assertEqual(data.count(b"= measure $1;"), 1)
        self.assertEqual(logical_bits(p, "10"), "01010")
        self.assertEqual(check_physical(data.decode(), isa(profile("kingston")))["status"], 0)
        for old, new in [
            (b"measure $0", b"measure $1"),
            (b"mem[1] = measure", b"mem[0] = measure"),
            (b"== 1", b"== 0"),
            (b"mem[0] ==", b"mem[1] =="),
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
                with self.assertRaises(Error):
                    verify(p, CODEC, data.replace(old, new, 1))
        bad = data.replace(b"x $1;", b"reset $1;", 1)
        with self.assertRaisesRegex(Error, "conditional"):
            check(bad, read(bad))

    def test_exit_projection(self):
        ir = flow(2, [
            block([op("x", 1)], [0, -2]), block([], [0, -1]),
            block([op("measure", 0)], test=0, one=1)], 2)
        p = lower(ir, "kingston")["program"]
        data = write(p)
        verify(p, CODEC, data)
        self.assertEqual(logical_bits(p, "1"), "10")
        self.assertEqual(logical_bits(p, "0"), "01")
        self.assertEqual(check_physical(data.decode(), isa(profile("kingston")))["status"], 0)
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
        verify(p, CODEC, write(p))
        self.assertEqual(logical_bits(p, ""), "01")
