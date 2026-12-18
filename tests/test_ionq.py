import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from llvqm.artifacts import Artifacts, recheck, verify
from llvqm.core import Error, block, flow, instruction as op
from llvqm.ionq import CODEC, decode, read, write
from llvqm.native import lower
from llvqm.profiles import UnknownCapability, profile


def program():
    ir = flow(2, [block([op("x", 0), op("cx", 0, 1), op("measure", 0),
                         op("measure", 1, slot=1)], [0, 1, -1, -2, 0])], 5)
    return lower(ir, "forte", labels=[1, 0])["program"]


class IonQ(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.p = program()
        cls.data = write(cls.p)

    def test_file_and_bits(self):
        with tempfile.TemporaryDirectory() as root, Artifacts(root) as store:
            receipt = store.publish(store.stage(self.p, CODEC), "forte.json")
            path = Path(root) / "forte.json"
            self.assertEqual(path.read_bytes(), self.data)
            doc = json.loads(self.data)
            self.assertEqual(set(doc), {"gateset", "qubits", "circuit"})
            self.assertEqual(doc["gateset"], "native")
            self.assertEqual(doc["qubits"], 3)
            self.assertEqual({g["gate"] for g in doc["circuit"]}, {"gpi", "gpi2", "zz"})
            zz, = [g for g in doc["circuit"] if g["gate"] == "zz"]
            self.assertEqual(zz, dict(gate="zz", angle=0.25, targets=[1, 0]))
            self.assertTrue(all(r["unit"] == "turn" for r in receipt["rounding"]))
            self.assertEqual(receipt["readout"]["output"], [1, 0, -1, -2, 1])
            self.assertEqual(decode(self.p, path, receipt, "010", encoding="wire-order"), "10011")
            self.assertEqual(decode(self.p, path, receipt, "6", encoding="decimal"), "10011")
            with self.assertRaises(UnknownCapability):
                decode(self.p, path, receipt, "010", encoding=None)
            changed = copy.deepcopy(receipt)
            changed["readout"]["output"][1] = 2
            with self.assertRaisesRegex(Error, "readout"):
                recheck(self.p, CODEC, path, changed)
            path.write_bytes(self.data + b"\n")
            with self.assertRaisesRegex(Error, "stale"):
                decode(self.p, path, receipt, "010", encoding="wire-order")

    def test_asymmetric_result_and_padding(self):
        ir = flow(2, [block([op("x", 0), op("measure", 0), op("measure", 1, slot=1)],
                            [0, 1])], 2)
        p = lower(ir, "forte", labels=[2, 0])["program"]
        with tempfile.TemporaryDirectory() as root, Artifacts(root) as store:
            receipt = store.publish(store.stage(p, CODEC), "asymmetric.json")
            path = Path(root) / "asymmetric.json"
            self.assertEqual(json.loads(path.read_bytes())["circuit"],
                             [dict(gate="gpi", target=2, phase=0.0)])
            self.assertEqual(decode(p, path, receipt, "001", encoding="wire-order"), "10")
            self.assertEqual(decode(p, path, receipt, "4", encoding="decimal"), "10")

    def test_inconsistent_tape(self):
        for key, value in (("angle", 1.5707963267948966), ("angle", 0.1),
                           ("targets", [0, 1]), ("targets", [0, 0]),
                           ("targets", [1, 2]), ("gate", "cx")):
            with self.subTest(key=key, value=value):
                obj = json.loads(self.data)
                zz = next(g for g in obj["circuit"] if g["gate"] == "zz")
                zz[key] = value
                with self.assertRaises(Error):
                    verify(self.p, CODEC, json.dumps(obj).encode())
        for field, value in (("gateset", "qis"), ("qubits", 2), ("qubits", False),
                             ("format", "llvqm.ir/1")):
            obj = json.loads(self.data)
            obj[field] = value
            with self.assertRaises(Error):
                verify(self.p, CODEC, json.dumps(obj).encode())
        with self.assertRaises(Error):
            read(json.dumps(self.p["flow"]).encode())
        with self.assertRaisesRegex(Error, "duplicate"):
            read(self.data.replace(b'"qubits":', b'"qubits": 2, "qubits":', 1))

    def test_untrusted_metadata(self):
        bad = copy.deepcopy(self.p)
        bad["flow"]["blocks"][0]["ops"][-1]["wires"] = [2]
        with self.assertRaisesRegex(Error, "readout"):
            verify(bad, CODEC, self.data)
        with patch("llvqm.ionq.profile", return_value=dict(profile("forte"), readout=None)):
            with self.assertRaises(UnknownCapability):
                verify(self.p, CODEC, self.data)
        with tempfile.TemporaryDirectory() as root, Artifacts(root) as store:
            staged = store.stage(self.p, CODEC)
            staged.readout["output"].reverse()
            with self.assertRaisesRegex(Error, "receipt changed"):
                store.publish(staged, "altered.json")
            self.assertFalse((Path(root) / "altered.json").exists())

    def test_negative_and_near_boundary(self):
        ir = flow(1, [block([op("rz", 0, angles=["-pi/2"]),
                             op("ry", 0, angles=["-1/7"]), op("measure", 0)], [0])], 1)
        p = lower(ir, "forte")["program"]
        encoded = write(p)
        verify(p, CODEC, encoded)
        pulses = read(encoded)["pulses"]
        self.assertIn(0.875, [u["turns"] for u in pulses])
        self.assertTrue(all(0 <= u["turns"] <= 1 for u in pulses))
