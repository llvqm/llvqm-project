from concurrent.futures import ThreadPoolExecutor
import copy
import json
import math
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

from llvqm import core
from llvqm.artifacts import Artifacts, recheck, verify
from llvqm.core import Error, block, flow, instruction as op
from llvqm.forte import terminal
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

    def lean(self, data=None, angles=None, program=None):
        """Ask the checker executable directly, without the Python reader."""
        text = (self.data if data is None else data).decode()
        found = re.findall(r'"(?:phase|angle)": (\S+)', text)
        return core.check(dict(program=program or self.p, text=text,
                               angles=found if angles is None else angles), "--ionq")

    def test_lean_checks_every_character(self):
        self.assertEqual(self.lean(), terminal(self.p))
        text = self.data.decode()
        # Any single deletion, and any single replacement outside the numbers, is refused.
        with ThreadPoolExecutor(4) as pool:
            def refused(data):
                try:
                    self.lean(data.encode())
                except Error:
                    return True
                return False
            tested = [text[:i] + text[i+1:] for i in range(0, len(text), 7)]
            tested += [text[:i] + "0" + text[i+1:] for i in range(3, len(text), 7)
                       if not text[i].isdigit()]
            self.assertEqual([t for t, ok in zip(tested, pool.map(refused, tested)) if not ok], [])
        for old, new in (('"qubits": 3', '"qubits": 4'), ('"native"', '"qis"'), ('"gpi2"', '"gpi"'),
                         ('"target": 1', '"target": 0'), ('"qubits":', '"qubits": 2,\n  "qubits":'),
                         ("}\n", '}\n{"x": 1}\n'), ("\n", "\r\n")):
            changed = text.replace(old, new, 1)
            self.assertNotEqual(changed, text)
            with self.subTest(old=old), self.assertRaises(Error):
                self.lean(changed.encode())
        pulses = json.loads(text)["circuit"]
        for i in range(len(pulses)-1):
            doc = json.loads(text)
            doc["circuit"][i], doc["circuit"][i+1] = pulses[i+1], pulses[i]
            if doc["circuit"] != pulses:
                with self.subTest(exchanged=i), self.assertRaises(Error):
                    self.lean((json.dumps(doc, indent=2) + "\n").encode())

    def test_lean_checks_angles(self):
        ir = flow(2, [block([op("rz", 0, angles=["1/7"]), op("ry", 0, angles=["-1/7"]),
                             op("cx", 0, 1), op("measure", 0), op("measure", 1, slot=1)], [0, 1])], 2)
        p = lower(ir, "forte")["program"]
        text = write(p).decode()
        found = re.findall(r'"(?:phase|angle)": (\S+)', text)
        self.assertEqual(self.lean(text.encode(), program=p), terminal(p))
        i = next(i for i, x in enumerate(found) if len(x) > 12)
        x = float(found[i])
        near = json.dumps(math.nextafter(x, 1))

        def replace(new):
            return text.replace(f": {found[i]}\n", f": {new}\n", 1).encode()

        # The next binary64 number stays inside the stated bound. Python requires the nearest.
        self.lean(replace(near), program=p)
        with self.assertRaisesRegex(Error, "readback number mismatch"):
            verify(p, CODEC, replace(near))
        for new in (json.dumps(x + 2**-40), json.dumps(x - 2**-40), json.dumps(x + 1), json.dumps(-x),
                    "0" + found[i], "+" + found[i], found[i] + "e", found[i] + "e99999", "NaN", "1/2",
                    found[i].replace(".", ","), found[i][1:], "0x1", "٠.5"):
            with self.subTest(new=new), self.assertRaises(Error):
                self.lean(replace(new), program=p)
        # A list that differs from the numbers in the file never passes.
        for angles in (found[1:], found + ["0.0"], found[:i] + [near] + found[i+1:]):
            with self.assertRaises(Error):
                self.lean(text.encode(), angles, p)
        with self.assertRaisesRegex(Error, "Forte target"):
            self.lean(text.encode(), program=dict(p, angleUnit="turn"))

    def test_codec_requires_lean(self):
        with patch("llvqm.ionq.kernel_check", side_effect=Error("refused")):
            with self.assertRaisesRegex(Error, "refused"):
                verify(self.p, CODEC, self.data)
        # Valid JSON with the same content is still not the checked text.
        with self.assertRaisesRegex(Error, "text of the exact target"):
            verify(self.p, CODEC, json.dumps(json.loads(self.data)).encode())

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
        # 1/7 rad as a part of a turn. Negative axes wrap into the range [0, 1].
        r = 1/(14*math.pi)
        for u, turns in zip(pulses, [0.25, 0.75 + r, 0, 0.875 - r/2], strict=True):
            self.assertAlmostEqual(u["turns"], turns, places=14)
            self.assertTrue(0 <= u["turns"] <= 1)
