import hashlib
import json
import math
import tempfile
import unittest
from dataclasses import replace
from decimal import Decimal, localcontext
from pathlib import Path

from llvqm.artifacts import Artifacts, Codec, quantize, recheck, strict_json, verify
from llvqm.core import Error
from llvqm.profiles import UnknownCapability

PROGRAM = dict(device="test", revision="1", angle="pi/2", placement=[1, 0],
               branch=dict(slot=3, one=2, zero=1), output=[2, 0], gate="rx")


def expected(program, rounding):
    return dict(unit="turn", value=rounding(program["angle"], "turn"),
                operands=program["placement"], branch=program["branch"],
                output=program["output"], gate=program["gate"])


def encoded(program):
    return json.dumps(dict(unit="turn", value=0.25, operands=[1, 0],
                           branch=dict(slot=3, one=2, zero=1), output=[2, 0],
                           gate="rx"), indent=2).encode()


CODEC = Codec("test", ".json", encoded, expected, strict_json,
              lambda data, result: {"device": "checked"})


class ArtifactsTest(unittest.TestCase):
    def test_angle_digit_limit_is_a_processing_limit(self):
        from llvqm.search import diagnostic
        with self.assertRaisesRegex(UnknownCapability, "exact circuit angle") as found:
            quantize("pi/" + "9"*4301, "turn")
        failure = diagnostic(found.exception, "readback")
        self.assertEqual((failure["code"], failure["severity"]), ("angle-limit", "unverified"))

    def test_exact_readback(self):
        self.assertEqual(verify(PROGRAM, CODEC, encoded(PROGRAM))["checks"]["readback"], "checked")
        for key, change in [
            ("unit", "radian"), ("value", math.nextafter(0.25, 1.0)),
            ("gate", "ry"), ("branch", dict(slot=3, one=1, zero=2)),
            ("output", [0, 2]), ("operands", [0, 1]), ("operands", [True, False]),
        ]:
            with self.subTest(field=key):
                doc = strict_json(encoded(PROGRAM))
                doc[key] = change
                with self.assertRaisesRegex(Error, key):
                    verify(PROGRAM, CODEC, json.dumps(doc).encode())
        for bad in [b'{"gate":1,"gate":1}', b"[NaN]", b"[1e400]", b"[Infinity]"]:
            with self.assertRaises(Error):
                strict_json(bad)
        stale = dict(PROGRAM, output=[1, 0])
        with self.assertRaisesRegex(Error, "output"):
            verify(stale, CODEC, encoded(PROGRAM))
        with self.assertRaises(UnknownCapability):
            verify(PROGRAM, replace(CODEC, check=lambda *_: {"isa": "unverified"}), encoded(PROGRAM))

    def test_same_bytes(self):
        calls = []
        def write(program):
            calls.append(program)
            return encoded(program) + b"\n " * len(calls)
        codec = replace(CODEC, write=write)
        with tempfile.TemporaryDirectory() as tmp:
            with Artifacts(tmp) as stage:
                a = stage.stage(PROGRAM, codec)
                b = stage.stage(PROGRAM, codec)
                self.assertNotEqual(a.path, b.path)
                self.assertNotEqual(a.sha256, b.sha256)
                original = b.path.stat()
                a.path.write_bytes(b.path.read_bytes())
                with self.assertRaisesRegex(Error, "changed"):
                    stage.publish(a, "bad.json")
                report = stage.publish(b, "best.json")
                final = Path(tmp) / "best.json"
                self.assertEqual(report["sha256"], hashlib.sha256(final.read_bytes()).hexdigest())
                self.assertEqual(original.st_ino, final.stat().st_ino)
                recheck(PROGRAM, codec, final, report)
                with self.assertRaisesRegex(Error, "stale"):
                    recheck(dict(PROGRAM, revision="2"), codec, final, report)
                with self.assertRaisesRegex(Error, "readbackHash"):
                    recheck(PROGRAM, codec, final, dict(report, readbackHash="0"*64))
                final.write_bytes(final.read_bytes()+b" ")
                with self.assertRaisesRegex(Error, "stale"):
                    recheck(PROGRAM, codec, final, report)
                self.assertEqual(len(calls), 2)
                with self.assertRaisesRegex(Error, "stale"):
                    stage.publish(b, "again.json")
            self.assertEqual(list(Path(tmp).iterdir()), [final])
            with Artifacts(tmp) as stage, self.assertRaisesRegex(Error, "foreign"):
                stage.publish(a, "stale.json")

    def test_rounding(self):
        x, report = quantize("pi/3", "radian")
        self.assertEqual(x.hex(), "0x1.0c152382d7366p+0")
        self.assertGreater(Decimal(report["absoluteErrorUpperBound"]), 0)
        self.assertLess(Decimal(report["absoluteErrorUpperBound"]), Decimal("2e-16"))
        self.assertEqual(quantize("-pi/2", "turn", periodic=True)[0], 0.75)
        # An ordinary binary64 multiply/add would lose the tiny remainder.
        self.assertNotEqual(quantize("pi+-3141592653589793/1000000000000000", "radian")[0], 0)
        self.assertEqual(quantize("pi/2", "turn")[1]["absoluteErrorUpperBound"], "0")
        with self.assertRaises(UnknownCapability):
            quantize("pi", "grad")
        with self.assertRaises(UnknownCapability):
            quantize("pi", "radian", precision=None)
        with self.assertRaises(Error):
            quantize("theta", "radian")

    def test_quantization_against_independent_decimal_reference(self):
        # 100-place reference independent of the interval algorithm.
        with localcontext() as ctx:
            ctx.prec = 96
            pi = Decimal("3.1415926535897932384626433832795028841971693993751058209749445923078"
                         "164062862089986280348253421170679")
            for r in [-3091, -1, 0, 1, 1234567]:
                for k in [-37, -3, 1, 48]:
                    text = f"{r}/19+{k}*pi/13"
                    rad = Decimal(r)/19 + pi*Decimal(k)/13
                    for unit, ref in (("radian", rad), ("turn", rad/(2*pi))):
                        x, record = quantize(text, unit)
                        self.assertEqual(x.hex(), float(ref).hex())
                        self.assertLessEqual(abs(Decimal.from_float(x) - ref),
                                             Decimal(record["absoluteErrorUpperBound"]))
