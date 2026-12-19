"""Small independent witnesses for the three offline target contracts."""
import json
import unittest
from pathlib import Path

from llvqm import qir
from llvqm.core import Error, instruction, kernel
from llvqm.physical import check_physical
from llvqm.profiles import DEVICES, UnknownCapability, forte_bits, inspect, isa, profile

FIXTURES = Path(__file__).parent / "fixtures" / "targets"


def row(name, *wires, angles=()):
    return dict(line=1, depth=0, op=instruction(name, *wires, angles=angles))


class Contracts(unittest.TestCase):
    def test_incomplete(self):
        for device in DEVICES:
            data = profile(device)
            for key in data:
                with self.subTest(device=device, missing=key):
                    partial = data.copy()
                    partial.pop(key)
                    self.assertEqual(inspect(partial, [], data["unit"])["status"], 3)

    def test_forte(self):
        data = profile("forte")
        native = json.loads((FIXTURES / "forte.json").read_bytes())
        self.assertEqual(native["gateset"], "native")
        x, zz = native["circuit"]
        rows = [row(x["gate"], x["target"], angles=[str(x["phase"])]),
                row(zz["gate"], *zz["targets"], angles=[str(zz["angle"])])]
        self.assertEqual(inspect(data, rows, "turn")["status"], 0)
        self.assertEqual(inspect(data, rows, "radian")["status"], 1)
        for bad in (row("zz", 0, 1, angles=["0.25000000000000000001"]),
                    row("measure", 0), row("if_else"), row("x", 0)):
            self.assertEqual(inspect(data, [bad], "turn")["status"], 1)
        for value, encoding in [("10", "wire-order"), ("1", "decimal")]:
            self.assertEqual(forte_bits(value, [0, 1], 2, encoding), "10")
            self.assertEqual(forte_bits(value, [1, 0], 2, encoding), "01")
        with self.assertRaises(UnknownCapability):
            forte_bits("10", [0, 1], 2, None)


class IBM(unittest.TestCase):
    def test_classical_addresses_and_definitions(self):
        target = isa(profile("kingston"))
        prefix = 'OPENQASM 3.0; include "stdgates.inc"; bit[1] c; '
        good = prefix + 'c[0] = measure $0; if (c[0]) { x $1; }'
        self.assertEqual(check_physical(good, target)["status"], 0)
        for bad in (good.replace("if (c[0])", "if (c[1])"),
                    good.replace("c[0] =", "c[7] ="),
                    good.replace("c[0] =", "foo[0] ="),
                    prefix + "if (c[0]) { x $1; }",
                    prefix + "gate cz a,b { x a; } cz $0, $1;",
                    prefix + "if_else $0;", prefix + "if_else(pi) $5, $99999;"):
            with self.subTest(bad=bad), self.assertRaises(Error):
                check_physical(bad, target)
        with self.assertRaisesRegex(Error, "reserved"):
            inspect(profile("kingston"), [row("if_else", 0)], "radian")

    def test_physical(self):
        source = (FIXTURES / "kingston.qasm").read_text()
        data = profile("kingston")
        target = isa(data)
        self.assertEqual(len(data["coupling"]), 352)
        self.assertEqual(check_physical(source, target)["status"], 0)
        for before, after in [("cz $0, $1", "cz $0, $2"), ("$1", "$156"),
                              ("sx $1;", "if (c[0]) { x $1; }"),
                              ("sx $1;", "c[1] = measure $1;"), ("sx $1;", "reset $1;")]:
            with self.subTest(after=after):
                report = check_physical(source.replace(before, after), target)
                self.assertEqual(report["status"], 1, report)
        unknown = row("measure", 0)
        del unknown["depth"]
        self.assertEqual(inspect(data, [unknown], "radian")["status"], 3)


class H2(unittest.TestCase):
    def test_bitcode(self):
        from quantinuum_qircheck import qircheck
        source = (FIXTURES / "h2.ll").read_text()
        data = qir.assemble(source)
        program = kernel(qir.parse(qir.disassemble(data)))
        qircheck(data)
        entry = program["blocks"][-1]
        self.assertEqual(entry["test"], 0)
        self.assertEqual(program["blocks"][entry["one"]]["ops"], [instruction("x", 1)])
        self.assertEqual(program["blocks"][entry["zero"]]["ops"], [])
        self.assertEqual(inspect(profile("h2"), [row("x", 1)], "radian")["status"], 0)
        self.assertEqual(inspect(profile("h2"), [row("x", 56)], "radian")["status"], 1)
        # These modules pass the local QIR parser. The pinned vendor checker
        # rejects the local SX intrinsic and reused output label, respectively.
        for mutant in (source.replace("__x__", "__sx__"), source.replace("ptr @out1", "ptr @out0")):
            other = qir.assemble(mutant)
            kernel(qir.parse(qir.disassemble(other)))
            from quantinuum_qircheck.qircheck import ValidationError
            with self.assertRaises(ValidationError):
                qircheck(other)
        with self.assertRaisesRegex(Error, "expected QIR 2"):
            qir.parse(qir.disassemble(qir.assemble(source.replace(
                '!"qir_major_version", i32 2', '!"qir_major_version", i32 1'))))
