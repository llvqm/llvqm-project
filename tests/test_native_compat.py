"""Exercise the public CLI against a checked-in reference from v0.1.3."""
from copy import deepcopy
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
with patch.object(sys, "path", [str(ROOT/"ci"), *sys.path]):
    import native_compat as compat


class Contracts(unittest.TestCase):
    def setUp(self):
        self.golden = json.loads(compat.GOLDEN.read_bytes())

    def test_surface_and_examples(self):
        cases = self.golden["cases"]
        self.assertEqual(self.golden["reference"], compat.REFERENCE)
        self.assertEqual(len(cases), 56)
        self.assertEqual({c["command"] for c in cases.values()}, compat.TOOLS)
        self.assertEqual({c["exit"] for c in cases.values()}, {0, 1, 2, 3})
        self.assertEqual(set(cases) & compat.LLVM, compat.LLVM)
        for name, row in cases.items():
            self.assertRegex(row["sha256"], r"^[0-9a-f]{64}$", name)
            self.assertTrue(row["args"] and row["check"], name)
        for file in compat.SAMPLES:
            data = (ROOT/"examples"/file).read_bytes().replace(b"\r\n", b"\n")
            self.assertEqual(compat.sha(data), self.golden["files"][file], file)

    def test_reference_and_case_mismatch(self):
        result = deepcopy(self.golden)
        result["cases"]["feedback"]["sha256"] = "b"*64
        result["cases"]["ordered"]["exit"] = False
        self.assertEqual(compat.compare(self.golden, result, False), ["feedback", "ordered"])
        for field in ("schema", "reference", "files"):
            with self.subTest(field=field), self.assertRaises(ValueError):
                compat.compare(self.golden, {**result, field: {}}, False)
        with tempfile.TemporaryDirectory() as tmp:
            wrong = Path(tmp)/"source.tar.gz"
            wrong.write_bytes(b"wrong archive")
            with self.assertRaisesRegex(ValueError, "digest"):
                compat.check_reference(wrong, Path(tmp))

    def test_offline_has_no_ambient_tools(self):
        with tempfile.TemporaryDirectory() as tmp:
            env = compat.Corpus(ROOT/"bin/llvqm", Path(tmp), offline=True).env
        self.assertEqual(env["PATH"], "")
        # An empty PATH alone still permits Homebrew and system LLVM discovery.
        for name in ("LLVM_BIN", "LLVQM_PYTHON", "PYTHONHOME", "LEAN_SYSROOT", "LEAN_PATH"):
            self.assertEqual(env[name], "/absent", name)

    def test_offline_requires_all_base_commands(self):
        result = deepcopy(self.golden)
        for name in compat.LLVM:
            del result["cases"][name]
        self.assertEqual(compat.compare(self.golden, result, True), [])
        with self.assertRaisesRegex(ValueError, "cases"):
            compat.compare(self.golden, result, False)
        del result["cases"]["imported"]
        with self.assertRaisesRegex(ValueError, "cases"):
            compat.compare(self.golden, result, True)


class Native(unittest.TestCase):
    def test_public_cli(self):
        with tempfile.TemporaryDirectory(prefix="LLVQM reference ") as work:
            output = compat.evaluate(ROOT/"bin/llvqm", Path(work))
        self.assertEqual(output["differences"], [])
        self.assertIs(output["passed"], True)
        self.assertEqual(output["profile"], "full")


if __name__ == "__main__":
    unittest.main()
