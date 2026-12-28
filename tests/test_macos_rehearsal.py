"""Only inert metadata and stub identities take part in these tests."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
with patch.object(sys, "path", [str(ROOT/"ci"), *sys.path]):
    import macos_rehearsal as rehearsal

ARM, INTEL = "aarch64-apple-darwin", "x86_64-apple-darwin"
REV = "a"*40


class MacRehearsal(unittest.TestCase):
    def test_staged_inputs(self):
        with tempfile.TemporaryDirectory() as tmp:
            pkg = Path(tmp)/"unsigned.pkg"
            pkg.write_bytes(b"mock package")
            checksum = rehearsal.sha(pkg)
            receipt = dict(schema=rehearsal.SCHEMA, revision=REV, target=ARM, stage="dry-run",
                           package=rehearsal.identity(ARM, REV), unsignedSha256=checksum, releaseEligible=False)
            rehearsal.validate_inputs(receipt, pkg, REV, ARM, checksum)
            for changes in (dict(target=INTEL), dict(revision="0"*40), dict(stage="private-rehearsal"),
                            dict(releaseEligible=True), dict(unsignedSha256="1"*64)):
                with self.assertRaises(ValueError):
                    rehearsal.validate_inputs(dict(receipt, **changes), pkg, REV, ARM, checksum)
            pkg.write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "unsigned input differs"):
                rehearsal.validate_inputs(receipt, pkg, REV, ARM, checksum)

    def test_target_and_translation(self):
        self.assertNotEqual(rehearsal.identity(ARM, REV), rehearsal.identity(INTEL, REV))
        with patch.object(rehearsal.platform, "system", return_value="Darwin"), \
                patch.object(rehearsal.platform, "machine", return_value="x86_64"), \
                patch.object(rehearsal, "run", return_value="1"):
            with self.assertRaisesRegex(ValueError, "wrong native host"):
                rehearsal.host(ARM)
            with self.assertRaisesRegex(ValueError, "Rosetta"):
                rehearsal.host(INTEL)

    def test_missing_identity(self):
        with self.assertRaisesRegex(ValueError, "Application"):
            rehearsal.identities({"LLVQM_TEAM_ID": "AAAAAA0111"})
        with patch.object(rehearsal, "run", return_value="") as command:
            with self.assertRaisesRegex(ValueError, "Application"):
                rehearsal.verify_identity_access("absent", "also absent", "not a profile")
            self.assertEqual(command.call_count, 1)

    def test_no_implicit_private_run(self):
        with patch.dict(rehearsal.os.environ, {}, clear=True), patch.object(rehearsal, "run") as command:
            with self.assertRaisesRegex(ValueError, "manual private workflow"):
                rehearsal.private_rehearsal(None)
            command.assert_not_called()
