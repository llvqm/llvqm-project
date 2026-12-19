"""Exercise the Linux assessment on the CI build or the retained v0.1.0 archive."""
from copy import deepcopy
import os
from pathlib import Path
import tempfile
import unittest

from decision import RELEASES, ROOT, agent_review, package, read
from linux_decision import (EVIDENCE, REFERENCE, REVIEW, SOURCE, check_logs, decide, linux)


class PublishedEvidence(unittest.TestCase):
    def test_original_record_and_transcripts(self):
        name = "v0.1.0-linux-x86_64"
        original = read(RELEASES/(name+"-candidate.json"))
        source = read(RELEASES/"v0.1.0-candidate.json")
        self.assertEqual((original["sourceArchive"], original["sourceInventory"]),
                         (source["archive"], source["source"]))
        self.assertEqual(len(original["files"]), 121)
        self.assertEqual(original["layout"], "external")
        check_logs(original, RELEASES/name)
        agent_review(original, RELEASES/(name+"-review.json"))


class LinuxAssessment(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        dist = ROOT/"dist"
        cls.source = dist/package.NAME
        cls.ref = read(REFERENCE) if REFERENCE.exists() else None
        cls.source_ref = read(SOURCE) if SOURCE.exists() else None
        if (dist/"linux"/linux.NAME).is_file():
            cls.folder = dist/"linux"
            cls.archive = cls.folder/linux.NAME
            cls.candidate = read(cls.folder/linux.REFERENCE)
            # This is a development build. Supply its source identity for the
            # engineering checks only. Leave the real agent decision untouched.
            cls.identity = dict(schema="llvqm.reference/1", version=package.VERSION,
                                archive=cls.candidate["sourceArchive"], source=cls.candidate["sourceInventory"])
        elif "SUITE_ROOT" not in os.environ and cls.ref and cls.source_ref and (dist/linux.NAME).is_file():
            cls.folder = EVIDENCE
            cls.archive = dist/linux.NAME
            cls.candidate = cls.ref
            cls.identity = cls.source_ref
        elif "SUITE_ROOT" not in os.environ:
            raise unittest.SkipTest("no local Linux bundle to assess")
        else:
            raise RuntimeError("missing Linux CI output")

    def test_exact_archive_and_approval(self):
        result = decide(self.candidate, self.identity, self.archive, self.source, self.folder)
        for gate in ("identity", "files", "smoke"):
            self.assertEqual(result["gates"][gate], "pass", result)
        self.assertEqual(result["files"], len(self.candidate["files"]))
        self.assertFalse(any("__pycache__" in p or p.endswith(".pyc") for p in self.candidate["files"]))
        if self.candidate["layout"] == "embedded":
            self.assertIn(linux.MANIFEST, self.candidate["files"])
            for name in linux.NOTICES:
                self.assertIn("third-party/" + name, self.candidate["files"])
            with self.assertRaisesRegex(ValueError, "inventory"):
                linux.inspect(self.archive, self.source, "0"*40)
        review = read(REVIEW) if REVIEW.exists() else None
        if review and self.candidate["archive"] == review["archive"]:
            expected = {"approve": "pass", "reject": "fail", "hold": "hold"}[review["decision"]]
            self.assertEqual(result["verdict"], expected)
        else:
            self.assertEqual(result["verdict"], "hold")
            self.assertNotIn("review", result)
            stale = decide(self.ref, self.source_ref, self.archive, self.source)
            self.assertEqual(stale["verdict"], "hold")
            self.assertNotIn("review", stale)

    def test_source_and_bundle_are_separate(self):
        result = decide(self.candidate, self.identity, self.archive, self.source, self.folder,
                        REVIEW.with_name("v" + package.VERSION + "-review.json"))
        self.assertEqual(result["verdict"], "hold")
        self.assertNotIn("review", result)
        wrong = dict(self.identity, archive="different")
        result = decide(self.candidate, wrong, self.archive, self.source, self.folder)
        self.assertEqual(result["gates"]["identity"], "unverified")
        self.assertNotIn("review", result)

    def test_changed_inventory_and_logs(self):
        altered = deepcopy(self.candidate)
        del altered["files"][linux.KERNEL]
        result = decide(altered, self.identity, self.archive, self.source, self.folder)
        self.assertEqual((result["verdict"], result["gates"]["files"]), ("fail", "fail"))
        altered = deepcopy(self.candidate)
        altered["logs"][next(iter(altered["logs"]))] = "different"
        with self.assertRaisesRegex(ValueError, "transcript differs"):
            check_logs(altered, self.folder)
        with tempfile.TemporaryDirectory() as tmp:
            result = decide(self.candidate, self.identity, self.archive, self.source, Path(tmp))
            self.assertEqual(result["gates"]["smoke"], "unverified")
            self.assertEqual(result["verdict"], "hold")
