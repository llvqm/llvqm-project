"""The final gate must remain closed without the exact source and index decisions."""
import sys
import tempfile
import unittest
from unittest.mock import patch

import native_decision as gate
from decision import ROOT, package
from native_bundle import save, sha

with patch.object(sys, "path", [str(ROOT/"tests"), *sys.path]):
    import test_native_release as fixture


class Gate(unittest.TestCase):
    def setUp(self):
        # Use disposable synthetic jobs. No release record is ever written to the checkout.
        test = fixture.Products("test_final_matrix_is_independent_of_publication")
        test.setUp()
        self.addCleanup(test.doCleanups)
        self.root = test.root
        self.review = self.root/"review.json"
        self.source = self.root/"source.json"
        save(self.source, dict(commit=fixture.REV, archive=test.data["sourceSha256"]))
        self.ref = dict(schema="llvqm.native-reference/1", revision=fixture.REV, version=package.VERSION,
                        buildRun=fixture.BUILD, productsRun=fixture.SIGN, run=fixture.RUN,
                        archive=test.pin, sourceSha256=test.data["sourceSha256"], teamSha256=test.data["teamSha256"])
        workflow = self.root/"offline-matrix"
        workflow.mkdir()
        save(workflow/"matrix.json", test.join())
        save(workflow/"jobs.json", dict(jobs=test.tasks))
        self.ref.update(matrixSha256=sha(workflow/"matrix.json"), jobsSha256=sha(workflow/"jobs.json"))
        self.files = {}
        for host, item in test.data["packages"].items():
            path = self.root/item["name"]
            path.write_bytes(b"test bytes")
            self.files[path] = item["binding"]["archiveSha256"]
        self.approval = dict(version=package.VERSION, archive=test.pin, agent="fixture", decision="approve", reason="test")

    def decide(self, source="pass"):
        def fixture_digest(path):
            if path in self.files and path.read_bytes() == b"test bytes":
                return self.files[path]
            return sha(path)

        with patch.object(gate, "sha", side_effect=fixture_digest), \
                patch.object(gate.decision, "REFERENCE", self.source), \
                patch.object(gate.package, "check", return_value=self.ref["sourceSha256"]), \
                patch.object(gate.decision, "decide", return_value=dict(verdict=source, reasons=[])):
            return gate.decide(self.ref, self.root, self.root, self.root, review_path=self.review)["verdict"]

    def test_requires_both_decisions(self):
        self.assertEqual(gate.decide(None, self.root, self.root, self.root)["verdict"], "hold")
        self.assertEqual(self.decide(), "hold")
        for change, expected in [({}, "pass"), (dict(archive="0"*64), "hold"),
                                 (dict(decision="hold"), "hold"), (dict(decision="reject"), "fail")]:
            save(self.review, dict(self.approval, **change))
            self.assertEqual(self.decide(), expected)
        save(self.review, self.approval)
        for verdict in ("fail", "hold"):
            self.assertEqual(self.decide(verdict), verdict)

    def test_modified_bytes_reports_or_publisher(self):
        save(self.review, self.approval)
        for path in [*self.files, self.root/"offline-matrix/jobs.json", self.root/"report-linux-x64/standalone.log"]:
            original = path.read_bytes()
            path.write_bytes(b"changed")
            self.assertEqual(self.decide(), "fail")
            path.write_bytes(original)
        self.ref["teamSha256"] = "7"*64
        self.assertEqual(self.decide(), "fail")
