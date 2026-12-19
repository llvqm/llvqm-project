"""Exercise the independent gates with the extracted build's real output."""
from copy import deepcopy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

if "SUITE_ROOT" in os.environ:
    os.environ["LLVQM_ROOT"] = os.environ["SUITE_ROOT"]

from decision import (FILES, ROOT, REFERENCE, REVIEW, SUITES, agent_review, checksum, ci, decide,
                      files, package, proofs, read)
from llvqm.core import digest
from llvqm.report import render_report


def fixture_reference(report):
    """Exercise the checks before this build has a recorded release.

    The CI identifiers are test doubles. Never save this object or use it in the CLI.
    """
    head = "1"*40
    hashes = dict(archive=report["archive"], source=report["source"], audit=report["auditHash"])
    runs = {event: dict(head=head, run=i, all_job=i+2, jobs=dict.fromkeys(SUITES, "success"), **hashes)
            for i, event in enumerate(("push", "pull_request"), 1)}
    return dict(schema="llvqm.reference/1", version=report["version"], head=head, commit="0"*40,
                ci=runs, tests=report["tests"], profiles=report["profiles"], **hashes,
                examples={k: v["input"] for k, v in report["examples"].items()})


class Assessment(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.archive = ROOT/"dist"/package.NAME
        archive_hash = checksum(cls.archive)
        candidates = sorted((ROOT/"dist/checks").glob("candidate-*/candidate.json"),
                            key=lambda p: p.stat().st_mtime_ns, reverse=True)
        cls.evidence = next((p.parent for p in candidates if read(p)["archive"] == archive_hash), None)
        if cls.evidence is None:
            raise RuntimeError("generate candidate evidence under dist/checks, see evaluation/README.md")
        cls.report = read(cls.evidence/"candidate.json")
        cls.recorded = read(REFERENCE) if REFERENCE.exists() else None
        cls.pending = cls.recorded is None or cls.recorded["archive"] != archive_hash
        cls.ref = fixture_reference(cls.report) if cls.pending else cls.recorded

    def test_recorded_decision(self):
        # A development build must stay on hold even when an older approval exists.
        result = decide(self.recorded, self.archive, self.evidence)
        cmd = [sys.executable, ROOT/"evaluation/decision.py", self.archive, self.evidence]
        proc = subprocess.run(cmd, capture_output=True, text=True)
        self.assertEqual(json.loads(proc.stdout), result)
        if self.pending:
            self.assertEqual((result["verdict"], proc.returncode), ("hold", 3))
            self.assertNotIn("review", result)
            return
        expected, gate = "hold", "unverified"
        review = read(REVIEW) if REVIEW.exists() else None
        if review and all(review[k] == self.recorded[k] for k in ("version", "archive")):
            self.assertEqual(result["review"], review)
            expected = gate = {"approve": "pass", "reject": "fail", "hold": "hold"}[review["decision"]]
        self.assertEqual(result["gates"], dict(identity="pass", ci="pass", proofs="pass",
                                              files="pass", agent=gate), result)
        self.assertEqual(result["verdict"], expected)
        self.assertNotIn("observed", result)
        self.assertEqual(result["tests"], self.ref["tests"])
        self.assertEqual(result["audited"], len(self.report["audit"]["results"]))
        self.assertEqual(result["rechecked"], 6)
        self.assertEqual(proc.returncode, {"pass": 0, "hold": 3, "fail": 1}[expected], proc.stderr)

    def test_agent_confirmation(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/"review.json"

            def check():
                return decide(self.ref, self.archive, self.evidence, path)

            self.assertEqual(check()["verdict"], "hold")
            record = dict(version=self.ref["version"], archive=self.ref["archive"],
                          agent="test agent", reason="fixture")
            for decision, verdict in (("approve", "pass"), ("hold", "hold"), ("reject", "fail")):
                path.write_text(json.dumps(dict(record, decision=decision)))
                result = check()
                self.assertEqual(result["verdict"], verdict, result)
                self.assertEqual(result["gates"]["agent"], verdict)
            path.write_text(json.dumps(dict(record, decision="approve")))
            result = decide(dict(self.ref, audit="changed"), self.archive, self.evidence, path)
            self.assertEqual((result["verdict"], result["gates"]["agent"]), ("fail", "pass"))
            path.write_text(json.dumps(dict(record, decision="approve", archive="0"*64)))
            result = check()
            self.assertEqual((result["verdict"], result["gates"]["agent"]), ("hold", "unverified"))
            self.assertNotIn("review", result)

    def test_invalid_review(self):
        review = dict(version=self.ref["version"], archive=self.ref["archive"],
                      agent="test agent", decision="approve", reason="fixture")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/"review.json"
            for changes in (dict(version="other"), dict(agent=" "), dict(reason=None),
                            dict(decision=True), dict(decision="unknown")):
                path.write_text(json.dumps(dict(review, **changes)))
                with self.subTest(changes=changes), self.assertRaises(ValueError):
                    agent_review(self.ref, path)
            for text in ("{", "[]", "{}", '{"decision":"reject","decision":"approve"}'):
                path.write_text(text)
                with self.assertRaises(ValueError):
                    agent_review(self.ref, path)

    def test_stale_candidate(self):
        self.assertEqual(decide(None, self.archive, self.evidence)["verdict"], "hold")
        for key in ("version", "archive", "source"):
            result = decide(dict(self.ref, **{key: "different"}), self.archive, self.evidence)
            self.assertEqual((result["verdict"], result["gates"]["identity"]), ("hold", "unverified"))
        with tempfile.TemporaryDirectory() as tmp:
            changed = Path(tmp)/package.NAME
            changed.write_bytes(self.archive.read_bytes() + b" ")
            result = decide(self.ref, changed, self.evidence)
            self.assertEqual(result["gates"]["identity"], "unverified")

    def test_ci_evidence(self):
        for event in ("push", "pull_request"):
            ref = deepcopy(self.ref)
            ref["ci"][event]["jobs"].pop("all")
            with self.assertRaisesRegex(ValueError, "incomplete CI"):
                ci(ref, self.report, self.evidence)
            ref = deepcopy(self.ref)
            ref["ci"][event]["head"] = "different"
            with self.assertRaisesRegex(ValueError, "incomplete CI"):
                ci(ref, self.report, self.evidence)
        duplicate = deepcopy(self.ref)
        duplicate["ci"]["push"] = duplicate["ci"]["pull_request"]
        with self.assertRaisesRegex(ValueError, "duplicated CI run"):
            ci(duplicate, self.report, self.evidence)
        report = deepcopy(self.report)
        report["tests"]["integration"] -= 1
        with self.assertRaisesRegex(ValueError, "suite totals"):
            ci(self.ref, report, self.evidence)

    def test_audit_is_independent(self):
        wrong = deepcopy(self.report)
        wrong["audit"]["pipeline"] = "unverified"
        with self.assertRaises(ValueError):
            proofs(self.ref, wrong, self.evidence)
        ref = dict(self.ref, audit="different")
        with self.assertRaisesRegex(ValueError, "audit digest"):
            proofs(ref, self.report, self.evidence)

    def test_wiring_requires_readback(self):
        # A newly inventoried file still has to implement the checked physical program.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)/"bundle"
            shutil.copytree(self.evidence, root)
            manifest, html = root/"order.json", root/"order.html"
            build = read(manifest)
            path = root/Path(build["directory"]).name/"kingston.qasm"
            changed = path.read_bytes().replace(b"x $0;", b"x $1;")
            self.assertNotEqual(changed, path.read_bytes())
            path.write_bytes(changed)
            item = build["devices"]["kingston"]
            item["artifact"]["sha256"] = checksum(path)
            report = item["search"]
            binding = report["candidates"][report["selected"]]["evidence"]
            binding["fields"]["artifact"] = checksum(path)
            binding["sha256"] = digest(binding["fields"])
            manifest.write_text(json.dumps(build))
            html.write_text(render_report(build))
            bundle = deepcopy(self.report)
            case = bundle["examples"]["order"]
            case.update(manifest=checksum(manifest), html=checksum(html))
            case["devices"]["kingston"]["sha256"] = checksum(path)
            with self.assertRaisesRegex(ValueError, "readback"):
                files(self.ref, bundle, root)

    def test_move_and_recheck(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)/"evidence"
            shutil.copytree(self.evidence, root)
            run = root/Path(read(root/"order.json")["directory"]).name
            files(self.ref, self.report, root)
            for name in FILES.values():
                file = run/name
                before = file.read_bytes()
                file.write_bytes(before+b"\n")
                result = decide(self.ref, self.archive, root)
                self.assertEqual(result["verdict"], "fail", result)
                self.assertEqual(result["gates"]["files"], "fail")
                self.assertEqual(result["gates"]["proofs"], "pass")
                file.write_bytes(before)
            (run/"stale.qasm").write_text("old output")
            with self.assertRaisesRegex(ValueError, "output directory differs"):
                files(self.ref, self.report, root)
            (root/"bell.html").write_text("stale report")
            with self.assertRaisesRegex(ValueError, "report changed"):
                files(self.ref, self.report, root)


if __name__ == "__main__":
    unittest.main()
