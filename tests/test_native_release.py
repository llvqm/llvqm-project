"""Bind the last four checks to exact products, with no credentials or installer calls."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_native_qualification as fixture

q = fixture.q
nb, release = q.nb, q.release
product = release.product
REV, BUILD, SIGN, RUN = fixture.REVISION, "168", "202", "220"


class Products(unittest.TestCase):
    def setUp(self):
        test = fixture.Matrix("test_matrix_is_offline_only")
        test.setUp()
        self.addCleanup(test.doCleanups)
        self.root = test.root
        self.tasks = [dict(task, run_id=int(RUN)) for task in test.tasks]
        original = test.join()
        original["buildRun"] = BUILD
        for job, row in original["rows"].items():
            host = row["host"]
            directory = self.root/("report-"+job)
            before = row["binding"]
            before["run"] = BUILD
            record = q.read(directory/"record.json")
            name = nb.archive_name(host)+".tar.gz"
            record.update(name=name, sourceArchive=nb.package.NAME, releaseEligible=False)
            nb.save(directory/"record.json", record)
            before["recordSha256"] = nb.sha(directory/"record.json")
            report = q.read(directory/"report.json")
            report.update(binding=before, run=RUN, installation=None)
            if host in product.TARGET:
                apple = dict(product=product.header(host), teamSha256="1"*64, inputRecordSha256=before["recordSha256"],
                             inputArchiveSha256=before["archiveSha256"], signingSha256="2"*64, notaryLogSha256="3"*64,
                             submittedSha256="4"*64, stapledSha256=nb.package.sha(host.encode()), notarization="Accepted",
                             gatekeeper="verified", stapler="verified")
                record.update(apple=apple, name=product.name(host), archiveSha256=apple["stapledSha256"])
                binding = self.root/("binding-"+host)
                binding.mkdir()
                nb.save(directory/"record.json", record)
                nb.save(binding/"record.json", record)
                q.binding(binding/"record.json", binding/"binding.json", REV, SIGN, str(1000+int(before["artifact"])))
                report.update(installation=product.installation_record(record), binding=q.read(binding/"binding.json"),
                              archiveSha256=record["archiveSha256"], apple=apple)
            nb.save(directory/"report.json", report)
        self.origin = self.root/"matrix.json"
        nb.save(self.origin, original)
        self.rows = release.original(self.origin, nb.sha(self.origin), REV, BUILD)
        self.data = release.make_index(self.rows, self.root, REV, BUILD, SIGN, nb.sha(self.origin))
        self.path = self.root/"index.json"
        nb.save(self.path, self.data)
        self.pin = nb.sha(self.path)
        for job in q.HOST:
            path = self.root/("report-"+job)/"report.json"
            nb.save(path, dict(q.read(path), inputsSha256=self.pin))

    def join(self):
        return q.join(self.root, self.tasks, REV, RUN, BUILD, index_path=self.path, approved=self.pin)

    def test_final_matrix_is_independent_of_publication(self):
        outcome = self.join()
        self.assertEqual(outcome["apple"], "verified")
        self.assertFalse(outcome["releaseEligible"])
        self.assertEqual(outcome["inputsSha256"], self.pin)
        for job, row in outcome["rows"].items():
            if job in ("linux-x64", "windows-wsl2"):
                self.assertEqual(row["binding"], self.rows["linux-x64"]["binding"])
                self.assertIsNone(row["installation"])
            else:
                self.assertEqual(row["binding"]["run"], SIGN)
                self.assertEqual(row["installation"]["stapledSha256"], row["archiveSha256"])
        with self.assertRaises(ValueError):
            q.join(self.root, self.tasks, REV, RUN, BUILD)

    def test_reviewed_build_and_index_are_both_required(self):
        for args in [("0"*64, REV, BUILD), (self.pin, "d"*40, BUILD), (self.pin, REV, RUN)]:
            with self.assertRaises(ValueError):
                release.load(self.path, *args)
        for mutation in [dict(run=RUN), dict(apple="verified"), dict(offlineChecks="failed"), dict(releaseEligible=True)]:
            nb.save(self.origin, dict(q.read(self.origin), **mutation))
            with self.assertRaises(ValueError):
                release.original(self.origin, nb.sha(self.origin), REV, BUILD)
        self.path.write_text(self.path.read_text()+" ")
        with self.assertRaisesRegex(ValueError, "reviewed digest"):
            self.join()

    def test_cannot_substitute_packages_or_repack_linux(self):
        for host in nb.HOSTS:
            entry = self.data["packages"][host]
            record = q.read(self.root/("report-"+release.JOBS[host])/"record.json")
            with self.assertRaises(ValueError):
                release.verify(self.data, dict(entry["binding"], artifact="300"), record)
            with self.assertRaises(ValueError):
                release.verify(self.data, entry["binding"], dict(record, name="different"))
        copied = deepcopy(self.data)
        copied["packages"][release.LINUX]["binding"] = dict(self.data["packages"][release.LINUX]["binding"], artifact="99")
        nb.save(self.path, copied)
        with self.assertRaisesRegex(ValueError, "rebuilt Linux"):
            release.load(self.path, nb.sha(self.path), REV, BUILD)

    def test_rehearsal_pending_rejection_and_wrong_team(self):
        host = "macos-x86_64"
        record = q.read(self.root/"report-macos-intel/record.json")
        entry = self.data["packages"][host]
        apple = record["apple"]
        for change in (dict(notarization="pending"), dict(gatekeeper="skipped"), dict(stapler="missing"),
                       dict(product=product.header(host, preview=True)), dict(teamSha256="e"*64),
                       dict(submittedSha256=apple["stapledSha256"]), dict(inputRecordSha256="c"*64),
                       dict(inputArchiveSha256="e"*64), dict(notaryLogSha256="")):
            with self.subTest(change=change), self.assertRaises(ValueError):
                release.verify(self.data, entry["binding"], dict(record, apple=dict(apple, **change)))
        with self.assertRaises(ValueError):
            release.verify(self.data, entry["binding"], dict(record, apple="pending"))

    def test_all_four_reports_must_identify_these_files(self):
        for job in q.HOST:
            path = self.root/("report-"+job)/"report.json"
            report = q.read(path)
            for change in [dict(inputsSha256="f"*64), dict(installation=dict(registered=False))]:
                nb.save(path, dict(report, **change))
                with self.subTest(job=job), self.assertRaisesRegex(ValueError, "unverified installation"):
                    self.join()
            nb.save(path, report)
        tasks = deepcopy(self.tasks)
        tasks[1]["id"] = tasks[0]["id"]
        with self.assertRaisesRegex(ValueError, "distinct"):
            q.join(self.root, tasks, REV, RUN, BUILD, index_path=self.path, approved=self.pin)


if __name__ == "__main__":
    unittest.main()
