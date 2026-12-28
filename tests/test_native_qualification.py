"""Validate CI evidence offline. These fixtures can never qualify a release."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
with patch.object(sys, "path", [str(ROOT/"ci"), *sys.path]):
    import native_qualification as q

nb = q.nb
REVISION = "a"*40
BUILD_RUN, RUN = "143", "168"
RUNNERS = {"windows-wsl2": ("Windows", "X64"), "linux-x64": ("Linux", "X64"),
           "macos-arm64": ("macOS", "ARM64"), "macos-intel": ("macOS", "X64")}


class Matrix(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.tasks = []
        for i, (job, host) in enumerate(q.HOST.items()):
            self.tasks.append(dict(name=job, id=6500+i, run_id=int(RUN), run_attempt=1, conclusion="success"))
            self.write(job, host)

    def write(self, job, host, *, artifact=None, archive=None):
        out = self.root/("report-"+job)
        out.mkdir(exist_ok=True)
        common = nb.table({"test": dict(mode=0o644, bytes=1, sha256="b"*64)}, "lean")
        component = nb.table({"backend": dict(mode=0o755, bytes=1, sha256="c"*64)}, ".")
        identity = dict(platform=host, revision=REVISION, leanPin=nb.PIN, leanCommit=nb.LEAN_COMMIT,
                        sdkArchiveVerified=True, leanArchiveSha256=nb.HOSTS[host][3], sourceSha256="d"*64,
                        sharedSha256=common["sha256"], executableSha256="c"*64, abi=nb.HOSTS[host][2],
                        leanTarget=host, version=nb.package.VERSION)
        build_id = nb.package.sha(nb.canonical(identity))
        capabilities = dict(schema="llvqm.capabilities/1", driver="lean", python=False,
                            lean=dict(pin=nb.PIN, commit=nb.LEAN_COMMIT, target=host),
                            version=nb.package.VERSION, defaultLinker="rust",
                            commands=sorted(q.compat.TOOLS), buildId=build_id, executableSha256="c"*64,
                            hostABI=identity["abi"])
        nb.save(out/"BUNDLE.json", dict(schema=nb.SCHEMA, identity=identity, common=common, component=component,
                                        buildId=build_id, capabilities=capabilities))
        comparisons = {}
        for layout in q.LAYOUTS:
            comparison = q.read(q.compat.GOLDEN)
            for name in q.compat.LLVM:
                del comparison["cases"][name]
            backend = dict(capabilities, installation=identity, layout=layout, componentSha256=component["sha256"])
            comparison.update(backend=backend, profile="offline", passed=True, differences=[])
            path = out/(layout+"-cli.json")
            nb.save(path, comparison)
            comparisons[layout] = q.sha(path)
            if layout == "standalone":
                capabilities_hash = nb.package.sha(nb.canonical(backend) + b"\n")
        details = dict(identity=identity, host=host, buildId=build_id, archiveSha256=archive or build_id,
                       manifestSha256=q.sha(out/"BUNDLE.json"), componentSha256=component["sha256"],
                       sharedSha256=common["sha256"], archiveBytes=10, installedBytes=20,
                       apple="pending" if host.startswith("macos") else "inapplicable")
        nb.save(out/"record.json", dict(schema=nb.RECORD, capabilitiesSha256=capabilities_hash, **details))
        q.binding(out/"record.json", out/"binding.json", REVISION, BUILD_RUN,
                  artifact or str(100+list(nb.HOSTS).index(host)))
        runner, arch = RUNNERS[job]
        keys = ["embedded", "standalone"]
        wsl = None
        if runner == "Windows":
            keys.extend(["embedded-mounted", "standalone-mounted"])
            wsl = dict(distribution="Ubuntu-24.04", version=2, machine="x86_64", kernel="linux-WSL2")
        logs = {}
        for key in keys:
            path = out/(key+".log")
            path.write_text(q.smoke_log(key.split("-")[0]))
            logs[key] = q.sha(path)
        nb.save(out/"report.json", dict(**details, schema=q.SCHEMA, status="passed", job=job, run=RUN, attempt="1",
                binding=q.read(out/"binding.json"), runnerOS=runner, runnerArch=arch, machine=nb.HOSTS[host][1],
                wsl=wsl, logs=logs, comparisons=comparisons, rejected=["missing-standard", "missing-backend", "same-version",
                                             "duplicate", "wrong-host"], releaseEligible=False))

    def join(self):
        return q.join(self.root, self.tasks, REVISION, RUN, BUILD_RUN)

    def test_matrix_is_offline_only(self):
        report = self.join()
        self.assertFalse(report["releaseEligible"])
        self.assertEqual(report["apple"], "pending")
        self.assertEqual(set(report["rows"]), set(RUNNERS))
        self.assertEqual({item["jobId"] for item in report["rows"].values()}, set(range(6500, 6504)))
        self.assertEqual(report["linuxSha256"], report["rows"]["windows-wsl2"]["archiveSha256"])

    def test_local_input_and_provenance(self):
        out = self.root/"report-macos-arm64"
        path = out/"record.json"
        host = q.HOST["macos-arm64"]
        checksum = q.sha(path)
        link = q.local_binding(path, REVISION, checksum, host)
        self.assertEqual(link["recordSha256"], checksum)
        self.assertNotIn("run", link)
        self.assertNotIn("artifact", link)
        for digest, target, revision in [("a"*64, host, REVISION), (checksum, "linux-x86_64", REVISION),
                                         (checksum, host, "b"*40)]:
            with self.subTest(target=target, revision=revision), self.assertRaises(ValueError):
                q.local_binding(path, revision, digest, target)
        report = q.read(out/"report.json")
        report.update(schema=q.LOCAL, job="local", run=None, attempt=None, binding=link)
        q.save(out/"report.json", report)
        with self.assertRaisesRegex(ValueError, "wrong run"):
            self.join()

    def test_missing_skipped_or_stale_job(self):
        for field, value in [("name", "unknown"), ("run_attempt", 2), ("conclusion", "skipped"), ("run_id", 123)]:
            with self.subTest(field=field), patch.dict(self.tasks[1], {field: value}):
                with self.assertRaisesRegex(ValueError, "missing passing"):
                    self.join()
        (self.root/"report-macos-intel/report.json").unlink()
        with self.assertRaises(FileNotFoundError):
            self.join()

    def test_partial_rerun_uses_the_attempt_that_produced_each_report(self):
        first = list(self.tasks)
        self.tasks.extend(dict(task, run_attempt=2, id=task["id"]+100) for task in first)
        path = self.root/"report-windows-wsl2/report.json"
        report = q.read(path)
        report["attempt"] = "2"
        q.save(path, report)
        rows = self.join()["rows"]
        for task in first:
            job = task["name"]
            self.assertEqual(rows[job]["jobId"], task["id"] + (100 if job == "windows-wsl2" else 0))
        # A later successful check cannot supply evidence for a missing original job.
        self.tasks.remove(next(task for task in first if task["name"] == "linux-x64"))
        with self.assertRaisesRegex(ValueError, "missing passing Actions job linux-x64"):
            self.join()

    def test_windows_must_reuse_exact_linux_package(self):
        for opts in [dict(artifact="999"), dict(archive="0"*64)]:
            self.write("windows-wsl2", "linux-x86_64", **opts)
            with self.assertRaisesRegex(ValueError, "identical Linux artifact"):
                self.join()

    def test_reject_incomplete_or_altered_reports(self):
        out = self.root/"report-windows-wsl2"
        for field, value in [("wsl", None), ("runnerOS", "Linux"), ("runnerArch", "ARM64"),
                             ("rejected", []), ("attempt", "0"), ("archiveBytes", 111)]:
            self.write("windows-wsl2", "linux-x86_64")
            report = q.read(out/"report.json")
            report[field] = value
            q.save(out/"report.json", report)
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.join()
        for name in ["standalone-mounted.log", "embedded.log", "standalone-cli.json", "embedded-cli.json",
                     "record.json", "BUNDLE.json"]:
            self.write("windows-wsl2", "linux-x86_64")
            (out/name).write_text("changed\n")
            with self.subTest(file=name), self.assertRaises(ValueError):
                self.join()

    def test_partial_smoke_or_comparison_with_fresh_digest(self):
        out = self.root/"report-windows-wsl2"
        for key in ("standalone", "embedded-mounted"):
            self.write("windows-wsl2", "linux-x86_64")
            path = out/(key+".log")
            path.write_text(path.read_text().split("\n", 1)[1])
            report = q.read(out/"report.json")
            report["logs"][key] = q.sha(path)
            q.save(out/"report.json", report)
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "smoke"):
                self.join()
        for mutation in ("missing", "changed", "wrong build", "wrong layout", "missing layout"):
            self.write("windows-wsl2", "linux-x86_64")
            path = out/"embedded-cli.json"
            comparison = q.read(path)
            if mutation == "missing":
                del comparison["cases"]["typed-failure"]
            elif mutation == "changed":
                comparison["cases"]["change-select"]["sha256"] = "a"*64
            elif mutation == "wrong build":
                comparison["backend"]["buildId"] = "8"*64
            elif mutation == "wrong layout":
                comparison["backend"]["layout"] = "standalone"
            q.save(path, comparison)
            report = q.read(out/"report.json")
            report["comparisons"]["embedded"] = q.sha(path)
            if mutation == "missing layout":
                del report["comparisons"]["standalone"]
            q.save(out/"report.json", report)
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                self.join()

    def test_wsl2_distribution_version_kernel_and_architecture(self):
        listing = self.root/"wsl-list.txt"
        with patch.object(q.platform, "freedesktop_os_release", return_value=dict(ID="ubuntu", VERSION_ID="24.04")), \
             patch.object(q.platform, "release", return_value="6.6.87-microsoft-standard-WSL2"), \
             patch.object(q.platform, "machine", return_value="x86_64"):
            for line in ["* Ubuntu-24.04 Running 1", "Ubuntu Running 2", "Ubuntu-24.04 Running 12",
                         "Other Running 2\n* Ubuntu-24.04 Running 1"]:
                listing.write_text(line)
                with self.assertRaisesRegex(ValueError, "WSL version 2"):
                    q.wsl_identity(listing)
            listing.write_text("\ufeff NAME  STATE VERSION\n* Ubuntu-24.04  Running  2  \n")
            self.assertEqual(q.wsl_identity(listing)["version"], 2)
            for method, value in [("release", "6.8.0-generic"), ("machine", "arm64"),
                                  ("freedesktop_os_release", dict(ID="ubuntu", VERSION_ID="22.04"))]:
                with patch.object(q.platform, method, return_value=value), self.assertRaises(ValueError):
                    q.wsl_identity(listing)


if __name__ == "__main__":
    unittest.main()
