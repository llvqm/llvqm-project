"""Offline rehearsal checks with inert payloads and stub identities."""
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
with patch.object(sys, "path", [str(ROOT/"ci"), *sys.path]):
    import macos_rehearsal as rehearsal
    import macos_notary as notary

ARM, INTEL = "aarch64-apple-darwin", "x86_64-apple-darwin"
REV = "a"*40
TEAM = "AAAAAA0111"
CONFIG = dict(LLVQM_TEAM_ID=TEAM, LLVQM_DEVELOPER_ID_APPLICATION=f"Developer ID Application: Test ({TEAM})",
              LLVQM_DEVELOPER_ID_INSTALLER=f"Developer ID Installer: Test ({TEAM})")
LAUNCH = dict(checker="pass", bell="11", draws=2, path="empty")


def dry_receipt(checksum, target=ARM):
    cpu = rehearsal.TARGETS[target]
    return dict(schema=rehearsal.SCHEMA, revision=REV, target=target, stage="dry-run",
                package=rehearsal.identity(target, REV), unsignedSha256=checksum, releaseEligible=False,
                sourceSha256="b"*64, leanSha256="c"*64, deploymentTarget="15.0",
                system=dict(cpu=cpu, xcode="Xcode 16.4", macOS="15.8.3"),
                leanPin="leanprover/lean4:v4.36.0", files={}, expandedLaunch=LAUNCH,
                lean=f"Lean (version 4.36.0, {cpu}-apple-darwin24.6.0, commit "
                     f"{rehearsal.native_bundle.LEAN_COMMIT}, Release)",
                developerID="pending", notarization="pending", installation="pending")


def stage(folder, target=ARM):
    pkg = folder/"rehearsal.unsigned.pkg"
    pkg.write_bytes(b"mock package")
    dry = dry_receipt(rehearsal.sha(pkg), target)
    rehearsal.write(folder/"receipt.json", dry)
    return SimpleNamespace(input=folder, target=target, revision=REV, credentials="none",
                           receipt_sha256=rehearsal.sha(folder/"receipt.json"),
                           unsigned_sha256=dry["unsignedSha256"], output=folder/"out")


class MacRehearsal(unittest.TestCase):
    def test_staged_inputs(self):
        with tempfile.TemporaryDirectory() as tmp:
            pkg = Path(tmp)/"unsigned.pkg"
            pkg.write_bytes(b"mock package")
            checksum = rehearsal.sha(pkg)
            receipt = dry_receipt(checksum)
            rehearsal.validate_inputs(receipt, pkg, REV, ARM, checksum)
            for changes in (dict(target=INTEL), dict(revision="0"*40), dict(stage="private-rehearsal"),
                            dict(releaseEligible=True), dict(unsignedSha256="1"*64),
                            dict(deploymentTarget="14.0"), dict(notarization="Accepted"),
                            dict(lean=dry_receipt(checksum, INTEL)["lean"]), dict(leanPin="4.35"),
                            dict(lean=receipt["lean"].replace("611c11", "aaaaff")),
                            dict(system=dict(receipt["system"], cpu="x86_64")), dict(expandedLaunch={})):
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

    def test_package_ownership_and_directory_modes(self):
        entries = [".\t40755\t0\t0"] + [
            f"./{name}\t40755\t0\t0" for name in ("bin", "examples", "notices", "notices/lean",
                                                "notices/libuv", "notices/mimalloc")]
        entries.extend(f"./{name}\t100755\t0\t0" for name in rehearsal.TOOLS)
        entries.extend(f"./{name}\t100644\t0\t0" for name in rehearsal.FILES if name not in rehearsal.TOOLS)
        listing = "\n".join(entries)
        rehearsal.check_bom(listing)
        for bad in (listing.replace("40755", "40700"), listing.replace("100755", "100777"),
                    listing.replace("100644", "120644"), listing.replace("\t0\t0", "\t0\t1"),
                    listing + "\n" + entries[0], "\n".join(entries[1:])):
            with self.assertRaisesRegex(ValueError, "modes or ownership"):
                rehearsal.check_bom(bad)

    def test_expanded_tree(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)/"payload"
            for name in sorted(rehearsal.DIRECTORIES):
                (root/name).mkdir()
                (root/name).chmod(0o755)
            for name in rehearsal.FILES:
                (root/name).write_bytes(b"fixture")
                (root/name).chmod(0o755 if name in rehearsal.TOOLS else 0o644)
            image = dict(os="macos", cpu="arm64", minimum="15.0")
            with patch.object(rehearsal.host_image, "inspect", return_value=image):
                self.assertEqual(len(rehearsal.inspect_tree(root, "arm64")), 12)
                with self.assertRaisesRegex(ValueError, "architecture"):
                    rehearsal.inspect_tree(root, "x86_64")
                image["minimum"] = "16.0"
                with self.assertRaisesRegex(ValueError, "deployment"):
                    rehearsal.inspect_tree(root, "arm64")
                image["minimum"] = "15.0"
                (root/"bin").chmod(0o700)
                with self.assertRaisesRegex(ValueError, "mode"):
                    rehearsal.inspect_tree(root, "arm64")
                (root/"bin").chmod(0o755)
                (root/"notices"/"other").symlink_to(root/"bin")
                with self.assertRaisesRegex(ValueError, "file set"):
                    rehearsal.inspect_tree(root, "arm64")

    def test_native_preflight_is_offline_by_default(self):
        for target in (ARM, INTEL):
            with self.subTest(target=target), tempfile.TemporaryDirectory() as tmp:
                args = stage(Path(tmp), target)
                system = dry_receipt(args.unsigned_sha256, target)["system"]
                with patch.object(rehearsal, "host", return_value=system), \
                        patch.object(rehearsal, "check_revision"), \
                        patch.object(rehearsal.package, "write", return_value="b"*64), \
                        patch.object(rehearsal, "expand") as expand, \
                        patch.object(rehearsal, "smoke", return_value=LAUNCH), \
                        patch.object(rehearsal, "run") as command:
                    result = rehearsal.preflight(args)
                    command.assert_not_called()
                    self.assertEqual(expand.call_args.args[3], rehearsal.TARGETS[target])
                    self.assertEqual(result["stage"], "preflight")
                    self.assertEqual(result["identityAccess"], "unchecked")
                    self.assertEqual(result["profileAccess"], "unchecked")
                    self.assertFalse(result["releaseEligible"])
                    self.assertEqual(json.loads((args.output/"preflight.json").read_bytes()), result)

    def test_changed_receipt_source_and_package_rejected_before_credentials(self):
        for change in ("receipt", "source", "package"):
            with self.subTest(change=change), tempfile.TemporaryDirectory() as tmp:
                args = stage(Path(tmp))
                args.credentials = "all"
                if change == "receipt":
                    args.receipt_sha256 = "0"*64
                elif change == "package":
                    (args.input/"rehearsal.unsigned.pkg").write_bytes(b"modified")
                with patch.object(rehearsal, "host", return_value={"cpu": "arm64"}), \
                        patch.object(rehearsal, "check_revision"), \
                        patch.object(rehearsal.package, "write", return_value="d"*64), \
                        patch.object(rehearsal, "verify_identity_access") as keys, \
                        patch.object(rehearsal, "expand") as expand:
                    with self.assertRaisesRegex(ValueError, "differs"):
                        rehearsal.preflight(args)
                    keys.assert_not_called()
                    expand.assert_not_called()
                    self.assertFalse(args.output.exists())

    def test_sign_only_never_uses_a_profile_or_installs(self):
        with tempfile.TemporaryDirectory() as tmp:
            args = stage(Path(tmp))
            dry = dry_receipt(args.unsigned_sha256)
            with patch.dict(rehearsal.os.environ, dict(CONFIG, LLVQM_NOTARY_PROFILE="unused"), clear=True), \
                    patch.object(rehearsal, "reviewed_input", return_value=(dry, dry["system"], Path(tmp))), \
                    patch.object(rehearsal, "verify_identity_access") as keys, \
                    patch.object(rehearsal, "sign_package", return_value=("d"*64, {})), \
                    patch.object(rehearsal, "run") as command:
                result = rehearsal.sign_local(args)
                keys.assert_called_once_with(CONFIG["LLVQM_DEVELOPER_ID_APPLICATION"],
                                             CONFIG["LLVQM_DEVELOPER_ID_INSTALLER"], None)
                command.assert_not_called()
                self.assertEqual(result["stage"], "local-signing")
                self.assertEqual(result["notarization"], "pending")
                self.assertEqual(result["installation"], "pending")
                self.assertFalse(result["releaseEligible"])
                self.assertNotIn("submissionId", result)
                self.assertNotIn("unused", (args.output/"signing.json").read_text())

    def test_no_automatic_signing_or_install(self):
        with patch.dict(rehearsal.os.environ, dict(CI="true", GITHUB_ACTIONS="true",
                        LLVQM_PRIVATE_REHEARSAL="approved", GITHUB_EVENT_NAME="workflow_dispatch",
                        GITHUB_REF="refs/heads/test", GITHUB_SHA=REV), clear=True), \
                patch.object(rehearsal, "reviewed_input") as check:
            args = SimpleNamespace(revision=REV)
            with self.assertRaisesRegex(ValueError, "unavailable in CI"):
                rehearsal.sign_local(args)
            with self.assertRaisesRegex(ValueError, "manual private workflow"):
                rehearsal.private_rehearsal(args)
            rehearsal.os.environ.update(GITHUB_REF="refs/heads/main", GITHUB_SHA="0"*40)
            with self.assertRaisesRegex(ValueError, "manual private workflow"):
                rehearsal.private_rehearsal(args)
            check.assert_not_called()

    def test_identity_and_timestamp_checks(self):
        installer = CONFIG["LLVQM_DEVELOPER_ID_INSTALLER"]
        valid = "    Signed with a trusted timestamp on: 2026-12-29\n    1. " + installer
        with patch.object(rehearsal, "run", return_value=valid) as check:
            rehearsal.verify_installer("mock.pkg", installer)
            self.assertTrue(check.call_args.kwargs["private"])
            for bad in (valid.replace("1. ", "2. "), valid + " extra", valid.splitlines()[-1]):
                check.return_value = bad
                with self.assertRaisesRegex(ValueError, "installer identity or timestamp"):
                    rehearsal.verify_installer("mock.pkg", installer)
        with patch.object(rehearsal, "run", return_value='"identity"') as keys:
            with self.assertRaisesRegex(ValueError, "Installer"):
                rehearsal.verify_identity_access("identity", "missing", None)
            self.assertEqual(keys.call_count, 2)
        with self.assertRaisesRegex(ValueError, "notary profile"):
            rehearsal.identities(CONFIG)

    def test_notary_submission_id_saved_before_wait(self):
        job = "00000000-1111-2222-3333-444444444444"
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            signed = folder/"submitted.pkg"
            signed.write_bytes(b"fake payload")
            digest = rehearsal.sha(signed)
            with patch.object(rehearsal, "run", side_effect=[json.dumps(dict(id=job)),
                                                            ValueError("timeout"),
                                                            json.dumps(dict(id=job, status="In Progress"))]) as command:
                with self.assertRaisesRegex(ValueError, "pending"):
                    rehearsal.notarize(signed, digest, "fixture")
                self.assertIn("--no-wait", command.call_args_list[0].args)
                self.assertEqual(command.call_args_list[1].args[2:4], ("wait", job))
                self.assertEqual(json.loads((folder/"submission.json").read_bytes()),
                                 dict(id=job, status="submitted", submittedSha256=digest))
                with self.assertRaises(FileExistsError):
                    rehearsal.notarize(signed, digest, "fixture")
                self.assertEqual(command.call_count, 3)

    def test_notary_log_must_match_both_submission_and_digest(self):
        job = "abcde012-1111-2222-3333-444444444444"
        for change in ({}, {"status": "Invalid"}, {"issues": [{"severity": "warning"}]},
                       {"jobId": "different"}, {"sha256": "0"*64}):
            with self.subTest(change=change), tempfile.TemporaryDirectory() as tmp:
                signed = Path(tmp)/"submitted.pkg"
                signed.write_bytes(b"fake archive")
                digest = rehearsal.sha(signed)
                log = Path(tmp)/"notary-log.json"
                body = dict(jobId=job.upper(), status="Accepted", sha256=digest.upper(), issues=None)
                rehearsal.write(log, dict(body, **change))
                replies = [json.dumps(dict(id=job)), json.dumps(dict(id=job, status="Accepted")), ""]
                with patch.object(rehearsal, "run", side_effect=replies) as call:
                    if change:
                        with self.assertRaises(ValueError):
                            rehearsal.notarize(signed, digest, "fixture")
                    else:
                        self.assertEqual(rehearsal.notarize(signed, digest, "fixture"), (job, rehearsal.sha(log)))
                    self.assertTrue(all(c.kwargs["private"] for c in call.call_args_list))


class NotaryLifecycle(unittest.TestCase):
    """Simulated notary and ticket responses. No credential or network access."""

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        folder = Path(temporary.name)
        self.pkg = folder/"distribution.signed.pkg"
        self.pkg.write_bytes(b"reviewed bytes")
        self.digest = rehearsal.sha(self.pkg)
        data = dict(dry_receipt("a"*64), stage="distribution-signing", developerID="verified",
                    schema=notary.distribution.SCHEMA, host="macos-arm64", signedSha256=self.digest)
        rehearsal.write(folder/"signing.json", data)
        self.args = SimpleNamespace(input=folder, records=folder/"private", revision=REV, target=ARM,
                                    signing_sha256=rehearsal.sha(folder/"signing.json"),
                                    signed_sha256=self.digest, action="check", distribution=True)
        self.output = self.args.records/self.digest
        self.job = "abcd1234-1234-5678-9123-0123456789ab"
        self.events = []
        self.status = "Accepted"
        self.log = dict(jobId=self.job.upper(), status="Accepted", sha256=self.digest, issues=[])
        workflow = dict(GITHUB_REPOSITORY="llvqm/llvqm-project", GITHUB_ACTIONS="true",
                        GITHUB_EVENT_NAME="workflow_dispatch", GITHUB_REF="refs/heads/main", GITHUB_SHA=REV,
                        GITHUB_WORKFLOW_REF="llvqm/llvqm-project/.github/workflows/macos-distribution.yml@refs/heads/main",
                        RUNNER_ENVIRONMENT="github-hosted")
        for item in [patch.dict(rehearsal.os.environ, workflow, clear=True),
                     patch.object(rehearsal, "host", return_value={"cpu": "arm64"}),
                     patch.object(rehearsal, "verify_installer", return_value=("installer", TEAM)),
                     patch.object(notary.distribution.nb, "platform_id", return_value="macos-arm64"),
                     patch.object(notary.distribution, "verify_inputs"),
                     patch.object(notary.distribution, "verify_signed"),
                     patch.object(notary.distribution, "final_payload"), patch.object(rehearsal, "run", self.invoke)]:
            item.start()
            self.addCleanup(item.stop)

    def invoke(self, exe, command, action, *args, **kwargs):
        self.assertTrue(kwargs["private"])
        if exe == "/usr/sbin/spctl":
            self.assertEqual((command, action, args[0]), ("--assess", "--type", "install"))
            self.events.append("Gatekeeper")
            return ""
        self.assertEqual(exe, "/usr/bin/xcrun")
        self.events.append(action)
        if command == "stapler":
            if action == "staple":
                args[0].write_bytes(args[0].read_bytes()+b"-ticket")
            return ""
        self.assertEqual(command, "notarytool")
        self.assertIn("--keychain-profile", args)
        if action == "history":
            return "{}"
        if action == "submit":
            self.assertTrue((self.output/"upload.json").exists())
            self.assertEqual(rehearsal.sha(args[0]), self.digest)
            return json.dumps(dict(id=self.job))
        self.assertEqual(args[0], self.job)
        if action == "wait":
            return json.dumps(dict(id=self.job, status=self.status))
        self.assertEqual(action, "log")
        rehearsal.write(args[-1], self.log)
        return ""

    def start(self):
        rehearsal.os.environ["LLVQM_NOTARY_PROFILE"] = "fixture-private"
        self.args.action = "submit"
        self.assertEqual(notary.process(self.args)["status"], "submitted")
        self.args.action = "finish"

    def test_check_needs_no_profile_and_rejects_changes(self):
        self.assertEqual(notary.process(self.args)["status"], "checked")
        for key, value in (("target", INTEL), ("signing_sha256", "0"*64), ("revision", "b"*40),
                           ("signed_sha256", "c"*64)):
            with patch.object(self.args, key, value), self.assertRaises(ValueError):
                notary.process(self.args)
        self.args.action = "submit"
        with self.assertRaisesRegex(ValueError, "notary profile"):
            notary.process(self.args)
        self.pkg.write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "signed package differs"):
            notary.process(self.args)
        self.assertFalse(self.output.exists())
        self.assertEqual(self.events, [])

    def test_one_upload_can_resume_and_staple_without_installing(self):
        self.start()
        with patch.object(self.args, "action", "submit"), self.assertRaisesRegex(ValueError, "reserved"):
            notary.process(self.args)
        self.status = "In Progress"
        with self.assertRaisesRegex(ValueError, "pending"):
            notary.process(self.args)
        self.status = "Accepted"
        result = notary.process(self.args)
        self.assertEqual(result["notarization"], "Accepted")
        self.assertEqual(result["installation"], "pending")
        self.assertFalse(result["releaseEligible"])
        self.assertEqual(result["submittedSha256"], rehearsal.sha(self.pkg))
        final = self.output/"finished/payload"/notary.distribution.name("macos-arm64")
        self.assertEqual(result["stapledSha256"], rehearsal.sha(final))
        self.assertNotEqual(result["submittedSha256"], result["stapledSha256"])
        self.assertEqual(self.events, ["history", "submit", "wait", "wait", "log", "staple", "validate", "Gatekeeper"])
        for path in self.output.rglob("*.json"):
            self.assertNotIn("fixture-private", path.read_text())
        with self.assertRaisesRegex(ValueError, "already finished"):
            notary.process(self.args)

    def test_bad_receipt_or_different_submitted_bytes_stop_before_apple(self):
        self.start()
        path = self.output/"submission.json"
        old = path.read_bytes()
        for change in (dict(id="not a uuid"), dict(status="pending"), dict(submittedSha256="d"*64)):
            path.write_text(json.dumps(dict(json.loads(old), **change)))
            with self.assertRaises(ValueError):
                notary.process(self.args)
        path.unlink()
        with self.assertRaisesRegex(ValueError, "interrupted"):
            notary.process(self.args)
        path.write_bytes(old)
        (self.output/"submitted.pkg").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "submitted bytes changed"):
            notary.process(self.args)
        self.assertEqual(self.events, ["history", "submit"])

    def test_refusal_keeps_log_and_never_staples(self):
        self.start()
        self.status = self.log["status"] = "Invalid"
        with self.assertRaisesRegex(ValueError, "not accept"):
            notary.process(self.args)
        self.assertEqual(json.loads((self.output/"notary-log.json").read_bytes()), self.log)
        self.assertNotIn("staple", self.events)
        self.assertFalse((self.output/"finished").exists())

    def test_rehearsal_cannot_be_uploaded(self):
        self.args.distribution = False
        for self.args.action in ("submit", "finish"):
            with self.assertRaisesRegex(ValueError, "only a signed distribution"):
                notary.process(self.args)
        self.assertEqual(self.events, [])
        self.assertFalse(self.output.exists())

    def test_never_submit_from_pr_or_untrusted_runner(self):
        for key, wrong in [("GITHUB_ACTIONS", ""), ("GITHUB_REPOSITORY", "fork/example"),
                           ("GITHUB_EVENT_NAME", "pull_request"), ("GITHUB_REF", "refs/heads/other"),
                           ("GITHUB_SHA", "c"*40), ("GITHUB_WORKFLOW_REF", "other"),
                           ("RUNNER_ENVIRONMENT", "self-hosted")]:
            with patch.dict(rehearsal.os.environ, {key: wrong}), self.assertRaisesRegex(ValueError, "protected"):
                self.start()
        self.assertEqual(self.events, [])


def exercise_native_preflight(folder):
    """Run the three refusal cases against real CI inputs, without credentials."""
    import shutil
    import subprocess
    source = Path(folder)
    raw = source/"receipt.json"
    data = json.loads(raw.read_bytes())
    pre = json.loads((source/"preflight.json").read_bytes())
    target = data["target"]
    require = rehearsal.require
    require(pre["inventory"] == "verified" and pre["identityAccess"] == pre["profileAccess"] == "unchecked"
            and pre["target"] == target and pre["revision"] == data["revision"]
            and pre["receiptSha256"] == rehearsal.sha(raw)
            and pre["unsignedSha256"] == data["unsignedSha256"], "expected credential-free preflight")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        def reject(reason, cpu, path, *options):
            env = dict(HOME=tmp, PATH="/usr/bin:/bin:/usr/sbin:/sbin", LLVQM_TEAM_ID=TEAM)
            result = subprocess.run([sys.executable, "-B", ROOT/"ci/macos_rehearsal.py", "preflight",
                                     "--revision", data["revision"], "--target", cpu, "--input", path,
                                     "--receipt-sha256", pre["receiptSha256"],
                                     "--unsigned-sha256", pre["unsignedSha256"], "--output", work/"unexpected",
                                     *options], cwd=ROOT, env=env, capture_output=True, text=True)
            require(result.returncode == 2 and result.stderr.rstrip().endswith("error: "+reason)
                    and not (work/"unexpected").exists(), "expected refusal for "+reason)
            print("Rejected", reason)

        reject("wrong native host", INTEL if target == ARM else ARM, source)
        changed = work/"changed"
        shutil.copytree(source, changed)
        with (changed/"rehearsal.unsigned.pkg").open("ab") as pkg:
            pkg.write(b"x")
        reject("unsigned input differs from the approved package", target, changed)
        reject("missing or invalid Developer ID Application identity", target, source, "--credentials", "signing")


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--native":
        exercise_native_preflight(sys.argv[2])
    else:
        unittest.main()
