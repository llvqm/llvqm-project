"""Credential-free checks for protected distribution jobs and encrypted retries."""
import base64
import os
from pathlib import Path
import secrets
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
with patch.object(sys, "path", [str(ROOT/"ci"), *sys.path]):
    import macos_ci as ci


def transfer():
    """Exercise the hosted GnuPG binary on throwaway bytes only."""
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        context = dict(host="macos-arm64", kind="pending", run="10")
        password = secrets.token_urlsafe(32)
        for filename in ci.PENDING:
            (base/filename).write_bytes(secrets.token_bytes(8192))
        archive = base/"private.gpg"
        ci.seal(base, ci.PENDING, archive, password, context)
        ci.unseal(archive, base/"opened", ci.PENDING, password, context)
        for name in ci.PENDING:
            if ci.sha(base/name) != ci.sha(base/"opened"/name):
                raise ValueError("private transfer changed bytes")
        for i, (key, binding) in enumerate(((password, dict(context, run="20")),
                                            (secrets.token_urlsafe(32), context))):
            try:
                ci.unseal(archive, base/str(i), ci.PENDING, key, binding)
            except ValueError:
                continue
            raise ValueError("incorrect passphrase or workflow accepted")
        print("Encrypted transfer and rejection checks passed")


class CI(unittest.TestCase):
    def test_secret_scope_and_retry(self):
        with patch.dict(os.environ, {"LLVQM_KEY": "private"}, clear=True):
            self.assertEqual(ci.take(("KEY",)), dict(KEY="private"))
            self.assertNotIn("LLVQM_KEY", os.environ)
            with self.assertRaisesRegex(ValueError, "protected environment"):
                ci.take(("KEY",))
        env = dict(LLVQM_REVISION="a"*40, LLVQM_HOST="macos-arm64", LLVQM_BUILD_RUN="88",
                   LLVQM_MATRIX_SHA256="b"*64, GITHUB_RUN_ID="99", GITHUB_RUN_ATTEMPT="2")
        with patch.object(ci.product, "release_host"), patch.object(ci, "take") as credentials:
            for action in ("sign", "submit"):
                with self.assertRaisesRegex(ValueError, "existing"):
                    ci.run(action, env)
            credentials.assert_not_called()

    def test_signing_import_and_cleanup(self):
        team = "AAAAAA0000"
        names = ['Developer ID '+kind+': fixture ('+team+')' for kind in ("Application", "Installer")]
        values = dict(TEAM_ID=team)
        for kind in ("APPLICATION", "INSTALLER"):
            values[kind+"_P12_BASE64"] = base64.b64encode(kind.encode()).decode()
            values[kind+"_P12_PASSWORD"] = "passphrase"
        events, paths = [], []

        def fake(*args):
            events.append(args[0])
            if args[0] == "list-keychains" and "-s" not in args:
                return '"/original keychain"'
            if args[0] == "find-identity":
                return "\n".join('"'+name+'"' for name in names)
            if args[0] == "import":
                paths.append(args[1])
                self.assertEqual(args[1].read_text(), args[1].stem)
                self.assertNotIn("-A", args)
            return ""

        with patch.object(ci, "security", side_effect=fake) as calls:
            with self.assertRaisesRegex(ValueError, "failure"):
                with ci.signing_keys(values) as actual:
                    self.assertEqual(actual, (team, *names))
                    self.assertTrue(all(not p.exists() for p in paths))
                    raise ValueError("failure")
            self.assertEqual(events[-2:], ["list-keychains", "delete-keychain"])
            self.assertEqual(calls.call_args_list[-2].args[-1], "/original keychain")
            self.assertEqual(len(paths), 2)
            names[0] += " (other)"
            with self.assertRaisesRegex(ValueError, "matching Developer ID"):
                with ci.signing_keys(values):
                    self.fail()
            self.assertEqual(events[-1], "delete-keychain")

    def test_team_api_key_is_temporary(self):
        values = dict(ASC_KEY_ID="ABCDEFGHIJ", ASC_ISSUER_ID="abcd1234-1234-5678-9123-0123456789ab",
                      ASC_KEY_BASE64=base64.b64encode(b"fixture").decode())
        files = []

        def store(*args, **kwargs):
            self.assertTrue(kwargs["private"])
            self.assertEqual(args[1:3], ("notarytool", "store-credentials"))
            self.assertEqual(args[args.index("--issuer")+1], values["ASC_ISSUER_ID"])
            files.append(args[args.index("--key")+1])
            self.assertEqual(files[0].read_bytes(), b"fixture")
            self.assertIn("--validate", args)

        with patch.dict(os.environ, {}, clear=True), patch.object(ci, "security", return_value="") as security, \
                patch.object(ci.mac, "run", side_effect=store):
            with ci.notary_key(values):
                self.assertFalse(files[0].exists())
                opts = ci.mac.notary_options(ci.mac.notary_profile())
                self.assertIn("--keychain", opts)
                self.assertIn(os.environ["LLVQM_NOTARY_KEYCHAIN"], opts)
            self.assertNotIn("LLVQM_NOTARY_PROFILE", os.environ)
            self.assertNotIn("LLVQM_NOTARY_KEYCHAIN", os.environ)
            self.assertEqual(security.call_args.args[0], "delete-keychain")

    def test_workflow_is_manual_and_separates_environments(self):
        workflow = (ROOT/".github/workflows/macos-distribution.yml").read_text()
        self.assertIn("workflow_dispatch:", workflow)
        self.assertNotIn("pull_request", workflow)
        self.assertNotIn("self-hosted", workflow)
        signing, notary = workflow.split("\n  notarize:\n")
        self.assertIn("environment: llvqm-signing", signing)
        self.assertIn("environment: llvqm-notarization", notary)
        for key in ci.SIGNING:
            self.assertIn("secrets.LLVQM_"+key, signing)
            self.assertNotIn("secrets.LLVQM_"+key, notary)
        for key in ci.NOTARY:
            self.assertIn("secrets.LLVQM_"+key, notary)
            self.assertNotIn("secrets.LLVQM_"+key, signing)
        self.assertNotIn("secrets.", (ROOT/".github/workflows/native.yml").read_text())


if __name__ == "__main__":
    if sys.argv[1:] == ["transfer"]:
        transfer()
    else:
        unittest.main()
