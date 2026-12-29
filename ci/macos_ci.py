"""Protected macOS jobs. Keep key material and Apple request details off public runners' logs."""
from __future__ import annotations

import argparse
import base64
from contextlib import contextmanager
import json
import os
from pathlib import Path
import re
import secrets
import shlex
import shutil
import subprocess
import tarfile
import tempfile
from types import SimpleNamespace

import macos_distribution as product
import macos_notary as notary
import macos_rehearsal as mac
import native_release as release
from native_bundle import package, require, sha

SIGNED = ("signing.json", "distribution.signed.pkg", "capabilities.json", package.NAME)
PENDING = ("request.json", "upload.json", "submission.json")
SIGNING = ("TEAM_ID", "APPLICATION_P12_BASE64", "APPLICATION_P12_PASSWORD",
           "INSTALLER_P12_BASE64", "INSTALLER_P12_PASSWORD")
NOTARY = ("ASC_KEY_BASE64", "ASC_KEY_ID", "ASC_ISSUER_ID")


def take(names):
    # Secrets are scoped to a single step. Never forward them to child environments.
    values = {key: os.environ.pop("LLVQM_"+key, "") for key in names}
    require(all(values.values()), "missing protected environment configuration")
    return values


def security(*args):
    return mac.run("/usr/bin/security", *args, private=True)


@contextmanager
def keychain(folder):
    """Only the ephemeral user keychain is searched while identities are active."""
    original = shlex.split(security("list-keychains", "-d", "user"))
    password = secrets.token_hex(32)
    path = folder/"temporary.keychain-db"
    security("create-keychain", "-p", password, path)
    try:
        security("set-keychain-settings", "-lut", "7200", path)
        security("unlock-keychain", "-p", password, path)
        security("list-keychains", "-d", "user", "-s", path)
        yield path, password
    finally:
        try:
            security("list-keychains", "-d", "user", "-s", *original)
        finally:
            security("delete-keychain", path)


@contextmanager
def signing_keys(values):
    team = values["TEAM_ID"]
    require(re.fullmatch("[A-Z0-9]{10}", team), "invalid Developer ID team")
    with tempfile.TemporaryDirectory() as tmp, keychain(Path(tmp)) as (chain, password):
        for kind in ("APPLICATION", "INSTALLER"):
            path = Path(tmp)/(kind+".p12")
            path.write_bytes(base64.b64decode(values[kind+"_P12_BASE64"], validate=True))
            security("import", path, "-k", chain, "-f", "pkcs12", "-P", values[kind+"_P12_PASSWORD"],
                     "-T", "/usr/bin/codesign" if kind == "APPLICATION" else "/usr/bin/productsign")
            path.unlink()
        security("set-key-partition-list", "-S", "apple-tool:,apple:,codesign:", "-s", "-k", password, chain)
        listing = security("find-identity", "-v", chain)
        names = []
        for kind in ("Application", "Installer"):
            found = [s for s in re.findall(r'"([^"\r\n]+)"', listing)
                     if s.startswith("Developer ID "+kind+": ") and s.endswith(" ("+team+")")]
            require(len(found) == 1, "expected exactly one matching Developer ID "+kind)
            names.extend(found)
        yield team, *names


@contextmanager
def notary_key(values):
    require(re.fullmatch("[a-zA-Z0-9]{10,}", values["ASC_KEY_ID"])
            and mac.submission_id(values["ASC_ISSUER_ID"]), "invalid App Store Connect team key metadata")
    with tempfile.TemporaryDirectory() as tmp, keychain(Path(tmp)) as (chain, _):
        key = Path(tmp)/"notary.p8"
        key.write_bytes(base64.b64decode(values["ASC_KEY_BASE64"], validate=True))
        profile = "LLVQM-"+secrets.token_hex(12)
        mac.run("/usr/bin/xcrun", "notarytool", "store-credentials", profile, "--key", key,
                "--key-id", values["ASC_KEY_ID"], "--issuer", values["ASC_ISSUER_ID"],
                "--keychain", chain, "--validate", private=True)
        key.unlink()
        os.environ.update(LLVQM_NOTARY_PROFILE=profile, LLVQM_NOTARY_KEYCHAIN=str(chain))
        try:
            yield
        finally:
            del os.environ["LLVQM_NOTARY_PROFILE"], os.environ["LLVQM_NOTARY_KEYCHAIN"]


def gpg(source, destination, password, *, decrypt=False):
    """Use an isolated home and stdin. Neither the password nor the private tar is an artifact."""
    require(len(password) >= 32 and password.isascii() and password.isprintable(), "invalid transfer passphrase")
    with tempfile.TemporaryDirectory() as home:
        options = ["--decrypt"] if decrypt else ["--symmetric", "--cipher-algo", "AES256", "-z", "0"]
        result = subprocess.run(["gpg", "--no-options", "--homedir", home, "--batch", "--no-symkey-cache",
                                 "--pinentry-mode", "loopback", "--passphrase-fd", "0", "--output", destination,
                                 *options, source], text=True, input=password+"\n", capture_output=True)
        require(result.returncode == 0, "private artifact transfer failed")


def seal(folder, names, encrypted, password, context):
    """Seal only the named files and bind them to this host, revision, workflow run and purpose."""
    with tempfile.TemporaryDirectory() as tmp:
        archive = Path(tmp)/"private.tar"
        binding = Path(tmp)/"context.json"
        mac.write(binding, context)
        with tarfile.open(archive, "w") as tar:
            tar.add(binding, "context.json")
            for name in names:
                path = folder/name
                require(not path.is_symlink() and path.is_file(), "unexpected private file")
                tar.add(path, name)
        gpg(archive, encrypted, password)


def unseal(encrypted, dest, names, password, context):
    dest.mkdir(mode=0o700, parents=True)
    with tempfile.TemporaryDirectory() as tmp:
        archive = Path(tmp)/"private.tar"
        gpg(encrypted, archive, password, decrypt=True)
        pending = set(names) | {"context.json"}
        with tarfile.open(archive, "r:") as tar:
            for item in tar:
                require(item.name in pending and item.type == tarfile.REGTYPE and 0 < item.size <= 2**31,
                        "unexpected encrypted input")
                pending.remove(item.name)
                with tar.extractfile(item) as source, (dest/item.name).open("xb") as output:
                    shutil.copyfileobj(source, output, length=1024*1024)
        require(not pending and json.loads((dest/"context.json").read_bytes()) == context,
                "wrong private input, revision or workflow run")
        (dest/"context.json").unlink()


def summary(title, rows):
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as out:
        print("###", title, "\n", file=out)
        for name, value in rows.items():
            require(re.fullmatch("[a-zA-Z0-9_-]+", value), "unexpected summary field")
            print("-", name, chr(96)+value+chr(96), file=out)


def run(action, env):
    revision, host = env["LLVQM_REVISION"], env["LLVQM_HOST"]
    run_id, build_run = env["GITHUB_RUN_ID"], env["LLVQM_BUILD_RUN"]
    matrix_sha = env["LLVQM_MATRIX_SHA256"]
    require(all(re.fullmatch("[1-9][0-9]*", value) for value in (run_id, build_run)), "invalid run ID")
    require(action != "submit" or env["GITHUB_RUN_ATTEMPT"] == "1", "resume the existing submission")
    require(action != "sign" or env["GITHUB_RUN_ATTEMPT"] == "1", "reuse the existing signed product")
    values = take((SIGNING if action == "sign" else NOTARY)+("TRANSFER_PASSWORD",)) if action != "select" else {}
    product.release_host(revision, host)
    base = Path(env["RUNNER_TEMP"]).resolve()/"llvqm"
    row = release.original(base/"origin/matrix.json", matrix_sha, revision, build_run)[release.JOBS[host]]
    link = row["binding"]
    if action == "select":
        with open(env["GITHUB_OUTPUT"], "a") as out:
            print("artifact="+link["artifact"], file=out)
        return
    password = values.pop("TRANSFER_PASSWORD")
    context = dict(host=host, revision=revision, buildRun=build_run, run=run_id, matrixSha256=matrix_sha)
    with tempfile.TemporaryDirectory(dir=base) as tmp:
        work = Path(tmp)
        source = work/"signed"
        if action == "sign":
            args = SimpleNamespace(host=host, revision=revision, input=base/"input", output=source,
                                   action="sign", record_sha256=link["recordSha256"],
                                   archive_sha256=link["archiveSha256"])
            signed = product.prepare(args, credentials=lambda: signing_keys(values))
            seal(source, SIGNED, base/"signed.gpg", password, dict(context, kind="signed"))
            summary("Review before submitting "+host, dict(revision=revision, original=link["archiveSha256"],
                    signed=signed["signedSha256"], signingRecord=sha(source/"signing.json"),
                    team=signed["teamSha256"], transfer=sha(base/"signed.gpg")))
            return

        unseal(base/"signed.gpg", source, SIGNED, password, dict(context, kind="signed"))
        data = json.loads((source/"signing.json").read_bytes())
        require(data["inputRecordSha256"] == link["recordSha256"] and data["host"] == host
                and data["inputArchiveSha256"] == link["archiveSha256"]
                and data["record"]["identity"]["sourceSha256"] == row["identity"]["sourceSha256"],
                "different signed build")
        args = SimpleNamespace(action=action, distribution=True, revision=revision, target=product.TARGET[host],
                               input=source, records=work/"records", signed_sha256=data["signedSha256"],
                               signing_sha256=sha(source/"signing.json"))
        require(release.digest(args.signed_sha256), "invalid signed digest")
        request = args.records/args.signed_sha256
        binding = dict(context, kind="pending", signedSha256=args.signed_sha256, signingSha256=args.signing_sha256)
        if action == "submit":
            with notary_key(values):
                notary.process(args)
            seal(request, PENDING, base/"pending.gpg", password, binding)
            summary("Submitted "+host, dict(signed=args.signed_sha256, checkpoint=sha(base/"pending.gpg")))
            return

        require(action == "finish", "unknown distribution operation")
        unseal(base/"pending.gpg", request, PENDING, password, binding)
        shutil.copyfile(source/"distribution.signed.pkg", request/"submitted.pkg")
        try:
            with notary_key(values):
                receipt = notary.process(args)
        finally:
            files = [*PENDING, *(n for n in ("notary-log.json", "finished/receipt.json") if (request/n).is_file())]
            seal(request, files, base/"review.gpg", password, dict(binding, kind="review"))
        final = request/"finished/payload"
        record = json.loads((final/"record.json").read_bytes())
        release.check_apple(record, link)
        require({p.name for p in final.iterdir()} == {product.name(host), package.NAME, "record.json", "capabilities.json"},
                "unexpected file for public qualification")
        summary("Accepted and stapled "+host, dict(submitted=args.signed_sha256,
                stapled=receipt["stapledSha256"], record=sha(final/"record.json")))
        final.rename(base/"payload")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("select", "sign", "submit", "finish"))
    args = parser.parse_args()
    os.umask(0o077)
    try:
        run(args.action, os.environ)
    except (KeyError, OSError, ValueError, TypeError, subprocess.CalledProcessError, tarfile.TarError) as exc:
        # Keychain, notarytool and subprocess diagnostics may include identifiers.
        parser.error(f"{args.action} failed ({type(exc).__name__}). Check the protected job and encrypted receipt.")


if __name__ == "__main__":
    main()
