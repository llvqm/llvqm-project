"""Check signed installers. Only submit or resume reviewed distribution packages."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import tempfile
from xml.etree import ElementTree

import macos_distribution as distribution
import macos_rehearsal as mac
from macos_rehearsal import require, sha, write


def reviewed_record(args):
    path = args.input/"signing.json"
    require(not args.input.is_symlink() and path.is_file() and not path.is_symlink()
            and path.stat().st_size <= 65536, "expected a regular signing record")
    raw = path.read_bytes()
    require(mac.sha256(raw).hexdigest() == args.signing_sha256, "signing record changed")
    data = json.loads(raw)
    require(data["revision"] == args.revision and data["target"] == args.target
            and re.fullmatch("[a-f0-9]{64}", args.signed_sha256) and data["signedSha256"] == args.signed_sha256
            and data["developerID"] == "verified" and data["notarization"] == data["installation"] == "pending"
            and data["releaseEligible"] is False and "submissionId" not in data, "wrong signing record")
    expected = distribution.SCHEMA if args.distribution else mac.SCHEMA
    require(data["schema"] == expected, "explicitly select the correct package type")
    return data


def rehearsal_package(data, pkg, work, cpu, team):
    require(data["schema"] == mac.SCHEMA and data["stage"] == "local-signing" and
            data["signerHost"]["cpu"] == cpu and data["deploymentTarget"] == mac.DEPLOYMENT,
            "expected a local rehearsal")
    header = mac.identity(data["target"], data["revision"])
    # Re-check an earlier rehearsal with newer tooling without authorizing a submission.
    version = data["package"]["version"]
    require(re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+", version)
            and data["package"] == dict(header, version=version), "wrong rehearsal package")
    mac.check_lean(data["leanPin"], data["lean"], cpu)
    root = mac.expand(pkg, work, data["package"], cpu, data["signedFiles"])
    require(set(data["files"]) == set(mac.FILES) and
            {k for k in mac.FILES if data["files"][k] != data["signedFiles"][k]} == set(mac.TOOLS),
            "unexpected signed files")
    for name in mac.TOOLS:
        mac.verify_code(root/name, None, team)
    require(mac.smoke(root, work) == data["signedLaunch"] == data["expandedLaunch"],
            "unexpected signed rehearsal result")


def verify_package(data, pkg, cpu, installer=None):
    identity, team = mac.verify_installer(pkg, installer)
    with tempfile.TemporaryDirectory() as tmp:
        if data["schema"] == distribution.SCHEMA:
            distribution.verify_signed(data, pkg, Path(tmp), cpu, team)
        else:
            rehearsal_package(data, pkg, Path(tmp), cpu, team)
    return identity


def binding(args, data):
    return dict(schema="llvqm.apple-request/1", revision=args.revision, target=args.target,
                stage=data["stage"], signedSha256=args.signed_sha256, signingSha256=args.signing_sha256,
                releaseEligible=False)


def process(args):
    if args.action != "check":
        require(args.distribution, "only a signed distribution may be submitted or finished")
        distribution.release_host(args.revision, "macos-"+mac.TARGETS[args.target])
    data = reviewed_record(args)
    if args.distribution:
        distribution.verify_inputs(data, args.input)
        require(distribution.nb.platform_id() == data["host"], "verify on the matching native Mac")
        cpu = mac.TARGETS[args.target]
    else:
        cpu = mac.host(args.target)["cpu"]
    digest = args.signed_sha256
    source = args.input/("distribution.signed.pkg" if args.distribution else "rehearsal.signed.pkg")
    require(not source.is_symlink() and source.is_file() and sha(source) == digest,
            "signed package differs from the reviewed digest")
    request = binding(args, data)
    if args.action == "check":
        verify_package(data, source, cpu)
        require(sha(source) == digest, "signed input changed")
        return dict(request, status="checked", notarization="pending", installation="pending")

    output = args.records.resolve()/digest
    submitted = output/"submitted.pkg"
    if args.action == "submit":
        require(not os.path.lexists(output), "request already reserved, reconcile or finish it without resubmitting")
        with tempfile.TemporaryDirectory() as tmp:
            copy = Path(tmp)/"reviewed.pkg"
            shutil.copyfile(source, copy)
            require(sha(copy) == digest, "signed input changed")
            verify_package(data, copy, cpu)
            profile = mac.notary_profile()
            # Validate access before reserving a request. Never print history.
            mac.run("/usr/bin/xcrun", "notarytool", "history", *mac.notary_options(profile),
                    "--output-format", "json", private=True)
            output.mkdir(mode=0o700, parents=True)
            write(output/"request.json", request)
            shutil.copyfile(copy, submitted)
        mac.submit(submitted, digest, profile)
        return dict(request, status="submitted", installation="pending")

    require(args.action == "finish", "unknown action")
    require(output.is_dir() and not output.is_symlink() and stat.S_IMODE(output.stat().st_mode) == 0o700
            and not (output/"request.json").is_symlink() and
            json.loads((output/"request.json").read_bytes()) == request, "different request")
    require(not submitted.is_symlink() and sha(submitted) == digest, "submitted bytes changed")
    require((output/"submission.json").is_file(), "interrupted upload, reconcile with Apple before retrying")
    dest = output/"finished"
    require(not os.path.lexists(dest), "already finished")
    installer = verify_package(data, submitted, cpu)
    job, log_hash = mac.wait_for_acceptance(submitted, digest, mac.notary_profile())
    with tempfile.TemporaryDirectory(dir=output) as tmp:
        result = Path(tmp)/"finished"
        result.mkdir(mode=0o700)
        (result/"payload").mkdir(mode=0o700)
        final = result/"payload"/distribution.name(data["host"])
        final_hash = mac.staple(submitted, digest, final, installer)
        verify_package(data, final, cpu, installer)
        require(sha(final) == final_hash and sha(source) == digest, "changed installer")
        receipt = dict(request, status="stapled", submittedSha256=digest, submissionId=job,
                       notarization="Accepted", notaryLogSha256=log_hash, stapledSha256=final_hash,
                       stapler="verified", gatekeeper="verified", installation="pending")
        distribution.final_payload(data, args.input, final, receipt)
        write(result/"receipt.json", receipt)
        result.rename(dest)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("check",))
    parser.add_argument("--distribution", action="store_true", help="Check a full signed product for #209")
    parser.add_argument("--target", choices=mac.TARGETS, required=True)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--input", type=Path, required=True, help="Reviewed signing directory")
    parser.add_argument("--signing-sha256", required=True, help="Approved signing.json SHA-256")
    parser.add_argument("--signed-sha256", required=True, help="Approved signed installer SHA-256")
    args = parser.parse_args()
    os.umask(0o077)
    try:
        receipt = process(args)
    except (KeyError, TypeError, OSError, ValueError, ElementTree.ParseError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))
    print(json.dumps({k: receipt[k] for k in ("status", "target", "revision", "signedSha256",
                      "stapledSha256", "releaseEligible") if k in receipt}, sort_keys=True))


if __name__ == "__main__":
    main()
