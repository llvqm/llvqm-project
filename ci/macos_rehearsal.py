"""Prepare a private LLVQM installer rehearsal. No release assets are produced."""
from __future__ import annotations

import argparse
from hashlib import file_digest
import json
import os
from pathlib import Path
import platform
import re
import shutil
import stat
import subprocess
import sys
import tempfile
from xml.etree import ElementTree

import host_image
import package

TARGETS = {"aarch64-apple-darwin": "arm64", "x86_64-apple-darwin": "x86_64"}
TOOLS = ("bin/llvqm-checker", "bin/llvqm")
FIXTURE = "examples/bell.llqir"
SCHEMA = "llvqm.macos-rehearsal/1"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with path.open("rb") as file:
        return file_digest(file, "sha256").hexdigest()


def write(path, data):
    with path.open("x", encoding="utf-8") as out:
        json.dump(data, out, indent=2, sort_keys=True)
        out.write("\n")


def run(*args, cwd=package.BASE, env=None, text=None, private=False):
    result = subprocess.run(args, cwd=cwd, env=env, text=True, capture_output=True, input=text)
    if result.returncode:
        reason = "check the protected runner configuration" if private else (result.stderr or result.stdout)[-2400:].strip()
        raise ValueError(f"{Path(args[0]).name} failed ({result.returncode}), {reason}")
    return result.stdout.strip()


def identity(target, revision):
    require(target in TARGETS, "unknown target")
    require(re.fullmatch("[a-f0-9]{40}", revision), "expected a full Git revision")
    name = "org.llvqm.rehearsal." + TARGETS[target].replace("_", "-")
    location = f"/Library/LLVQM-Rehearsal/{revision}/{TARGETS[target]}"
    return dict(identifier=name, version=package.VERSION, location=location)


def host(target):
    cpu = TARGETS[target]
    require(platform.system() == "Darwin" and platform.machine() == cpu, "wrong native host")
    if cpu == "x86_64":
        require(run("/usr/sbin/sysctl", "-in", "sysctl.proc_translated") != "1", "Rosetta is not supported")
    return dict(cpu=cpu, macOS=run("/usr/bin/sw_vers", "-productVersion"),
                xcode=run("/usr/bin/xcodebuild", "-version"))


def inspect_tree(root, cpu):
    inventory = {}
    for path in sorted(root.rglob("*")):
        require(not path.is_symlink(), "unexpected symbolic link in the rehearsal")
        if path.is_dir():
            continue
        require(path.is_file() and path.stat().st_nlink == 1, "expected a regular payload file")
        name = path.relative_to(root).as_posix()
        mode = stat.S_IMODE(path.stat().st_mode)
        require(mode == (0o755 if name in TOOLS else 0o644), f"unexpected mode for {name}")
        entry = dict(sha256=sha(path), bytes=path.stat().st_size, mode=mode)
        if name in TOOLS:
            image = host_image.inspect(path)
            require((image["os"], image["cpu"]) == ("macos", cpu), f"wrong architecture for {name}")
            require(tuple(map(int, image["minimum"].split("."))) <= tuple(map(int, platform.mac_ver()[0].split("."))),
                    f"deployment target too recent for {name}")
            entry["image"] = image
        else:
            require(name == FIXTURE or name.startswith("notices/"), f"unexpected payload file {name}")
        inventory[name] = entry
    require(set(TOOLS) | {FIXTURE, "notices/NOTICE", "notices/LICENSE", "notices/lean/LICENSE",
                          "notices/lean/LICENSES"} <= inventory.keys(), "incomplete rehearsal payload")
    return inventory


def smoke(root, work):
    with tempfile.TemporaryDirectory(prefix="offline ", dir=work) as home:
        env = dict(HOME=home, PATH="")
        flow = json.loads((root/FIXTURE).read_bytes())
        request = dict(flow=flow, action="check", bindings=[], samples=[.25, .25], maxQubits=20)
        checked = run(root/TOOLS[0], text=json.dumps(request), cwd=home, env=env)
        require(json.loads(checked) == flow, "checker changed the Bell input")
        request["action"] = "run"
        result = json.loads(run(root/TOOLS[1], "--assist", text=json.dumps(request), cwd=home, env=env))
        require(result["bits"] == [True, True] and result["draws"] == 2, "offline Bell check failed")
        return dict(checker="pass", bell="11", draws=2, path="empty")


def pack(root, header, path):
    run("/usr/bin/pkgbuild", "--root", root, "--identifier", header["identifier"],
        "--version", header["version"], "--install-location", header["location"],
        "--ownership", "recommended", path)


def expand(pkg, work, header, cpu, inventory):
    directory = work/"expanded"
    run("/usr/sbin/pkgutil", "--expand-full", pkg, directory)
    meta = ElementTree.parse(directory/"PackageInfo").getroot()
    require((meta.get("identifier"), meta.get("version"), meta.get("install-location")) ==
            (header["identifier"], header["version"], header["location"]), "wrong installer identity")
    require(meta.find("scripts") is None and not (directory/"Scripts").exists(), "unexpected package script")
    for line in run("/usr/bin/lsbom", "-p", "fug", directory/"Bom").splitlines():
        require(line.split("\t")[-2:] == ["0", "0"], "unexpected package owner or group")
    root = directory/"Payload"
    require(inspect_tree(root, cpu) == inventory, "expanded inventory differs")
    return root


def prepare(target, revision, output):
    output = output.resolve()
    require(not output.exists(), "choose a new rehearsal directory")
    header = identity(target, revision)
    system = host(target)
    require(run("git", "rev-parse", "HEAD") == revision, "wrong source revision")
    run("git", "diff", "--quiet", "--no-ext-diff", revision, "--", *package.source_names())
    output.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        work = Path(tmp)
        root, result = work/"payload", work/"results"
        result.mkdir()
        (root/"bin").mkdir(parents=True)
        (root/"examples").mkdir()
        # Use the same named inputs even when the checkout has a populated build cache.
        archive = work/package.NAME
        digest = package.write(archive)
        with package.reading(archive, package.MAX_SOURCE) as tar:
            tar.extractall(work, filter="data")
        src = work/package.ROOT
        env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LLVQM_", "PYTHON"))}
        env.update(MACOSX_DEPLOYMENT_TARGET="15.0", LLVQM_PYTHON=sys.executable, PYTHONDONTWRITEBYTECODE="1")
        lean = run("lean", "--version", cwd=src, env=env)
        pin = (src/"lean-toolchain").read_text().strip()
        require("version "+pin.split(":v")[-1]+"," in lean, "wrong Lean build")
        prefix = Path(run("lean", "--print-prefix", cwd=src, env=env))
        run("lake", "build", "llvqm", cwd=src, env=env)
        for name in TOOLS:
            shutil.copyfile(src/".lake/build"/name, root/name)
            (root/name).chmod(0o755)
        run("bin/llvqm", "export", "examples/bell.llq", "-o", root/FIXTURE, cwd=src, env=env)
        (root/FIXTURE).chmod(0o644)
        for source, names, destination in [(src, ["LICENSE", "NOTICE"], root/"notices"),
              (prefix, ["LICENSE", "LICENSES"], root/"notices/lean"),
              (src/"ci/linux", ["libuv/LICENSE", "libuv/LICENSE-extra", "libuv/tree-license.txt",
                               "libuv/inet-license.txt", "mimalloc/LICENSE"], root/"notices")]:
            for name in names:
                (destination/name).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source/name, destination/name)
                (destination/name).chmod(0o644)
        inventory = inspect_tree(root, system["cpu"])
        pkg = result/"rehearsal.unsigned.pkg"
        pack(root, header, pkg)
        payload = expand(pkg, work, header, system["cpu"], inventory)
        receipt = dict(schema=SCHEMA, stage="dry-run", target=target, revision=revision, package=header,
                       system=system, sourceSha256=digest, lean=lean, leanPin=pin,
                       leanSha256=sha(prefix/"bin/lean"), deploymentTarget=env["MACOSX_DEPLOYMENT_TARGET"],
                       unsignedSha256=sha(pkg), files=inventory, expandedLaunch=smoke(payload, work),
                       developerID="pending", notarization="pending", installation="pending",
                       releaseEligible=False)
        require(digest == package.check(archive), "source changed during rehearsal")
        write(result/"receipt.json", receipt)
        result.rename(output)
    return receipt


def validate_inputs(receipt, pkg, revision, target, expected):
    require(re.fullmatch("[a-f0-9]{64}", expected), "expected an approved package digest")
    require(receipt["schema"] == SCHEMA and receipt["stage"] == "dry-run" and not receipt["releaseEligible"]
            and receipt["revision"] == revision and receipt["target"] == target
            and receipt["package"] == identity(target, revision), "wrong rehearsal identity")
    require(not pkg.is_symlink() and pkg.is_file() and sha(pkg) == expected == receipt["unsignedSha256"],
            "unsigned input differs from the approved package")


def identities(config):
    team = config.get("LLVQM_TEAM_ID", "")
    require(re.fullmatch("[A-Z0-9]{10}", team), "missing or invalid team identifier")
    names = []
    for kind in ("Application", "Installer"):
        name = config.get("LLVQM_DEVELOPER_ID_"+kind.upper(), "")
        require(name.startswith("Developer ID "+kind+": ") and name.endswith(" ("+team+")") and
                "\n" not in name and '"' not in name, f"missing or invalid Developer ID {kind} identity")
        names.append(name)
    profile = config.get("LLVQM_NOTARY_PROFILE", "")
    require(profile and not profile.startswith("-"), "missing notary profile")
    return team, *names, profile


def verify_identity_access(application, installer, profile):
    # Keep Keychain listings, profile names and account metadata out of logs.
    for kind, name, policy in [("Application", application, ("-p", "codesigning")), ("Installer", installer, ())]:
        rows = run("/usr/bin/security", "find-identity", "-v", *policy, private=True)
        require(rows.count('"'+name+'"') == 1, f"expected one valid Developer ID {kind} identity")
    run("/usr/bin/xcrun", "notarytool", "history", "--keychain-profile", profile,
        "--output-format", "json", private=True)


def verify_code(path, application, team):
    run("/usr/bin/codesign", "--verify", "--strict", path)
    display = subprocess.run(["/usr/bin/codesign", "--display", "--verbose=4", path],
                             check=True, text=True, capture_output=True).stderr.splitlines()
    require("TeamIdentifier="+team in display and "Authority="+application in display and
            any(s.startswith("Timestamp=") for s in display) and
            any("flags=" in s and "runtime" in s for s in display), "unexpected Developer ID code signature")


def private_rehearsal(args):
    # The dry run has no path into this operation. Use a separately approved,
    # disposable runner with a provisioned Keychain and a fresh install path.
    require(os.environ.get("LLVQM_PRIVATE_REHEARSAL") == "approved" and
            os.environ.get("GITHUB_EVENT_NAME") == "workflow_dispatch", "manual private workflow required")
    folder = args.input.resolve()
    output = args.output.resolve()
    require(not output.exists(), "choose a new private directory")
    path = folder/"receipt.json"
    require(re.fullmatch("[a-f0-9]{64}", args.receipt_sha256) and not path.is_symlink() and
            sha(path) == args.receipt_sha256, "receipt differs from approved digest")
    dry = json.loads(path.read_bytes())
    unsigned = folder/"rehearsal.unsigned.pkg"
    validate_inputs(dry, unsigned, args.revision, args.target, args.unsigned_sha256)
    require(run("git", "rev-parse", "HEAD") == args.revision, "wrong source revision")
    header = dry["package"]
    installed = Path(header["location"])
    require(not installed.exists() and installed.resolve() == installed, "expected an empty rehearsal location")
    system = host(args.target)
    team, application, installer, profile = identities(os.environ)
    verify_identity_access(application, installer, profile)
    output.mkdir(parents=True, mode=0o700)
    with tempfile.TemporaryDirectory(dir=output) as tmp:
        work = Path(tmp)
        copy = work/"reviewed.pkg"
        shutil.copyfile(unsigned, copy)
        validate_inputs(dry, copy, args.revision, args.target, args.unsigned_sha256)
        root = expand(copy, work, header, system["cpu"], dry["files"])
        # This payload has two self-contained executables and no third-party
        # binaries. Verify their dependencies and sign the checker first.
        for name in TOOLS:
            run("/usr/bin/codesign", "--force", "--options", "runtime", "--timestamp",
                "--sign", application, root/name, private=True)
            verify_code(root/name, application, team)
        signed_files = inspect_tree(root, system["cpu"])
        pack(root, header, work/"wrapped.pkg")
        submitted = output/"submitted.pkg"
        run("/usr/bin/productsign", "--timestamp", "--sign", installer, work/"wrapped.pkg", submitted, private=True)
        def verify_installer(pkg):
            details = run("/usr/sbin/pkgutil", "--check-signature", pkg)
            require(installer in details, "unexpected installer signing identity")
        verify_installer(submitted)
        digest = sha(submitted)
        submission = json.loads(run("/usr/bin/xcrun", "notarytool", "submit", submitted, "--wait",
                                    "--keychain-profile", profile, "--output-format", "json", private=True))
        job = submission["id"]
        require(re.fullmatch("[a-fA-F0-9-]{36}", job), "invalid submission identifier")
        write(output/"submission.json", dict(id=job, status=submission["status"], submittedSha256=digest))
        log = output/"notary-log.json"
        run("/usr/bin/xcrun", "notarytool", "log", job, "--keychain-profile", profile, log, private=True)
        record = json.loads(log.read_bytes())
        require(submission["status"] == record["status"] == "Accepted" and record["jobId"] == job and
                record["sha256"] == digest == sha(submitted), "notary did not accept these exact bytes")
        require(not record.get("issues"), "review notary findings before continuing")
        final = output/"rehearsal.stapled.pkg"
        shutil.copyfile(submitted, final)
        run("/usr/bin/xcrun", "stapler", "staple", final)
        run("/usr/bin/xcrun", "stapler", "validate", final)
        verify_installer(final)
        run("/usr/sbin/spctl", "--assess", "--type", "install", final)
        final_digest = sha(final)
        (work/"final").mkdir()
        expand(final, work/"final", header, system["cpu"], signed_files)
        require(not installed.exists() and sha(final) == final_digest, "installer or location changed")
        run("/usr/bin/sudo", "-n", "/usr/sbin/installer", "-pkg", final, "-target", "/", private=True)
        require(inspect_tree(installed, system["cpu"]) == signed_files, "installed files differ")
        for name in TOOLS:
            verify_code(installed/name, application, team)
            run("/usr/sbin/spctl", "--assess", "--type", "execute", installed/name)
        receipt = dict(dry, stage="private-rehearsal", developerID="verified", team=team, signerHost=system,
                       submittedSha256=digest, submissionId=job, notarization="Accepted",
                       notaryLogSha256=sha(log), stapledSha256=final_digest, installation="verified",
                       installedLaunch=smoke(installed, work), signedFiles=signed_files)
        write(output/"private-receipt.json", receipt)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="action", required=True)
    for name in ("dry-run", "private"):
        command = modes.add_parser(name)
        command.add_argument("--revision", required=True)
        command.add_argument("--target", choices=TARGETS, required=True)
        command.add_argument("--output", type=Path, required=True)
        if name == "private":
            command.add_argument("--input", type=Path, required=True)
            command.add_argument("--receipt-sha256", required=True)
            command.add_argument("--unsigned-sha256", required=True)
    args = parser.parse_args()
    try:
        if args.action == "dry-run":
            receipt = prepare(args.target, args.revision, args.output)
        else:
            receipt = private_rehearsal(args)
    except (KeyError, TypeError, OSError, ValueError, ElementTree.ParseError, subprocess.CalledProcessError) as error:
        parser.error(str(error))
    print(json.dumps({k: receipt[k] for k in ("stage", "target", "revision", "unsignedSha256", "releaseEligible")}))


if __name__ == "__main__":
    main()
