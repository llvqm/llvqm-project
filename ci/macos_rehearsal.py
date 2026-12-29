"""Prepare a private LLVQM installer rehearsal. No release assets are produced."""
from __future__ import annotations

import argparse
from hashlib import file_digest, sha256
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
import native_bundle
import package

TARGETS = {"aarch64-apple-darwin": "arm64", "x86_64-apple-darwin": "x86_64"}
TOOLS = ("bin/llvqm-checker", "bin/llvqm")
FIXTURE = "examples/bell.llqir"
SCHEMA = "llvqm.macos-rehearsal/1"
DEPLOYMENT = "15.0"
THIRD_PARTY = ("libuv/LICENSE", "libuv/LICENSE-extra", "libuv/tree-license.txt",
               "libuv/inet-license.txt", "mimalloc/LICENSE")
NOTICES = ("NOTICE", "LICENSE", "lean/LICENSE", "lean/LICENSES", *THIRD_PARTY)
FILES = (*TOOLS, FIXTURE, *("notices/" + name for name in NOTICES))
DIRECTORIES = frozenset(p.as_posix() for f in FILES for p in Path(f).parents)


def payload_mode(name):
    if name in DIRECTORIES:
        return stat.S_IFDIR | 0o755
    return stat.S_IFREG | (0o755 if name in TOOLS else 0o644)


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
        out.flush()
        os.fsync(out.fileno())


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
    version = run("/usr/bin/sw_vers", "-productVersion")
    require(int(version.split(".")[0]) >= int(DEPLOYMENT.split(".")[0]), "macOS too old for the payload")
    return dict(cpu=cpu, macOS=version, xcode=run("/usr/bin/xcodebuild", "-version"))


def check_lean(pin, build, cpu):
    expected = native_bundle.PIN.split(":v")[-1]
    require(pin == native_bundle.PIN and build.startswith(f"Lean (version {expected}, {cpu}-apple-darwin")
            and build.endswith(f", commit {native_bundle.LEAN_COMMIT}, Release)"), "wrong native Lean build")


def check_revision(revision):
    require(run("git", "rev-parse", "HEAD") == revision, "wrong source revision")
    run("git", "diff", "--quiet", "--no-ext-diff", revision, "--", *package.source_names())


def inspect_tree(root, cpu):
    # A user who expanded the package can traverse a 0700 directory. After a
    # system install the same directory belongs to root and hides the CLI.
    require(root.is_dir() and not root.is_symlink(), "invalid rehearsal root")
    paths = {p.relative_to(root).as_posix(): p for p in (root, *root.rglob("*"))}
    require(paths.keys() == DIRECTORIES.union(FILES), "unexpected rehearsal file set")
    inventory = {}
    for name, path in sorted(paths.items()):
        info = path.lstat()
        require(info.st_mode == payload_mode(name), f"unexpected type or mode for {name}")
        if name in DIRECTORIES:
            continue
        require(info.st_nlink == 1, "expected a regular payload file")
        entry = dict(sha256=sha(path), bytes=info.st_size, mode=stat.S_IMODE(info.st_mode))
        if name in TOOLS:
            image = host_image.inspect(path)
            require((image["os"], image["cpu"]) == ("macos", cpu), f"wrong architecture for {name}")
            require(image["minimum"] == DEPLOYMENT, f"unexpected deployment target for {name}")
            entry["image"] = image
        inventory[name] = entry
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


def check_bom(listing):
    # lsbom's lowercase m includes the object type and octal permission bits.
    expected = [f"{name if name == '.' else './'+name}\t{payload_mode(name):o}\t0\t0"
                for name in DIRECTORIES.union(FILES)]
    require(sorted(listing.splitlines()) == sorted(expected), "unexpected installer paths, modes or ownership")


def expand(pkg, work, header, cpu, inventory):
    directory = work/"expanded"
    run("/usr/sbin/pkgutil", "--expand-full", pkg, directory)
    meta = ElementTree.parse(directory/"PackageInfo").getroot()
    require((meta.get("identifier"), meta.get("version"), meta.get("install-location")) ==
            (header["identifier"], header["version"], header["location"]), "wrong installer identity")
    require(meta.find("scripts") is None and not (directory/"Scripts").exists(), "unexpected package script")
    check_bom(run("/usr/bin/lsbom", "-p", "fmug", directory/"Bom"))
    root = directory/"Payload"
    require(inspect_tree(root, cpu) == inventory, "expanded inventory differs")
    return root


def prepare(target, revision, output):
    output = output.resolve()
    require(not output.exists(), "choose a new rehearsal directory")
    header = identity(target, revision)
    system = host(target)
    check_revision(revision)
    output.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        work = Path(tmp)
        root, result = work/"payload", work/"results"
        result.mkdir(mode=0o700)
        # Keep work and results private. Only the installed tree is traversable.
        for name in sorted(DIRECTORIES):
            (root/name).mkdir()
            (root/name).chmod(0o755)
        # Use the same named inputs even when the checkout has a populated build cache.
        archive = work/package.NAME
        digest = package.write(archive)
        with package.reading(archive, package.MAX_SOURCE) as tar:
            tar.extractall(work, filter="data")
        src = work/package.ROOT
        env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LLVQM_", "PYTHON"))}
        env.update(MACOSX_DEPLOYMENT_TARGET=DEPLOYMENT, LLVQM_PYTHON=sys.executable, PYTHONDONTWRITEBYTECODE="1")
        lean = run("lean", "--version", cwd=src, env=env)
        pin = (src/"lean-toolchain").read_text().strip()
        check_lean(pin, lean, system["cpu"])
        prefix = Path(run("lean", "--print-prefix", cwd=src, env=env))
        run("lake", "build", "llvqm", cwd=src, env=env)
        for name in TOOLS:
            shutil.copyfile(src/".lake/build"/name, root/name)
            (root/name).chmod(0o755)
        run("bin/llvqm", "export", "examples/bell.llq", "-o", root/FIXTURE, cwd=src, env=env)
        (root/FIXTURE).chmod(0o644)
        for source, names, destination in [(src, ["LICENSE", "NOTICE"], root/"notices"),
              (prefix, ["LICENSE", "LICENSES"], root/"notices/lean"),
              (src/"ci/linux", THIRD_PARTY, root/"notices")]:
            for name in names:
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
        validate_inputs(receipt, pkg, revision, target, receipt["unsignedSha256"])
        require(digest == package.check(archive), "source changed during rehearsal")
        write(result/"receipt.json", receipt)
        result.rename(output)
    return receipt


def validate_inputs(receipt, pkg, revision, target, expected):
    require(re.fullmatch("[a-f0-9]{64}", expected), "expected an approved package digest")
    require(receipt["schema"] == SCHEMA and receipt["stage"] == "dry-run" and receipt["releaseEligible"] is False
            and receipt["revision"] == revision and receipt["target"] == target
            and receipt["package"] == identity(target, revision), "wrong rehearsal identity")
    require(not pkg.is_symlink() and pkg.is_file() and sha(pkg) == expected == receipt["unsignedSha256"],
            "unsigned input differs from the approved package")
    require(all(receipt[k] == "pending" for k in ("developerID", "notarization", "installation")) and
            receipt["expandedLaunch"] == dict(checker="pass", bell="11", draws=2, path="empty"),
            "expected a completed dry run with no private claims")
    require(receipt["system"]["cpu"] == TARGETS[target] and receipt["deploymentTarget"] == DEPLOYMENT
            and receipt["system"]["xcode"] and receipt["system"]["macOS"], "wrong recorded host")
    require(all(re.fullmatch("[0-9a-f]{64}", receipt[k]) for k in ("sourceSha256", "leanSha256")),
            "invalid source or tool digest")
    check_lean(receipt["leanPin"], receipt["lean"], TARGETS[target])


def reviewed_input(args, work):
    """Reopen the reviewed input on the native host before touching the Keychain."""
    system = host(args.target)
    path = args.input/"receipt.json"
    unsigned = args.input/"rehearsal.unsigned.pkg"
    require(not path.is_symlink() and path.is_file() and path.stat().st_size <= 65536, "invalid receipt")
    contents = path.read_bytes()
    require(sha256(contents).hexdigest() == args.receipt_sha256, "receipt differs from approved digest")
    dry = json.loads(contents)
    validate_inputs(dry, unsigned, args.revision, args.target, args.unsigned_sha256)
    check_revision(args.revision)
    require(package.write(work/package.NAME) == dry["sourceSha256"], "source differs from dry run")
    copy = work/"reviewed.pkg"
    shutil.copyfile(unsigned, copy)
    validate_inputs(dry, copy, args.revision, args.target, args.unsigned_sha256)
    root = expand(copy, work, dry["package"], system["cpu"], dry["files"])
    require(smoke(root, work) == dry["expandedLaunch"], "expanded launch differs from dry run")
    return dry, system, root


def identities(config, *, require_profile=True):
    team = config.get("LLVQM_TEAM_ID", "")
    require(re.fullmatch("[A-Z0-9]{10}", team), "missing or invalid team identifier")
    names = []
    for kind in ("Application", "Installer"):
        name = config.get("LLVQM_DEVELOPER_ID_"+kind.upper(), "")
        require(name.startswith("Developer ID "+kind+": ") and name.endswith(" ("+team+")") and
                "\n" not in name and '"' not in name, f"missing or invalid Developer ID {kind} identity")
        names.append(name)
    profile = None
    if require_profile:
        profile = config.get("LLVQM_NOTARY_PROFILE", "")
        require(profile.strip() and not profile.startswith("-") and "\n" not in profile, "missing notary profile")
    return team, *names, profile


def verify_identity_access(application, installer, profile):
    # Keep Keychain listings, profile names and account metadata out of logs.
    for kind, name, policy in [("Application", application, ("-p", "codesigning")), ("Installer", installer, ())]:
        rows = run("/usr/bin/security", "find-identity", "-v", *policy, private=True)
        require(rows.count('"'+name+'"') == 1, f"expected one valid Developer ID {kind} identity")
    if profile is not None:
        run("/usr/bin/xcrun", "notarytool", "history", "--keychain-profile", profile,
            "--output-format", "json", private=True)


def preflight(args):
    """Inspect a staged pair. Even the credential checks never sign or upload it."""
    output = args.output.resolve()
    require(not output.exists(), "choose a new preflight directory")
    with tempfile.TemporaryDirectory() as tmp:
        dry, system, _ = reviewed_input(args, Path(tmp))
    if args.credentials != "none":
        _, application, installer, profile = identities(os.environ, require_profile=args.credentials == "all")
        verify_identity_access(application, installer, profile)
    receipt = dict(schema="llvqm.macos-preflight/1", stage="preflight", target=args.target,
                   revision=args.revision, system=system, sourceSha256=dry["sourceSha256"],
                   receiptSha256=args.receipt_sha256, unsignedSha256=args.unsigned_sha256,
                   expandedLaunch=dry["expandedLaunch"], inventory="verified",
                   identityAccess="unchecked" if args.credentials == "none" else "verified",
                   profileAccess="verified" if args.credentials == "all" else "unchecked",
                   developerID="pending", notarization="pending", installation="pending", releaseEligible=False)
    output.mkdir(mode=0o700, parents=True)
    write(output/"preflight.json", receipt)
    return receipt


def verify_code(path, application, team):
    run("/usr/bin/codesign", "--verify", "--strict", path, private=True)
    display = subprocess.run(["/usr/bin/codesign", "--display", "--verbose=4", path],
                             check=True, text=True, capture_output=True).stderr.splitlines()
    require("TeamIdentifier="+team in display and
            any(s.startswith("Authority=Developer ID Application: ") and s.endswith(" ("+team+")")
                and (application is None or s == "Authority="+application) for s in display) and
            any(s.startswith("Timestamp=") and s != "Timestamp=" for s in display) and
            any("flags=" in s and "runtime" in s for s in display), "unexpected Developer ID code signature")


def verify_installer(pkg, installer):
    details = run("/usr/sbin/pkgutil", "--check-signature", pkg, env=dict(os.environ, LC_ALL="C"), private=True)
    matches = re.findall(r"(?m)^\s*1\. (Developer ID Installer: [^\r\n]+ \(([A-Z0-9]{10})\))\s*$", details)
    require(len(matches) == 1 and (installer is None or matches[0][0] == installer) and
            "Signed with a trusted timestamp" in details, "unexpected installer identity or timestamp")
    return matches[0]


def sign_package(root, dry, work, signed, team, application, installer):
    # The checker precedes the driver. No nested third-party code is allowed.
    for name in TOOLS:
        run("/usr/bin/codesign", "--force", "--options", "runtime", "--timestamp",
            "--sign", application, root/name, private=True)
        verify_code(root/name, application, team)
    cpu = TARGETS[dry["target"]]
    signed_files = inspect_tree(root, cpu)
    for name in FILES:
        before, after = dry["files"][name], signed_files[name]
        if name in TOOLS:
            require(after["image"] == before["image"], "signing changed the binary target or dependencies")
        else:
            require(before == after, "non-code payload changed during signing")
    pack(root, dry["package"], work/"wrapped.pkg")
    run("/usr/bin/productsign", "--timestamp", "--sign", installer, work/"wrapped.pkg", signed, private=True)
    verify_installer(signed, installer)
    digest = sha(signed)
    (work/"signed").mkdir()
    expanded = expand(signed, work/"signed", dry["package"], cpu, signed_files)
    require(smoke(expanded, work) == dry["expandedLaunch"], "signed launch differs from dry run")
    require(sha(signed) == digest, "signed package changed")
    return digest, signed_files


def sign_local(args):
    """Manual signing only. No profile access, upload, installation or release decision."""
    require(not os.environ.get("CI") and not os.environ.get("GITHUB_ACTIONS"),
            "local signing is unavailable in CI")
    output = args.output.resolve()
    require(not output.exists(), "choose a new signing directory")
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        work = Path(tmp)
        dry, system, root = reviewed_input(args, work)
        team, application, installer, _ = identities(os.environ, require_profile=False)
        verify_identity_access(application, installer, None)
        result = work/"result"
        result.mkdir(mode=0o700)
        signed = result/"rehearsal.signed.pkg"
        digest, files = sign_package(root, dry, work, signed, team, application, installer)
        receipt = dict(dry, stage="local-signing", receiptSha256=args.receipt_sha256,
                       developerID="verified", signerHost=system, signedSha256=digest,
                       signedFiles=files, signedLaunch=dry["expandedLaunch"],
                       checks=dict(sameTeam=True, hardenedRuntime=True, trustedTimestamps=True,
                                   signedInventory=True))
        write(result/"signing.json", receipt)
        result.rename(output)
    return receipt


def notary_profile():
    profile = os.environ.get("LLVQM_NOTARY_PROFILE", "")
    require(profile and profile == profile.strip() and not profile.startswith("-")
            and profile.isprintable(), "missing or invalid notary profile")
    return profile


def notary_options(profile):
    options = ("--keychain-profile", profile)
    path = os.environ.get("LLVQM_NOTARY_KEYCHAIN")
    return (*options, "--keychain", path) if path else options


def submission_id(value):
    # The log may use uppercase hex even when the CLI prints lowercase.
    require(isinstance(value, str) and
            re.fullmatch("[0-9a-fA-F]{8}-(?:[0-9a-fA-F]{4}-){3}[0-9a-fA-F]{12}", value),
            "invalid submission identifier")
    return value.lower()


def submit(submitted, digest, profile):
    """Reserve before upload. Fail closed on an interrupted or repeated submission."""
    output = submitted.parent
    require(not submitted.is_symlink() and sha(submitted) == digest, "signed package changed before submission")
    write(output/"upload.json", dict(submittedSha256=digest))
    reply = json.loads(run("/usr/bin/xcrun", "notarytool", "submit", submitted, "--no-wait",
                           *notary_options(profile), "--output-format", "json", private=True))
    job = submission_id(reply["id"])
    write(output/"submission.json", dict(id=job, status="submitted", submittedSha256=digest))
    require(sha(submitted) == digest, "signed package changed during submission")
    return job


def wait_for_acceptance(submitted, digest, profile):
    """Resume an existing request. Never upload from this path."""
    output = submitted.parent
    require(not submitted.is_symlink() and sha(submitted) == digest, "submitted package changed")
    require(json.loads((output/"upload.json").read_bytes()) == dict(submittedSha256=digest),
            "wrong pending upload")
    receipt = json.loads((output/"submission.json").read_bytes())
    job = submission_id(receipt["id"])
    require(receipt["status"] == "submitted" and receipt["submittedSha256"] == digest,
            "submission belongs to different bytes")
    options = (*notary_options(profile), "--output-format", "json")
    try:
        status = json.loads(run("/usr/bin/xcrun", "notarytool", "wait", job, "--timeout", "60m",
                                *options, private=True))
    except ValueError:
        # A timeout does not cancel the request. Some versions also exit
        # nonzero on rejection. Fetch its log if a final status is available.
        status = json.loads(run("/usr/bin/xcrun", "notarytool", "info", job, *options, private=True))
    require(submission_id(status["id"]) == job, "wrong notary response ID")
    require(status["status"] in ("Accepted", "Invalid", "Rejected"),
            "notarization pending, resume the saved submission")
    log = output/"notary-log.json"
    if not log.exists():
        with tempfile.TemporaryDirectory(dir=output) as folder:
            fresh = Path(folder)/"log.json"
            run("/usr/bin/xcrun", "notarytool", "log", job, *notary_options(profile), fresh, private=True)
            # Retain even an invalid submission's original Apple log for diagnosis.
            json.loads(fresh.read_bytes())
            fresh.rename(log)
    require(not log.is_symlink() and log.is_file(), "invalid notary log")
    record = json.loads(log.read_bytes())
    require(submission_id(record["jobId"]) == job and status["status"] == record["status"] == "Accepted"
            and record["sha256"].lower() == digest == sha(submitted), "notary did not accept these exact bytes")
    require(record["issues"] in (None, []), "review notary findings before continuing")
    return job, sha(log)


def notarize(submitted, digest, profile):
    submit(submitted, digest, profile)
    return wait_for_acceptance(submitted, digest, profile)


def staple(submitted, digest, final, installer):
    require(not os.path.lexists(final), "choose a new stapled output")
    shutil.copyfile(submitted, final)
    require(sha(final) == digest, "package changed before stapling")
    run("/usr/bin/xcrun", "stapler", "staple", final, private=True)
    run("/usr/bin/xcrun", "stapler", "validate", final, private=True)
    verify_installer(final, installer)
    run("/usr/sbin/spctl", "--assess", "--type", "install", final, private=True)
    final_digest = sha(final)
    require(sha(submitted) == digest and final_digest != digest, "invalid stapling result")
    return final_digest


def private_rehearsal(args):
    # Only an approved dispatch on the pinned main commit can enter this path.
    require(os.environ.get("LLVQM_PRIVATE_REHEARSAL") == "approved" and
            os.environ.get("GITHUB_EVENT_NAME") == "workflow_dispatch" and
            os.environ.get("GITHUB_REF") == "refs/heads/main" and
            os.environ.get("GITHUB_SHA") == args.revision, "manual private workflow required")
    output = args.output.resolve()
    require(not output.exists(), "choose a new private directory")
    output.mkdir(parents=True, mode=0o700)
    with tempfile.TemporaryDirectory(dir=output) as tmp:
        work = Path(tmp)
        dry, system, root = reviewed_input(args, work)
        header = dry["package"]
        installed = Path(header["location"])
        require(not installed.exists() and installed.resolve() == installed, "expected an empty rehearsal location")
        team, application, installer, profile = identities(os.environ)
        verify_identity_access(application, installer, profile)
        submitted = output/"submitted.pkg"
        digest, signed_files = sign_package(root, dry, work, submitted, team, application, installer)
        job, log_digest = notarize(submitted, digest, profile)
        final = output/"rehearsal.stapled.pkg"
        final_digest = staple(submitted, digest, final, installer)
        (work/"final").mkdir()
        expand(final, work/"final", header, system["cpu"], signed_files)
        require(not installed.exists() and installed.resolve() == installed and sha(final) == final_digest,
                "installer or location changed")
        run("/usr/bin/sudo", "-n", "/usr/sbin/installer", "-pkg", final, "-target", "/", private=True)
        require(inspect_tree(installed, system["cpu"]) == signed_files, "installed files differ")
        for name in TOOLS:
            verify_code(installed/name, application, team)
            run("/usr/sbin/spctl", "--assess", "--type", "execute", installed/name, private=True)
        receipt = dict(dry, stage="private-rehearsal", developerID="verified", team=team, signerHost=system,
                       receiptSha256=args.receipt_sha256, submittedSha256=digest, submissionId=job,
                       notarization="Accepted", notaryLogSha256=log_digest, stapledSha256=final_digest,
                       stapler="verified", gatekeeper="verified", installation="verified",
                       installedLaunch=smoke(installed, work), signedFiles=signed_files)
        write(output/"private-receipt.json", receipt)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="action", required=True)
    for name in ("dry-run", "preflight", "sign-local", "private"):
        command = modes.add_parser(name)
        command.add_argument("--revision", required=True)
        command.add_argument("--target", choices=TARGETS, required=True)
        command.add_argument("--output", type=Path, required=True)
        if name == "preflight":
            command.add_argument("--credentials", choices=("none", "signing", "all"), default="none",
                                 help="Optionally check Keychain identities or also check notary service access")
        if name != "dry-run":
            command.add_argument("--input", type=Path, required=True)
            command.add_argument("--receipt-sha256", required=True)
            command.add_argument("--unsigned-sha256", required=True)
    args = parser.parse_args()
    try:
        if args.action == "dry-run":
            receipt = prepare(args.target, args.revision, args.output)
        elif args.action == "preflight":
            receipt = preflight(args)
        elif args.action == "sign-local":
            receipt = sign_local(args)
        else:
            receipt = private_rehearsal(args)
    except (KeyError, TypeError, OSError, ValueError, ElementTree.ParseError, subprocess.CalledProcessError) as error:
        parser.error(str(error))
    fields = ("stage", "target", "revision", "unsignedSha256", "signedSha256", "releaseEligible")
    print(json.dumps({k: receipt[k] for k in fields if k in receipt}))


if __name__ == "__main__":
    main()
