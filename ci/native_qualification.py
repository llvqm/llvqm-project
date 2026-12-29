"""Check the exact same native archive in both layouts on each selected host."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import platform
import re
import shutil
import subprocess
import tempfile

import native_bundle as nb
import native_compat as compat
import native_release as release
from native_bundle import require, save, sha

HOST = {"linux-x64": "linux-x86_64", "windows-wsl2": "linux-x86_64",
        "macos-intel": "macos-x86_64", "macos-arm64": "macos-arm64"}
SCHEMA = "llvqm.native-test/1"
LOCAL = "llvqm.native-local-test/1"
SMOKE = Path(__file__).resolve().with_name("native_smoke.sh")
LAYOUTS = ("standalone", "embedded")


def read(path):
    return json.loads(path.read_bytes())


def binding(record, destination, revision, run, artifact):
    data = read(record)
    require(data["identity"]["revision"] == revision and data["host"] in nb.HOSTS, "wrong build")
    require(run.isdigit() and artifact.isdigit(), "expected numeric workflow and artifact IDs")
    save(destination, dict(schema="llvqm.artifact/1", revision=revision, run=run, artifact=artifact,
                           host=data["host"], recordSha256=sha(record), archiveSha256=data["archiveSha256"]))


def local_binding(record, revision, expected, host):
    """Verify a separately supplied digest without inventing workflow identifiers."""
    require(sha(record) == expected, "unexpected local build record digest")
    data = read(record)
    require(data["schema"] == nb.RECORD and data["host"] == host and
            data["identity"]["revision"] == revision, "wrong local host or revision")
    return dict(schema="llvqm.local-record/1", revision=revision, host=host,
                recordSha256=expected, archiveSha256=data["archiveSha256"])


def wsl_identity(listing):
    text = listing.read_text(encoding="utf-8-sig").replace("\0", "")
    rows = [line for line in text.splitlines() if re.match(r"^\s*\*?\s*Ubuntu-24\.04\s+", line)]
    require(len(rows) == 1 and re.search(r"\s2\s*$", rows[0]), "Ubuntu-24.04 must be WSL version 2")
    info = platform.freedesktop_os_release()
    require(info["ID"] == "ubuntu" and info["VERSION_ID"] == "24.04" and
            "wsl2" in platform.release().lower() and platform.machine() == "x86_64",
            "expected Ubuntu 24.04 x86_64 under WSL2")
    return dict(distribution="Ubuntu-24.04", version=2, kernel=platform.release(),
                machine=platform.machine(), observed=rows[0].strip())


def smoke_log(layout):
    """Require an ordered transcript, including the failures and both import boundaries."""
    require(layout in LAYOUTS, "unknown layout")
    steps = ["0 --version --json"]
    for name in ("parity", "select"):
        steps.extend([f"0 run {name}.llc", f"0 run changed {name}.llc",
                      f"0 compile changed {name}.llc -o {name}.llcir", f"0 verify {name}.llcir",
                      f"2 run {name}.llcir"])
    steps.extend(["0 run ordered.llc", "0 run ordered.llc --json",
                  "1 compile hidden.llc -o previous.llcir", "1 compile missing.llc -o previous.llcir",
                  "1 compile duplicate.llc -o previous.llcir", "0 compile bell.llq -o saved bell.llqir",
                  "0 verify saved bell.llqir", "0 run saved bell.llqir --samples .25,.25",
                  "0 run adaptive.llq --samples .25,.75,.25,.75",
                  '0 run first-hit-v2.llq --inputs {"want":true} --samples .25,.75',
                  '0 run host-v2.llc --inputs {"n":"21"}',
                  '3 run host-v2.llc --inputs {"n":"21"} --max-steps 0 --json',
                  "1 verify leak-Qleisli.llc", "1 verify leak-QPTL.llc"])
    if layout == "embedded":
        steps.append("1 run parity.llc -I HOME/foreign")
    steps.append("offline checks passed")
    return "".join(f"{layout} {command}\n" for command in steps)


def smoke(root, work, layout, log):
    with log.open("xb") as out:
        # A Windows checkout may have CRLF endings. Read in universal newline mode.
        p = subprocess.run(["bash", "-s", "--", root, work, layout], cwd=work.parent,
                           input=SMOKE.read_text().encode(), stdout=out, stderr=subprocess.STDOUT)
    require(p.returncode == 0 and log.read_text() == smoke_log(layout),
            f"offline smoke failed, see {log}")
    return sha(log)


def validate_comparison(evidence, layout, manifest):
    """Recompare every base case independently of the job's pass flag."""
    backend = evidence["backend"]
    identity = manifest["identity"]
    expected = dict(manifest["capabilities"], layout=layout, installation=identity,
                    componentSha256=manifest["component"]["sha256"])
    require(backend == expected and backend["schema"] == "llvqm.capabilities/1" and
            backend["defaultLinker"] == "rust" and backend["buildId"] == manifest["buildId"] and
            backend["lean"]["pin"] == identity["leanPin"] and backend["lean"]["commit"] == identity["leanCommit"] and
            backend["lean"]["target"] == identity["leanTarget"] and backend["version"] == identity["version"] and
            backend["executableSha256"] == identity["executableSha256"] and
            backend["hostABI"] == identity["abi"] and backend["driver"] == "lean" and
            backend["python"] is False and sorted(backend["commands"]) == sorted(compat.TOOLS),
            f"wrong {layout} comparison backend")
    require(evidence["profile"] == "offline" and evidence["passed"] is True and
            evidence["differences"] == [] and not compat.compare(read(compat.GOLDEN), evidence, True),
            f"failed {layout} comparison")


def isolation_checks(root, cwd):
    """Test rejection on disposable copies. Restore each fixture before the next case."""
    tool = root/"bin/llvqm"
    common = root.parents[1]/"lean"
    module = common/"lib/lean/Init.olean"
    env = {"PATH": "", "LEAN_PATH": str(common/"lib/lean"), "LEAN_SYSROOT": str(common)}

    def reject(label):
        p = subprocess.run([tool, "--version", "--json"], cwd=cwd, env=env, capture_output=True, timeout=120)
        require(p.returncode == 1 and not p.stdout and p.stderr, f"unexpected acceptance of {label}")

    with tempfile.TemporaryDirectory(dir=cwd) as tmp:
        saved = Path(tmp)/"saved"
        for file, label in [(module, "missing standard module"), (root/"lib/lean/LLVQM.olean", "missing LLVQM")]:
            file.rename(saved)
            try:
                reject(label)
            finally:
                saved.rename(file)
        # Keep the build's version, file name and size. Change one installed byte.
        with module.open("r+b") as stream:
            old = stream.read(1)
            stream.seek(0)
            stream.write(bytes([old[0] ^ 1]))
        try:
            reject("modified same-version toolchain")
        finally:
            with module.open("r+b") as stream:
                stream.write(old)
        (root/"lean").mkdir()
        try:
            reject("duplicate toolchain")
        finally:
            (root/"lean").rmdir()
        file = root/"BUNDLE.json"
        old = file.read_bytes()
        try:
            changed = read(file)
            changed["identity"]["platform"] = "wrong-host"
            save(file, changed)
            reject("wrong architecture")
        finally:
            file.write_bytes(old)
    return ["missing-standard", "missing-backend", "same-version", "duplicate", "wrong-host"]


def check(args):
    job, payload = args.job, args.artifacts.resolve()
    local = job == "local"
    host = nb.platform_id()
    approval = None if local else args.release_sha256
    index = release.load(args.index, approval, args.revision, args.build_run) if approval else None
    installation = None
    require(local or HOST[job] == host, "wrong consumer OS or architecture")
    out = args.output.resolve()
    record = payload/"record.json"
    if local:
        link = local_binding(record, args.revision, args.record_sha256, host)
    else:
        link = read(args.binding)
        source_run = index["packages"][host]["binding"]["run"] if index else args.build_run
        require(link["schema"] == "llvqm.artifact/1" and link["run"] == source_run and
                all(value.isdigit() for value in (args.run, args.build_run, args.attempt, link["artifact"])) and
                link["host"] == host and link["revision"] == args.revision and link["recordSha256"] == sha(record),
                "unexpected workflow artifact binding")
    data = read(record)
    require(link["archiveSha256"] == data["archiveSha256"] and data["identity"]["revision"] == args.revision,
            "source or archive digest differs")
    require(sha(payload/nb.package.NAME) == data["identity"]["sourceSha256"] and
            sha(payload/"capabilities.json") == data["capabilitiesSha256"], "source or capabilities differ")
    if index:
        release.verify(index, link, data)
    wsl = None
    if job == "windows-wsl2":
        require(args.wsl_list and args.mounted and args.mounted.as_posix().startswith("/mnt/c/") and
                " " in args.mounted.as_posix(), "missing WSL2 evidence or mounted path with spaces")
        wsl = wsl_identity(args.wsl_list)
    elif job == "linux-x64":
        info = platform.freedesktop_os_release()
        require(info["ID"] == "ubuntu" and info["VERSION_ID"] == "24.04" and
                "microsoft" not in platform.release().lower(), "expected native Ubuntu 24.04")
    out.mkdir(parents=True, exist_ok=not local)
    logs, comparisons = {}, {}
    with tempfile.TemporaryDirectory(prefix="LLVQM offline ") as folder:
        work = Path(folder).resolve()
        if index and host in release.product.TARGET:
            fresh, installation = release.product.install_product(payload/data["name"], data, work)
        else:
            fresh = nb.extract(payload/(nb.archive_name(host)+".tar.gz"), data, work/"unpack", host)
        root = work/"relocated standalone"
        fresh.rename(root)
        for layout in LAYOUTS:
            current = nb.embed(root, work/"combined distribution") if layout == "embedded" else root
            logs[layout] = smoke(current, work/("files "+layout), layout, out/(layout+".log"))
            workspace = work/("compatibility "+layout)
            workspace.mkdir()
            evidence = compat.evaluate(current/"bin/llvqm", workspace, offline=True)
            receipt = out/(layout+"-cli.json")
            save(receipt, evidence)
            validate_comparison(evidence, layout, read(current/"BUNDLE.json"))
            if layout == "standalone":
                require(evidence["backend"] == read(payload/"capabilities.json"),
                        "installed command capabilities differ from the build")
            comparisons[layout] = sha(receipt)
            if wsl:
                args.mounted.mkdir(parents=True, exist_ok=True)
                with tempfile.TemporaryDirectory(prefix="mounted LLVQM ", dir=args.mounted) as mounted:
                    key = layout+"-mounted"
                    logs[key] = smoke(current, Path(mounted), layout, out/(key+".log"))
        rejected = isolation_checks(current, work)
        nb.validate(current, embedded=True)
        nb.validate(root)
        shutil.copyfile(root/"BUNDLE.json", out/"BUNDLE.json")
        shutil.copyfile(record, out/"record.json")
    report = dict(schema=LOCAL if local else SCHEMA, job=job, runnerOS=args.runner_os, runnerArch=args.runner_arch,
                  system=platform.platform(), machine=platform.machine(), wsl=wsl, host=host,
                  run=args.run, attempt=args.attempt, binding=link, identity=data["identity"],
                  buildId=data["buildId"], componentSha256=data["componentSha256"],
                  sharedSha256=data["sharedSha256"], archiveSha256=data["archiveSha256"],
                  manifestSha256=data["manifestSha256"], archiveBytes=data["archiveBytes"],
                  installedBytes=data["installedBytes"], apple=data["apple"], logs=logs, comparisons=comparisons,
                  rejected=rejected,
                  status="passed", releaseEligible=False)
    if index:
        report.update(inputsSha256=approval, installation=installation)
    save(out/"report.json", report)
    print(json.dumps(report, indent=2))


def join(folder, tasks, revision, run, build_run, *, index_path=None, approved=None):
    require(run.isdigit() and build_run.isdigit(), "expected an Actions run")
    index = release.load(index_path, approved, revision, build_run) if approved else None
    rows = {}
    for job, host in HOST.items():
        directory = folder/("report-"+job)
        result = read(directory/"report.json")
        link, identity = result["binding"], result["identity"]
        source_run = index["packages"][host]["binding"]["run"] if index else build_run
        require(result["schema"] == SCHEMA and result["run"] == run and result["status"] == "passed"
                and result["job"] == job and result["host"] == host == link["host"] == identity["platform"]
                and link["schema"] == "llvqm.artifact/1" and link["run"] == source_run and link["artifact"].isdigit()
                and identity["revision"] == link["revision"] == revision
                and identity["leanPin"] == nb.PIN and identity["leanCommit"] == nb.LEAN_COMMIT
                and identity["sdkArchiveVerified"] is True and identity["leanArchiveSha256"] == nb.HOSTS[host][3],
                f"wrong run, source or SDK for {job}")
        candidates = [item for item in tasks if item["name"] == job and str(item["run_id"]) == run
                      and str(item["run_attempt"]) == str(result["attempt"]) and item["conclusion"] == "success"]
        require(len(candidates) == 1, f"missing passing Actions job {job}")
        result["jobId"] = candidates[0]["id"]
        require(sha(directory/"record.json") == link["recordSha256"], f"changed build record on {job}")
        record = read(directory/"record.json")
        if index:
            release.verify(index, link, record)
            installation = release.product.installation_record(record) if host in release.product.TARGET else None
            require(result["inputsSha256"] == approved and result["installation"] == installation,
                    f"unverified installation on {job}")
        else:
            require("inputsSha256" not in result and "installation" not in result and
                    record["apple"] == ("pending" if host in release.product.TARGET else "inapplicable"),
                    "unexpected final product in development matrix")
        require(record["schema"] == nb.RECORD and all(record[field] == result[field] for field in (
                "identity", "host", "buildId", "archiveSha256", "manifestSha256", "componentSha256",
                "sharedSha256", "archiveBytes", "installedBytes", "apple")), f"wrong build record on {job}")
        require(sha(directory/"BUNDLE.json") == result["manifestSha256"], f"changed manifest on {job}")
        manifest = read(directory/"BUNDLE.json")
        require(manifest["schema"] == nb.SCHEMA and manifest["identity"] == identity
                and manifest["buildId"] == result["buildId"] == nb.package.sha(nb.canonical(identity))
                and manifest["common"] == nb.table(manifest["common"]["files"], "lean")
                and manifest["component"] == nb.table(manifest["component"]["files"], ".")
                and result["sharedSha256"] == manifest["common"]["sha256"] == identity["sharedSha256"]
                and result["componentSha256"] == manifest["component"]["sha256"]
                and result["archiveSha256"] == link["archiveSha256"], f"changed hashes on {job}")
        expected = set(LAYOUTS)
        require(result["comparisons"].keys() == expected, f"incomplete CLI checks on {job}")
        for layout in LAYOUTS:
            evidence = directory/(layout+"-cli.json")
            require(sha(evidence) == result["comparisons"][layout], f"changed {layout} CLI check on {job}")
            comparison = read(evidence)
            validate_comparison(comparison, layout, manifest)
            if layout == "standalone":
                capabilities = nb.canonical(comparison["backend"]) + b"\n"
                require(nb.package.sha(capabilities) == record["capabilitiesSha256"],
                        f"wrong packaged capabilities on {job}")
        expected_runner = {"linux-x64": ("Linux", "X64"), "windows-wsl2": ("Windows", "X64"),
                           "macos-arm64": ("macOS", "ARM64"), "macos-intel": ("macOS", "X64")}[job]
        require((result["runnerOS"], result["runnerArch"]) == expected_runner
                and result["machine"] == nb.HOSTS[host][1], f"unexpected runner for {job}")
        if job == "windows-wsl2":
            expected.update({"standalone-mounted", "embedded-mounted"})
            info = result["wsl"]
            require(info and info["version"] == 2 and info["distribution"] == "Ubuntu-24.04"
                    and info["machine"] == "x86_64" and "wsl2" in info["kernel"].lower(), "wrong WSL evidence")
        else:
            require(result["wsl"] is None, f"unexpected WSL record on {job}")
        require(result["logs"].keys() == expected and all(
                sha(directory/(key+".log")) == result["logs"][key]
                and (directory/(key+".log")).read_text() == smoke_log(key.split("-")[0])
                for key in expected), f"missing or changed smoke logs on {job}")
        require(set(result["rejected"]) == {"missing-standard", "missing-backend", "same-version",
                                            "duplicate", "wrong-host"}, "incomplete negative checks")
        rows[job] = result
    linux, windows = rows["linux-x64"], rows["windows-wsl2"]
    for key in ("binding", "identity", "buildId", "componentSha256", "sharedSha256",
                "archiveSha256", "manifestSha256", "archiveBytes", "installedBytes"):
        require(linux[key] == windows[key], f"WSL2 did not consume the identical Linux artifact ({key})")
    require(len({r["identity"]["sourceSha256"] for r in rows.values()}) == 1, "source archives differ")
    require(len({r["binding"]["artifact"] for r in rows.values()}) == 3, "expected exactly three native artifacts")
    require(len({r["jobId"] for r in rows.values()}) == 4, "expected four distinct Actions jobs")
    summary = dict(schema="llvqm.native-matrix/1", run=run, buildRun=build_run, revision=revision,
                   rows=rows, linuxSha256=linux["archiveSha256"], offlineChecks="passed",
                   apple="pending", releaseEligible=False)
    if index:
        summary.update(apple="verified", inputsSha256=approved, productsRun=index["productsRun"])
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    make = actions.add_parser("bind")
    make.add_argument("--record", type=Path, required=True)
    make.add_argument("--artifact", required=True)
    test = actions.add_parser("check")
    test.add_argument("--job", required=True, choices=HOST)
    test.add_argument("--artifacts", type=Path, required=True)
    test.add_argument("--binding", type=Path, required=True)
    test.add_argument("--attempt", required=True)
    test.add_argument("--runner-os", required=True)
    test.add_argument("--runner-arch", required=True)
    test.add_argument("--wsl-list", type=Path)
    test.add_argument("--mounted", type=Path)
    local = actions.add_parser("local", help="check both layouts without creating CI evidence")
    local.set_defaults(job="local", run=None, attempt=None, runner_os=platform.system(),
                       runner_arch=platform.machine())
    local.add_argument("--artifacts", type=Path, required=True)
    local.add_argument("--record-sha256", required=True, help="expected digest of record.json")
    local.add_argument("--revision", required=True)
    local.add_argument("--output", type=Path, required=True, help="new directory for local evidence")
    combine = actions.add_parser("join")
    combine.add_argument("--reports", type=Path, required=True)
    combine.add_argument("--jobs", type=Path, required=True)
    for action in (make, test, combine):
        action.add_argument("--revision", required=True)
        action.add_argument("--run", required=True)
        action.add_argument("--output", type=Path, required=True)
        if action != make:
            action.add_argument("--build-run", required=True)
            action.add_argument("--release-sha256", default="", help="Reviewed digest of the final product index")
            action.add_argument("--index", type=Path, default=Path("release/index.json"))
    args = parser.parse_args()
    try:
        if args.action == "bind":
            binding(args.record, args.output, args.revision, args.run, args.artifact)
        elif args.action in ("check", "local"):
            check(args)
        else:
            result = join(args.reports, read(args.jobs)["jobs"], args.revision, args.run, args.build_run,
                          index_path=args.index, approved=args.release_sha256)
            save(args.output, result)
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
