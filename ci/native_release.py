"""Join the approved build with both signed products. No release is published here."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re

import macos_distribution as product
import native_bundle as nb
from native_bundle import package, require, sha

SCHEMA = "llvqm.native-inputs/1"
LINUX = "linux-x86_64"
JOBS = {LINUX: "linux-x64", "macos-arm64": "macos-arm64", "macos-x86_64": "macos-intel"}


def digest(value):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value)


def read_pinned(path, expected):
    require(digest(expected) and not path.is_symlink() and path.stat().st_size <= 1024**2, "invalid record input")
    raw = path.read_bytes()
    require(package.sha(raw) == expected, "reviewed digest differs")
    return json.loads(raw)


def validate_binding(link, host, revision, run):
    require(link["schema"] == "llvqm.artifact/1" and link["host"] == host and link["run"] == run
            and link["revision"] == revision and re.fullmatch("[1-9][0-9]*", link["artifact"])
            and digest(link["recordSha256"]) and digest(link["archiveSha256"]), "unexpected artifact binding")


def original(path, expected, revision, build_run):
    """Require a complete native build on the pinned commit, including WSL2."""
    data = read_pinned(path, expected)
    rows = data["rows"]
    require(data["schema"] == "llvqm.native-matrix/1" and data["revision"] == revision
            and data["run"] == data["buildRun"] == build_run and data["apple"] == "pending"
            and data["offlineChecks"] == "passed" and data["releaseEligible"] is False
            and rows.keys() == set(JOBS.values()) | {"windows-wsl2"}
            and rows["linux-x64"]["binding"] == rows["windows-wsl2"]["binding"]
            and data["linuxSha256"] == rows["linux-x64"]["archiveSha256"], "expected a complete build run")
    sources = set()
    for job, row in rows.items():
        host = LINUX if job == "windows-wsl2" else next(h for h in JOBS if JOBS[h] == job)
        item = row["identity"]
        validate_binding(row["binding"], host, revision, build_run)
        require(row["job"] == job and row["run"] == build_run and row["status"] == "passed"
                and row["host"] == host == item["platform"] and item["revision"] == revision
                and item["version"] == package.VERSION and item["leanPin"] == nb.PIN
                and item["leanCommit"] == nb.LEAN_COMMIT and item["sdkArchiveVerified"] is True
                and item["leanArchiveSha256"] == nb.HOSTS[host][3] and digest(item["sourceSha256"])
                and row["archiveSha256"] == row["binding"]["archiveSha256"]
                and row["apple"] == ("inapplicable" if host == LINUX else "pending"), "wrong native build")
        sources.add(item["sourceSha256"])
    require(len(sources) == 1 and len({r["binding"]["artifact"] for r in rows.values()}) == 3,
            "different sources or duplicate build artifacts")
    return rows


def check_apple(record, original_link):
    host, apple = record["host"], record["apple"]
    require(isinstance(apple, dict) and apple["product"] == product.header(host)
            and apple["notarization"] == "Accepted" and apple["stapler"] == apple["gatekeeper"] == "verified"
            and apple["inputArchiveSha256"] == original_link["archiveSha256"]
            and apple["inputRecordSha256"] == original_link["recordSha256"]
            and apple["submittedSha256"] != apple["stapledSha256"] == record["archiveSha256"]
            and all(digest(apple[key]) for key in ("submittedSha256", "stapledSha256", "teamSha256",
                                                   "signingSha256", "notaryLogSha256")),
            "wrong Mac product, original input or notarization evidence")


def make_index(rows, folder, revision, build_run, products_run, matrix_sha):
    """The Linux link is carried over verbatim. Only the two Mac products are new artifacts."""
    packages = {}
    teams = set()
    for host, job in JOBS.items():
        row = rows[job]
        before = link = row["binding"]
        name = nb.archive_name(host)+".tar.gz"
        if host in product.TARGET:
            root = folder/("binding-"+host)
            link = json.loads((root/"binding.json").read_bytes())
            validate_binding(link, host, revision, products_run)
            record = read_pinned(root/"record.json", link["recordSha256"])
            name = product.name(host)
            require(record["schema"] == nb.RECORD and record["host"] == host and record["name"] == name
                    and record["archiveSha256"] == link["archiveSha256"] and record["releaseEligible"] is False
                    and record["identity"]["sourceSha256"] == row["identity"]["sourceSha256"]
                    and record["identity"]["revision"] == revision, "unexpected product record")
            check_apple(record, before)
            teams.add(record["apple"]["teamSha256"])
        packages[host] = dict(name=name, original=before, binding=link)
    require(len(teams) == 1, "different Developer ID teams")
    return dict(schema=SCHEMA, revision=revision, version=package.VERSION, buildRun=build_run,
                productsRun=products_run, matrixSha256=matrix_sha, sourceSha256=rows["linux-x64"]["identity"]["sourceSha256"],
                packages=packages, teamSha256=teams.pop(), releaseEligible=False)


def load(path, expected, revision, build_run):
    record = read_pinned(path, expected)
    require(record["schema"] == SCHEMA and record["version"] == package.VERSION and record["revision"] == revision
            and record["buildRun"] == build_run and re.fullmatch("[1-9][0-9]*", record["productsRun"])
            and record["productsRun"] != build_run and record["releaseEligible"] is False
            and record["packages"].keys() == nb.HOSTS.keys()
            and all(digest(record[key]) for key in ("matrixSha256", "teamSha256", "sourceSha256")),
            "wrong product index")
    for host, entry in record["packages"].items():
        validate_binding(entry["original"], host, revision, build_run)
        validate_binding(entry["binding"], host, revision, build_run if host == LINUX else record["productsRun"])
        name = nb.archive_name(host)+".tar.gz" if host == LINUX else product.name(host)
        require(entry["name"] == name and ((entry["binding"] == entry["original"]) == (host == LINUX)),
                "wrong distribution name or rebuilt Linux input")
    return record


def verify(index, link, record):
    """Called before extraction or privileged installation, and again by the aggregate."""
    host = record["host"]
    entry = index["packages"][host]
    identity = record["identity"]
    require(link == entry["binding"] and record["archiveSha256"] == link["archiveSha256"]
            and record["name"] == entry["name"] and record["sourceArchive"] == package.NAME
            and record["schema"] == nb.RECORD and record["releaseEligible"] is False
            and identity["platform"] == host and identity["version"] == index["version"]
            and identity["sourceSha256"] == index["sourceSha256"] and identity["revision"] == index["revision"]
            and identity["leanPin"] == nb.PIN and identity["leanCommit"] == nb.LEAN_COMMIT
            and identity["sdkArchiveVerified"] is True and identity["leanArchiveSha256"] == nb.HOSTS[host][3],
            "unapproved archive or build")
    if host == LINUX:
        require(record["apple"] == "inapplicable", "unexpected Linux record")
    else:
        check_apple(record, entry["original"])
        require(record["apple"]["teamSha256"] == index["teamSha256"], "different Developer ID team")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--matrix", type=Path, required=True)
    parser.add_argument("--matrix-sha256", required=True)
    parser.add_argument("--build-run", required=True)
    parser.add_argument("--products-run", required=True)
    parser.add_argument("--bindings", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    try:
        rows = original(args.matrix, args.matrix_sha256, args.revision, args.build_run)
        index = make_index(rows, args.bindings, args.revision, args.build_run, args.products_run, args.matrix_sha256)
        nb.save(args.output, index)
        checksum = sha(args.output)
        load(args.output, checksum, args.revision, args.build_run)
        for item in index["packages"].values():
            print(item["name"], item["binding"]["archiveSha256"])
        print("index.json", checksum)
    except (KeyError, OSError, TypeError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
