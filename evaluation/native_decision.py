"""Recheck all three final native files, the four installation jobs and their independent approval."""
from __future__ import annotations

import argparse
import json
from pathlib import Path

import decision
from decision import ERRORS, RELEASES, agent_review, package, read, require
import native_qualification as qualification
import native_release as release
from native_bundle import sha

CANDIDATE = RELEASES/f"v{package.VERSION}-native-candidate.json"
REVIEW = RELEASES/f"v{package.VERSION}-native-review.json"


def verify(ref, assets, evidence):
    """Accept a separately authenticated index, never digests inferred from the downloads."""
    revision, build = ref["revision"], ref["buildRun"]
    require(ref["schema"] == "llvqm.native-reference/1" and ref["version"] == package.VERSION,
            "different release")
    path = assets/"index.json"
    index = release.load(path, ref["archive"], revision, build)
    require(index["teamSha256"] == ref["teamSha256"] and index["productsRun"] == ref["productsRun"],
            "different publisher or product run")
    require(package.check(assets/package.NAME) == index["sourceSha256"] == ref["sourceSha256"],
            "different source archive")
    for host, item in index["packages"].items():
        archive = assets/item["name"]
        record = evidence/("report-"+release.JOBS[host])/"record.json"
        require(sha(record) == item["binding"]["recordSha256"], "changed final record")
        require(not archive.is_symlink() and sha(archive) == item["binding"]["archiveSha256"]
                and archive.stat().st_size == read(record)["archiveBytes"], f"different distribution for {host}")
    workflow = evidence/"offline-matrix"
    saved = release.read_pinned(workflow/"matrix.json", ref["matrixSha256"])
    tasks = release.read_pinned(workflow/"jobs.json", ref["jobsSha256"])["jobs"]
    observed = qualification.join(evidence, tasks, revision, ref["run"], build,
                                  index_path=path, approved=ref["archive"])
    require(observed == saved and observed["apple"] == "verified", "matrix does not match final reports")
    return observed


def decide(ref, assets, evidence, source_checks, *, review_path=REVIEW):
    result = dict(schema="llvqm.native-assessment/1", version=package.VERSION, verdict="hold", reasons=[])
    if ref is None:
        result["reasons"].append(f"missing candidate record {CANDIDATE.name}")
        return result
    try:
        matrix = verify(ref, assets, evidence)
        result.update(indexSha256=ref["archive"], matrixSha256=ref["matrixSha256"],
                      run=matrix["run"], linuxSha256=matrix["linuxSha256"])
        source_ref = read(decision.REFERENCE)
        require(source_ref["commit"] == ref["revision"] and source_ref["archive"] == ref["sourceSha256"],
                "source decision belongs to another candidate")
        source = decision.decide(source_ref, assets/package.NAME, source_checks)
        result["source"] = source["verdict"]
    except FileNotFoundError as exc:
        result["reasons"].append(f"missing evidence ({exc})")
        return result
    except ERRORS as exc:
        result.update(verdict="fail", reasons=[f"candidate verification failed ({exc})"])
        return result
    if source["verdict"] != "pass":
        result.update(verdict=source["verdict"], reasons=source["reasons"])
        return result
    try:
        review = agent_review(ref, review_path)
        result["review"] = review
        result["verdict"] = {"approve": "pass", "hold": "hold", "reject": "fail"}[review["decision"]]
        if review["decision"] != "approve":
            result["reasons"].append(review["reason"])
    except ERRORS as exc:
        result["reasons"].append(f"review of this exact native index required ({exc})")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("assets", type=Path, help="source, three products and index.json")
    parser.add_argument("reports", type=Path, help="four report-* directories and offline-matrix")
    parser.add_argument("source_checks", type=Path, help="directory with candidate.json")
    args = parser.parse_args()
    try:
        result = decide(read(CANDIDATE) if CANDIDATE.exists() else None, args.assets, args.reports, args.source_checks)
    except ERRORS as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2, sort_keys=True))
    return {"pass": 0, "fail": 1, "hold": 3}[result["verdict"]]


if __name__ == "__main__":
    raise SystemExit(main())
