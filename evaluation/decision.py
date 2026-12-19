"""Check a release candidate and the AI agent's decision for that archive."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys
import tarfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"ci"))
sys.path.insert(0, str(ROOT/"python"))
import package
from llvqm import recheck_build
from llvqm.artifacts import strict_json
from llvqm.core import PASSES, digest
from llvqm.profiles import PINS, profile
from llvqm.native import THEOREM
from llvqm.report import render_report

RELEASES = ROOT/"docs/releases"
REFERENCE = RELEASES/f"v{package.VERSION}-candidate.json"
REVIEW = RELEASES/f"v{package.VERSION}-review.json"

SUITES = {"all", "core", "proofs", "python", "interop", "native"}
FILES = {"kingston": "kingston.qasm", "forte": "forte.json", "h2": "h2.bc"}
EXAMPLES = {"bell": [True, True], "order": [True, False]}
ERRORS = (KeyError, TypeError, ValueError, OSError, AttributeError, IndexError, tarfile.TarError)


def read(path):
    return strict_json(path.read_bytes())


def require(ok, message):
    if not ok:
        raise ValueError(message)


def exact(a, b):
    return json.dumps(a, sort_keys=True, allow_nan=False) == json.dumps(b, sort_keys=True, allow_nan=False)


def checksum(path):
    return package.sha(path.read_bytes())


def identity(ref, archive, report):
    require(ref["schema"] == "llvqm.reference/1" and report["schema"] == "llvqm.candidate/1",
            "unrecognized reference or candidate record")
    require(archive.name == package.NAME and ref["version"] == package.VERSION == report["version"],
            "candidate version or filename differs")
    require(ref["archive"] == report["archive"] == package.check(archive), "archive digest differs")
    with tarfile.open(archive, "r:gz") as tar:
        index = tar.extractfile(package.ROOT + "/" + package.MANIFEST).read()
    require(ref["source"] == report["source"] == package.sha(index), "source inventory differs")


def ci(ref, report, root):
    """Check the retained Actions snapshot and the matching local build transcript."""
    require(re.fullmatch("[a-f0-9]{40}", ref["commit"]) and re.fullmatch("[a-f0-9]{40}", ref["head"]),
            "missing reference commit")
    require(set(ref["ci"]) == {"push", "pull_request"}, "both Actions runs are required")
    for key in ("run", "all_job"):
        require(ref["ci"]["push"][key] != ref["ci"]["pull_request"][key], "duplicated CI run")
    for jobset in ref["ci"].values():
        require(jobset["head"] == ref["head"] and type(jobset["run"]) is int and jobset["run"] > 0
                and type(jobset["all_job"]) is int and jobset["all_job"] > 0
                and jobset["archive"] == ref["archive"] and jobset["source"] == ref["source"]
                and jobset["audit"] == ref["audit"]
                and jobset["jobs"] == dict.fromkeys(SUITES, "success"), "incomplete CI snapshot")
    log = root/"checks.log"
    require(checksum(log) == report["log"] and report["status"] == "checked", "incomplete check log")
    text = log.read_text()
    counts = list(map(int, re.findall(r"^Ran (\d+) tests? in ", text, re.M)))
    names = ("python", "interop", "native", "integration")
    require(len(counts) == 4 and all(counts) and len(re.findall(r"^OK$", text, re.M)) == 4
            and "LLVQM Lean tests passed" in text
            and exact(report["tests"], ref["tests"]) and exact(dict(zip(names, counts)), report["tests"]),
            "suite totals or results differ")


def proofs(ref, report, root):
    path = root/"audit.json"
    require(ref["audit"] == report["auditHash"] == checksum(path), "proof audit digest differs")
    audit = read(path)
    require(audit == report["audit"] and audit["schema"] == "llvqm.audit/1"
            and audit["pipeline"] == THEOREM and THEOREM in audit["results"]
            and audit["passes"] == list(PASSES)
            and set(audit["allowedAxioms"]) == {"propext", "Classical.choice", "Quot.sound"},
            "proof registry differs")


def files(ref, report, root):
    """Check hashes and readback receipts against the actual retained files."""
    require(report["profiles"] == ref["profiles"] == PINS and set(report["examples"]) == set(EXAMPLES),
            "incomplete example or profile set")
    for name, bits in EXAMPLES.items():
        record = report["examples"][name]
        manifest, page = root/(name+".json"), root/(name+".html")
        require(checksum(manifest) == record["manifest"] and checksum(page) == record["html"],
                f"{name} manifest or report changed")
        build = read(manifest)
        require(exact(build["status"], 0) and set(build["devices"]) == set(record["devices"]) == set(FILES)
                and sorted(build["files"]) == sorted(FILES.values())
                and record["input"] == ref["examples"][name] == build["input"]["hash"] == digest(build["input"]["ir"])
                and exact(record["bits"], bits) and exact(build["execution"]["original"]["bits"], bits)
                and exact(build["execution"]["jit"]["bits"], bits) and build["execution"]["matches"] is True
                and page.read_text() == render_report(build), f"{name} execution or HTML differs")
        # Resolve the fresh run directory relative to this evidence bundle, even after a move.
        dirname = Path(build["directory"]).name
        require(dirname.startswith("run-") and (root/dirname).resolve().parent == root.resolve(),
                "invalid run location")
        folder = root/dirname
        require(not folder.is_symlink() and {p.name for p in folder.iterdir()} == set(FILES.values())
                and all((folder/file).is_file() and not (folder/file).is_symlink() for file in FILES.values()),
                f"{name} output directory differs")
        for key, file in FILES.items():
            entry = record["devices"][key]
            item = build["devices"][key]
            receipt = item["artifact"]
            winner = item["search"]["candidates"][item["search"]["selected"]]
            require(exact(item["status"], 0) and item["profileHash"] == PINS[key]
                    and item["search"]["compiler"] == package.VERSION and winner["rank"] == 1
                    and winner["checks"] == dict(receipt["checks"], proof="checked", constraints="checked")
                    and item["revision"] == entry["revision"] == profile(key)["revision"]
                    and item["transformation"]["theorem"] == entry["theorem"] == winner["theorem"] == THEOREM
                    and receipt["file"] == entry["file"] == file
                    and receipt["sha256"] == entry["sha256"] == checksum(folder/file)
                    and receipt["sha256"] == winner["evidence"]["fields"]["artifact"]
                    and receipt["readbackHash"] == entry["readback"] == winner["evidence"]["fields"]["readback"]
                    and receipt["checks"]["isa"] == receipt["checks"]["readback"] == "checked"
                    and all(value == "checked" for value in receipt["checks"].values()),
                    f"{name} {key} file or verification receipt differs")
        checked = recheck_build(build, directory=folder)
        require(checked["rechecked"] == len(FILES) and checked["status"] == 0,
                f"incomplete independent readback for {name}")


def agent_review(ref, path):
    """Read one explicit decision. Rebuilding the same version can change its archive."""
    review = read(path)
    require(isinstance(review, dict) and set(review) == {"version", "archive", "agent", "decision", "reason"},
            "expected a release review with version, archive, agent, decision and reason")
    require(review["version"] == ref["version"] and review["archive"] == ref["archive"],
            "review belongs to a different release candidate")
    require(all(isinstance(review[k], str) and review[k].strip() for k in ("agent", "reason")),
            "missing agent or review reason")
    require(review["decision"] in ("approve", "hold", "reject"), "unknown review decision")
    return review


def decide(ref, archive, evidence, review_path=REVIEW):
    """A matching approval and successful engineering checks allow release."""
    gates = dict(identity="unverified", ci="unverified", proofs="unverified",
                 files="unverified", agent="unverified")
    result = dict(schema="llvqm.assessment/2", version=package.VERSION, gates=gates,
                  verdict="hold", reasons=[])
    if ref is None:
        result["reasons"].append(f"missing candidate record {REFERENCE.name}")
        return result
    try:
        result.update(commit=ref["commit"], archive=ref["archive"], source=ref["source"])
        contents = (evidence/"candidate.json").read_bytes()
        report = strict_json(contents)
        identity(ref, archive, report)
        result["evidence"] = package.sha(contents)
    except ERRORS as exc:
        result["reasons"].append(f"candidate identity needs verification ({exc})")
        return result
    gates["identity"] = "pass"
    for name, check in (("ci", ci), ("proofs", proofs), ("files", files)):
        try:
            check(ref, report, evidence)
            gates[name] = "pass"
            if name == "ci":
                result["tests"] = report["tests"]
            elif name == "proofs":
                result["audited"] = len(report["audit"]["results"])
            else:
                result["rechecked"] = len(EXAMPLES) * len(FILES)
        except (ImportError, FileNotFoundError) as exc:
            gates[name] = "unverified"
            result["reasons"].append(f"{name} unavailable ({exc})")
        except ERRORS as exc:
            gates[name] = "fail"
            result["reasons"].append(f"{name} ({exc})")
    try:
        review = agent_review(ref, review_path)
        result["review"] = review
        gates["agent"] = {"approve": "pass", "hold": "hold", "reject": "fail"}[review["decision"]]
        if gates["agent"] != "pass":
            result["reasons"].append(f'{review["agent"]}: {review["reason"]}')
    except ERRORS as exc:
        result["reasons"].append(f"AI agent confirmation required for this archive ({exc})")
    if "fail" in gates.values():
        result["verdict"] = "fail"
    elif all(status == "pass" for status in gates.values()):
        result["verdict"] = "pass"
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("evidence", type=Path, help="directory containing candidate.json")
    args = parser.parse_args()
    ref = read(REFERENCE) if REFERENCE.exists() else None
    result = decide(ref, args.archive, args.evidence)
    print(json.dumps(result, indent=2, sort_keys=True, allow_nan=False))
    return {"pass": 0, "fail": 1, "hold": 3}[result["verdict"]]


if __name__ == "__main__":
    try:
        sys.exit(main())
    except ERRORS as exc:
        sys.exit(f"assessment: {exc}")
