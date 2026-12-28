"""Assess an exact Linux bundle and its retained evidence without running the binary."""
import argparse
import json
from pathlib import Path
import re

from decision import (ERRORS, REFERENCE as SOURCE, RELEASES, agent_review, checksum,
                      package, read, require)
import linux_bundle as linux

REFERENCE = RELEASES/linux.REFERENCE
STEM = f"v{package.VERSION}-linux-x86_64"
REVIEW = RELEASES/(STEM + "-review.json")
EVIDENCE = RELEASES/STEM


def check_logs(ref, folder):
    """The original two-platform tests predate the embedded inventory."""
    if ref["layout"] == "external":
        tests = {
            "binary-archive-audit.log": (ref["sourceArchive"], ref["archive"], ref["files"][linux.KERNEL]),
            "final-test-linux-clean.log": (ref["archive"], "bell=11 adaptive=111 order=10",
                                           "no Lean or Lake on PATH"),
            "final-test-linux-full.log": (ref["files"][linux.KERNEL], "four portable examples",
                                          "Rechecked 3 files", "JIT adaptive=111", "Full binary checks complete"),
        }
        require(checksum(folder/"README-linux.md") == ref["files"]["README.md"], "bundle README differs")
    else:
        files = ref["files"]
        helper = linux.linker_bundle.HELPER
        lines = [f'{ref["archive"]}  llvqm-{ref["version"]}-linux-x86_64.tar.gz',
                 *(f"{files[p]}  {p}" for p in (linux.KERNEL, linux.CHECKER, helper) if p in files),
                 "Relocated CLI, portable examples and Python API passed without Lean or Lake on PATH",
                 "Four examples reproduced using the relocated compiled modules",
                 "Bell JIT, report and three device readbacks passed"]
        if linux.HOST_DRIVER in files:
            lines.append("Relocated version 2 host linker produced a standalone program for 25 and 29")
        if linux.PORTABLE_DRIVER in files:
            lines.append("Relocated version 2 SDK linked and ran a portable control graph")
        if "python/llvqm/qjit.py" in files:
            lines.append("Relocated qJIT passed R3, Rinf, R3 with stages 3, 4, 3 and bits 0, 1, 0")
        if helper in files:
            lines.append("Relocated qlink selected the packaged Rust linker without Cargo")
            if linux.PORTABLE_DRIVER in files:
                lines.append("Lean to Rust replay passed without Python or Cargo on PATH, standalone executable ran alone")
        tests = {linux.SMOKE_LOG: lines}
    require(set(ref["logs"]) == tests.keys(), "incomplete smoke test inventory")
    for name, expected in tests.items():
        path = folder/name
        require(checksum(path) == ref["logs"][name], f"smoke transcript differs: {name}")
        log = path.read_text()
        evidence = log.splitlines() if name == linux.SMOKE_LOG else log
        for phrase in expected:
            require(phrase in evidence, f"missing check in {name}: {phrase}")


def decide(ref, source_ref, archive, source, folder=EVIDENCE, review_path=REVIEW, *, version=package.VERSION):
    gates = dict(identity="unverified", files="unverified", smoke="unverified", agent="unverified")
    result = dict(schema="llvqm.linux-assessment/1", version=version, gates=gates,
                  verdict="hold", reasons=[])
    try:
        require(ref and source_ref, "missing candidate record")
        layout = "external" if version == "0.1.0" else "embedded"
        require(ref["schema"] == "llvqm.linux-reference/1" and ref["layout"] == layout
                and source_ref["schema"] == "llvqm.reference/1"
                and ref["version"] == source_ref["version"] == version
                and re.fullmatch(r"[a-f0-9]{40}", ref["commit"]), "invalid Linux or source record")
        require(archive.name == f"llvqm-{version}-linux-x86_64.tar.gz"
                and source.name == f"llvqm-{version}.tar.gz", "unexpected archive name")
        require(linux.file_hash(archive) == ref["archive"], "Linux archive differs from the reviewed candidate")
        require(linux.file_hash(source) == ref["sourceArchive"] == source_ref["archive"]
                and linux.index(source, version)[0] == ref["sourceInventory"] == source_ref["source"],
                "source archive or inventory differs")
    except ERRORS as exc:
        result["reasons"].append(f"candidate identity needs verification ({exc})")
        return result
    gates["identity"] = "pass"
    result.update(archive=ref["archive"], source=ref["sourceArchive"], commit=ref["commit"])
    try:
        files = linux.inspect(archive, source, ref["commit"], version=version)
        require(files == ref["files"], "payload inventory differs")
        gates["files"] = "pass"
        result["files"] = len(files)
        check_logs(ref, folder)
        gates["smoke"] = "pass"
    except FileNotFoundError as exc:
        result["reasons"].append(f"missing evidence ({exc})")
    except ERRORS as exc:
        gates["smoke" if gates["files"] == "pass" else "files"] = "fail"
        result["reasons"].append(str(exc))
    try:
        review = agent_review(ref, review_path)
        result["review"] = review
        gates["agent"] = {"approve": "pass", "reject": "fail", "hold": "hold"}[review["decision"]]
        if gates["agent"] != "pass":
            result["reasons"].append(f'{review["agent"]}: {review["reason"]}')
    except ERRORS as exc:
        result["reasons"].append(f"Linux archive confirmation required ({exc})")
    if "fail" in gates.values():
        result["verdict"] = "fail"
    elif all(v == "pass" for v in gates.values()):
        result["verdict"] = "pass"
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="Linux x86_64 archive")
    parser.add_argument("source", type=Path, help="associated LLVQM source archive")
    args = parser.parse_args()
    try:
        match = re.fullmatch(r"llvqm-(\d+\.\d+\.\d+)-linux-x86_64\.tar\.gz", args.archive.name)
        require(match, "unexpected Linux archive name")
        version = match[1]
        stem = f"v{version}-linux-x86_64"
        result = decide(read(RELEASES/(stem + "-candidate.json")),
                        read(RELEASES/f"v{version}-candidate.json"), args.archive, args.source,
                        RELEASES/stem, RELEASES/(stem + "-review.json"), version=version)
    except ERRORS as exc:
        result = dict(schema="llvqm.linux-assessment/1", verdict="hold", reasons=[str(exc)])
    print(json.dumps(result, indent=2, sort_keys=True))
    return {"pass": 0, "fail": 1, "hold": 3}[result["verdict"]]


if __name__ == "__main__":
    raise SystemExit(main())
