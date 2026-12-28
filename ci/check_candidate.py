#!/usr/bin/env python3
"""Confirm that a cleanly extracted distribution builds and runs end to end."""
from __future__ import annotations

import argparse
from importlib.metadata import version
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile

from package import BASE, MANIFEST, NAME, ROOT, VERSION, check, sha


def require(condition, error):
    if not condition:
        raise ValueError(error)


def assess(archive, out):
    require(BASE.name == ROOT and (BASE/MANIFEST).is_file(), "run from an extracted distribution")
    require(archive.name == NAME, f"expected the candidate named {NAME}")
    initial = check(archive)
    adapters = {}
    for path in sorted((BASE/"python").glob("requirements*.txt")):
        for line in path.read_text().splitlines():
            # A locked pin continues over indented hash options and comments.
            line = line.split("#", 1)[0].strip().removesuffix("\\").strip()
            if not line or line.startswith("--"):
                continue
            package, expected = line.split("==")
            key = package.split("[", 1)[0]
            adapters[key] = version(key)
            require(adapters[key] == expected, f"{key} differs from {path.name}")
    out.mkdir(parents=True, exist_ok=True)
    evidence = Path(tempfile.mkdtemp(prefix="candidate-", dir=out)).resolve()
    print("Verification directory", evidence, flush=True)
    env = os.environ.copy()
    for key in ("LLVQM_ROOT", "LEAN_PATH", "LLVQM_OVERRIDE", "LLVQM_AUDIT_OUTPUT"):
        env.pop(key, None)
    env.update(PYTHONPATH=str(BASE/"python"), LLVQM_PYTHON=sys.executable)
    log = evidence/"checks.log"
    with log.open("w", encoding="utf-8") as output:
        with subprocess.Popen([BASE/"ci/check.sh", "all"], cwd=BASE, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True) as proc:
            for line in proc.stdout:
                print(line, end="", flush=True)
                output.write(line)
            require(proc.wait() == 0, f"full suite failed, see {log}")
    transcript = log.read_text()
    counts = re.findall(r"^Ran (\d+) tests? in ", transcript, re.M)
    require(len(counts) == 4 and all(int(n) > 0 for n in counts), "incomplete suite log")
    [audit_file] = re.findall(r"^Proof audit (.+)$", transcript, re.M)
    audit_bytes = Path(audit_file).read_bytes()
    (evidence/"audit.json").write_bytes(audit_bytes)
    audit = json.loads(audit_bytes)
    require(audit["pipeline"] in audit["results"], "missing pipeline proof")
    require(audit["projectivePipeline"] in audit["results"]
            and audit["projectivePipeline"] != audit["pipeline"], "missing distinct projective proof")
    require({"Checker", "LLVQM.Request", "LLVQM.Control.Device"} <= set(audit["projectModules"]),
            "missing checker modules in the proof audit")
    definitions = json.loads((BASE/"proofs"/"definitions.json").read_text())
    pins = json.loads((BASE/"proofs"/"statements.json").read_text())
    configuration = json.loads((BASE/"proofs"/"configuration.json").read_text())
    require(audit["results"] == [name for name, _ in pins]
            and audit["statementHashes"] == dict(pins)
            and audit["definitionHashes"] == dict(definitions)
            and audit["configurationHashes"] == dict(configuration)
            and audit["kernelReplay"] == "Lean.Kernel.Environment.replay",
            "proof inventory, statements, configuration or kernel replay differ")

    def cli(*args):
        return subprocess.check_output([BASE/"bin/llvqm", *args], cwd=BASE, env=env, text=True).strip()

    for key in ("LLVQM_ROOT", "LEAN_PATH", "LLVQM_OVERRIDE", "LLVQM_AUDIT_OUTPUT"):
        os.environ.pop(key, None)
    os.environ["LLVQM_PYTHON"] = sys.executable
    sys.path.insert(0, str(BASE/"python"))
    import llvqm
    from llvqm.profiles import PINS
    from llvqm.qir import llvm, llvm_run
    require(Path(llvqm.__file__).resolve().is_relative_to(BASE), "foreign Python module")
    require(cli("--version") == "llvqm " + VERSION and llvqm.__version__ == VERSION,
            "CLI, API and distribution versions differ")
    cases = {}
    for name, bits in (("bell", [True, True]), ("order", [True, False])):
        source = BASE/"examples"/(name+".llq")
        page, manifest = evidence/(name+".html"), evidence/(name+".json")
        if name == "bell":
            result = json.loads(cli("build", source, "--target", "all", "--samples", ".25,.25",
                                    "--jit", "--json", "--report", page, "-o", evidence))
        else:
            result = llvqm.build(source, output_dir=evidence, samples=[.25,.25], jit=True, report=page)
        manifest.write_text(json.dumps(result, allow_nan=False)+"\n")
        require(result["status"] == 0 and result["execution"]["matches"]
                and result["execution"]["original"]["bits"] == bits, f"{name} execution changed")
        require(llvqm.recheck_build(result)["rechecked"] == 3, "missing rechecked device")
        require(json.loads(cli("verify-build", manifest, "--json"))["rechecked"] == 3,
                "incomplete CLI readback")
        require(page.read_text() == llvqm.render_report(result), "HTML and build record differ")
        devices = {}
        for key, item in result["devices"].items():
            proof = item["transformation"]["theorem"]
            require(proof == audit["pipeline"] and item["profileHash"] == PINS[key],
                    "unverified proof or device identity")
            require(item["search"]["compiler"] == VERSION, "wrong candidate compiler version")
            receipt = item["artifact"]
            devices[key] = dict(revision=item["revision"], file=receipt["file"], sha256=receipt["sha256"],
                                readback=receipt["readbackHash"], theorem=proof)
        cases[name] = dict(input=result["input"]["hash"], bits=bits, devices=devices,
                           manifest=sha(manifest.read_bytes()), html=sha(page.read_bytes()))
    require(initial == check(archive), "archive changed during verification")
    tools = dict(python=platform.python_version(), platform=platform.system(), machine=platform.machine(),
                 lean=subprocess.check_output(["lean", "--version"], cwd=BASE, env=env, text=True).strip(),
                 llvm=llvm_run([llvm("llvm-as"), "--version"]).strip().splitlines()[0],
                 clang=llvm_run([llvm("clang"), "--version"]).strip().splitlines()[0])
    report = dict(schema="llvqm.candidate/1", status="checked", version=VERSION,
                  archive=initial, source=sha((BASE/MANIFEST).read_bytes()), tools=tools, adapters=adapters,
                  tests=dict(zip(["python", "interop", "native", "integration"], map(int, counts), strict=True)),
                  log=sha(log.read_bytes()), auditHash=sha(audit_bytes), audit=audit, profiles=PINS, examples=cases)
    dest = evidence/"candidate.json"
    dest.write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")
    print("Candidate checks passed", initial, dest)
    print("Source inventory", report["source"])
    print("Proof declarations", len(audit["results"]), report["auditHash"])
    print("Test counts", json.dumps(report["tests"], sort_keys=True))
    for name, row in sorted(cases.items()):
        print(name, "".join(str(int(bit)) for bit in row["bits"]),
              {key: item["sha256"] for key, item in row["devices"].items()})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--output", type=Path, default=BASE/".lake"/"evidence")
    args = parser.parse_args()
    assess(args.archive.resolve(), args.output.resolve())


if __name__ == "__main__":
    main()
