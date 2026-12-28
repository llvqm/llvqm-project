"""Build twice, transfer, run and reconcile Issue 166's five host combinations.

Only use executables from a trusted build. A checksum is not a signature.
The target needs Python to run this harness, but each program is tested alone.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
from itertools import product
import json
import os
from pathlib import Path
import platform
import shutil
import socket
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"ci"))
sys.path.insert(0, str(ROOT/"python"))
import host_image
from llvqm.executable import read_index
from llvqm.host_aot import MINIMAL_INIT

MAC = ("macos-arm64", "macos-x86_64")
LINUX = "linux-x86_64"
ROUTES = [*product(MAC, MAC), (LINUX, LINUX)]
FLAGS = ("L0H0", "L1H0", "L0H1", "L1H1")
SCHEMA = "llvqm.host-check/1"
CALLS = [("Decision", "Decision.agrees"), ("Feedback", "differs")]
CASES = list(product((True, False), (".75,.1", ".25,.9")))
MINIMUM = "15.0"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write(path, data):
    with path.open("x", encoding="utf-8") as stream:
        json.dump(data, stream, indent=2, ensure_ascii=False, allow_nan=False, sort_keys=True)
        stream.write("\n")


def read(path):
    return json.loads(path.read_bytes())


def identity():
    paths = (ROOT/"ci/source-files.txt").read_text().splitlines()
    inventory = {p: digest(ROOT/p) for p in paths}
    return dict(schema=SCHEMA, source=sha(json.dumps(inventory, sort_keys=True).encode()),
                revision=os.getenv("GITHUB_SHA"), lean=(ROOT/"lean-toolchain").read_text().strip())


def machine():
    system = "macos" if sys.platform == "darwin" else sys.platform
    name = f"{system}-{platform.machine()}"
    require(name in (*MAC, LINUX), f"unsupported host {name}")
    if system == "macos" and name == MAC[1]:
        translated = subprocess.check_output(["sysctl", "-in", "sysctl.proc_translated"], text=True)
        require(translated.strip() != "1", "Intel verification requires an Intel Mac")
    return name


def variants():
    for flags in FLAGS:
        for build in ("first", "second", "reuse"):
            yield flags, build
    yield FLAGS[0], "objects"


def target_spec(target):
    system, cpu = target.split("-")
    return dict(os=system, cpu=cpu, minimum=MINIMUM if target in MAC else None)


def verify_index(image, index, target, flags, *, portable=False):
    spec = target_spec(target)
    require({k: image[k] for k in spec} == spec == index["target"], f"{target}: wrong executable target")
    require(index["optimization"] == dict(level="-O1", tune="generic", lto=flags[1]=="1",
                                          hostLto=flags[3]=="1"), f"{flags}: incorrect retained flags")
    entry = "retry" if portable else "classifyResult"
    size = 6 if portable else 9 if flags[1]=="1" else 11
    require(index["entry"] == entry and index["abi"]["runtime"] == "control/2"
            and index["abi"]["lean"] == (ROOT/"lean-toolchain").read_text().strip()
            and index["staticInstructions"] == size, "unexpected program")
    calls = [] if portable else CALLS
    require([(h["module"], h["name"]) for h in index["hosts"]] == [([m], n) for m,n in calls],
            "wrong host references")
    require(str(ROOT) not in json.dumps(index), "development path in the executable index")


def inspect_app(path, target, flags, *, portable=False):
    image = host_image.inspect(path)
    index = read_index(path)
    verify_index(image,index,target,flags,portable=portable)
    return dict(index=index, image=image, bytes=path.stat().st_size, sha256=digest(path))


def mac_paths(applications=Path("/Applications")):
    return [ROOT, Path.home()/".elan", applications/"Xcode.app",
            *sorted(applications.glob("Xcode*.app")), Path("/Library/Developer"),
            Path("/opt/homebrew"), Path("/usr/local")]


def probe_path(root):
    """Pick an existing regular file without following links out of the tree."""
    if root.is_file():
        return root
    for folder, _, files in os.walk(root):
        for name in sorted(files):
            path = Path(folder)/name
            if not path.is_symlink() and path.is_file():
                return path
    return root  # Even an empty directory must deny metadata reads.


def mac_isolation(paths):
    blocked = sorted({path for root in paths for path in (root, root.resolve())})
    rules = " ".join(f"(subpath {json.dumps(str(p), ensure_ascii=False)})" for p in blocked)
    policy = f"(version 1)(allow default)(deny network*)(deny file-read* {rules})"
    wrapper = ["/usr/bin/sandbox-exec", "-p", policy]

    def probe(prefix, path):
        return subprocess.run([*prefix, "/usr/bin/stat", "-f", "%z", str(path)], cwd="/",
                              env={"LC_ALL": "C"}, capture_output=True, text=True, timeout=10)

    require(probe(wrapper, "/usr/bin/stat").returncode == 0, "cannot start sandbox probe")
    for root in blocked:
        if not root.exists():
            continue
        path = probe_path(root)
        require(probe([], path).returncode == 0, f"cannot check sandbox rule for {root}")
        result = probe(wrapper, path)
        require(result.returncode == 1 and result.stderr.strip().endswith(
            ("Operation not permitted", "Permission denied")), f"sandbox did not deny reads under {root}")
        print(f"Verified sandbox read denial under {root}", flush=True)
    return wrapper


def isolation(target):
    if target in MAC:
        # Apple's policy also blocks the source checkout and build tools. The
        # binary is executed from a separate directory outside those paths.
        return "sandbox-exec", mac_isolation(mac_paths())
    # The CI invocation enters a fresh network namespace and drops root first.
    interfaces = {name for _,name in socket.if_nameindex()}
    require(os.geteuid() != 0 and interfaces == {"lo"}, "run in an isolated Linux network namespace as non-root")
    return "linux-network-namespace", []


def validate_trace(result, index, keep, samples):
    coin, draw = map(float, samples.split(","))
    first = coin < 0.5
    second = first == keep
    bits = [first, second, first != second]
    events = result["events"]
    prefix = ["h"] + ([] if index["optimization"]["lto"] else ["cx", "cx"])
    order = prefix + ["measure", "host", "branch"] + (["x", "jump"] if second else []) + [
        "measure", "host", "return"]
    require(result["status"] == "returned" and result["bits"] == bits and result["draws"] == 2
            and result["steps"] == len(events) and result["truncated"] is False, "wrong result or step count")
    require([e["name"] if e["kind"] == "gate" else e["kind"] for e in events] == order,
            "operation order differs")
    require([e["index"] for e in events] == list(range(len(order))), "nonconsecutive steps")
    require([(e["wire"], e["sample"], e["bit"]) for e in events if e["kind"] == "measure"] ==
            [(0,coin,first), (1,draw,second)], "measurement order differs")
    require([e["out"] for e in events if e["kind"] == "host"] == [h["out"] for h in index["hosts"]],
            "host invocation order differs")
    require([e["bit"] for e in events if e["kind"] == "branch"] == [second], "wrong branch")


def validate_retry(result):
    require(result["status"]=="returned" and result["bits"]==[True] and result["draws"]==2
            and result["steps"]==10, "wrong retry result")
    events = result["events"]
    require([e["kind"] for e in events] == ["jump"] + ["gate","measure","compute","branch"]*2 + ["return"]
            and [(e["bit"],e["sample"]) for e in events if e["kind"]=="measure"] == [(False,.75),(True,.25)],
            "wrong retry trace")


def exercise(app, index, wrapper):
    require(list(app.parent.iterdir()) == [app], "the executable must be alone")
    def run(*args, stdin=""):
        command = [*wrapper, str(app), *args]
        proc = subprocess.run(command, env={"PATH": "", "HOME": str(app.parent)}, cwd=app.parent,
                              input=stdin, capture_output=True, text=True, timeout=40)
        require(proc.returncode == 0 and not proc.stderr, f"standalone process {proc.returncode}: {proc.stderr}")
        return proc.stdout

    observations = []
    portable = index["entry"]=="retry"
    port = "want" if portable else "keep"
    for value, samples in ([(True, ".75,.25")] if portable else CASES):
        args = ["--inputs", json.dumps({port: value}), "--samples", samples, "--trace-limit", "32"]
        result = json.loads(run(*args))
        if portable:
            validate_retry(result)
        else:
            validate_trace(result, index, value, samples)
        rows = [json.loads(line) for line in run(*args, "--session", stdin="1\n"*result["steps"]).splitlines()]
        require(len(rows) == result["steps"] and rows[-1] == result, "resumption changed the final state")
        for step, row in enumerate(rows, 1):
            require(row["steps"] == step and row["events"] == result["events"][:step],
                    f"resumption differs at step {step}")
        observations.append(dict({port:value}, samples=samples, result=result, resumes=len(rows)))
    require(list(app.parent.iterdir()) == [app], "unexpected file created by app")
    return observations


def run_package(source, output, isolated):
    target = machine()
    build = read(source/"build.json")
    developer = build["developer"]
    require(build["identity"] == identity() and build["target"] == target and (developer,target) in ROUTES,
            "wrong build source, revision or CPU")
    mode, wrapper = isolation(target) if isolated else ("empty-path", [])
    results = {}
    for flags, variant in [*variants(), ("L0H1", "portable")]:
        portable = variant == "portable"
        key = variant if portable else f"{flags}-{variant}"
        expected = (build if portable else build["programs"])[key]["executable"]
        with tempfile.TemporaryDirectory() as tmp:
            app = Path(tmp).resolve()/"app"
            with gzip.open(source/(key+".gz"), "rb") as zipfile, app.open("xb") as dest:
                shutil.copyfileobj(zipfile, dest)
            require(inspect_app(app, target, flags, portable=portable) == expected, f"{key}: altered executable")
            app.chmod(0o500)
            observations = exercise(app, expected["index"], wrapper)
            require(digest(app) == expected["sha256"], f"{key}: program changed during execution")
        results[key] = dict(sha256=expected["sha256"], cases=observations)
        print(f"{developer} → {target} {key}: {len(observations)} inputs with one-step resumption", flush=True)
    retry = results.pop("portable")
    doc = dict(build=build, results=results, portable=retry, system=platform.platform(), isolation=mode)
    validate_route(doc, require_isolation=isolated)
    write(output, doc)


def validate_route(doc, *, require_isolation=True):
    build = doc["build"]
    pair = build["developer"], build["target"]
    local = identity()
    if local["revision"] is None:  # Offline replay from an extracted source distribution.
        local["revision"] = build["identity"]["revision"]
    require(pair in ROUTES and build["identity"] == local, f"unexpected route or source {pair}")
    if require_isolation:
        expected = "linux-network-namespace" if pair[1] == LINUX else "sandbox-exec"
        require(doc["isolation"] == expected, f"missing isolation for {pair}")
    keys = {f"{flags}-{variant}" for flags,variant in variants()}
    programs = build["programs"]
    require(set(programs) == set(doc["results"]) == keys and set(build["comparisons"]) == set(FLAGS),
            f"{pair}: incomplete runs")
    require({"Main.oq","Decision.oq","Feedback.oq","libFeedback.aq","retry.llqir","retry.llqir.debug.json",
             "Main.oq.c","Decision.oq.c","Feedback.oq.c"} == set(build["commonInputs"]), "incomplete inputs")
    require("ABI import mismatch for Decision" in build["negative"]["transitive"], "missing ABI rejection")
    for flags, variant in variants():
        name = f"{flags}-{variant}"
        row = programs[name]
        exe = row["executable"]
        verify_index(exe["image"],exe["index"],pair[1],flags)
        require({"unit0.c","unit1.c","unit2.c","part0.checked.llqir","part1.checked.host.json",
                 "index.json","units.json"} <= row["intermediates"].keys(), f"{name}: missing stages")
        if flags[3]=="1":
            require({"unit0.bc","unit1.bc","unit2.bc"} <= row["intermediates"].keys(),
                    f"{name}: missing bitcode")
        result = doc["results"][name]
        require(result["sha256"] == exe["sha256"] and exe["bytes"] > 0 and row["linkSeconds"] > 0,
                f"{name}: missing executable evidence")
        require([(case["keep"],case["samples"]) for case in result["cases"]] == CASES, "input coverage")
        for case in result["cases"]:
            validate_trace(case["result"], exe["index"], case["keep"], case["samples"])
            require(case["resumes"] == case["result"]["steps"], f"{name}: missing resumption")
        reference = programs[flags+"-first"]
        runtime = row["runtimeObjects"]
        if pair[1] in MAC:
            members = reference["runtimeObjects"]["compiled"]
            require(type(members) is int and members > 0 and
                    all(type(runtime[k]) is int and runtime[k] >= 0 for k in ("reused","compiled"))
                    and runtime["reused"] + runtime["compiled"] == members, f"{name}: bad runtime counts")
            if variant in ("reuse", "objects"):
                require(runtime["compiled"] == 0, f"{name}: repeated SDK compilation")
        else:
            require(runtime is None, f"{name}: unexpected macOS runtime")
        for k in ("image", "index"):
            require(exe[k] == reference["executable"][k], f"{name}: {k} drift")
        require(row["intermediates"] == reference["intermediates"], f"{name}: intermediate changed")
        require(row["inputs"] == build["commonInputs"], f"{name}: initial library not reproduced")
        require(row["logical"] == programs[flags[:2]+"H0-first"]["logical"],
                f"{name}: host LTO changed the logical program")
        require(result["cases"] == doc["results"][flags+"-first"]["cases"], f"{name}: behavior drift")
        if variant == "second":
            require(reference["directory"] != row["directory"], "the two directories must differ")
            diff = build["comparisons"][flags]
            require(diff["identical"] == (reference["executable"]["sha256"] == exe["sha256"])
                    and diff["identical"] == (diff["changedBytes"] == 0), "bad image comparison")
    retry = build["portable"]
    exe = retry["executable"]
    verify_index(exe["image"], exe["index"], pair[1], "L0H1", portable=True)
    require(exe["bytes"]>0 and exe["sha256"]==doc["portable"]["sha256"] and retry["linkSeconds"]>0
            and retry["minimal"] == (MINIMAL_INIT in build["runtime"]["libraries"]), "bad portable build")
    case, = doc["portable"]["cases"]
    require(case["want"] is True and case["samples"]==".75,.25" and case["resumes"]==10, "missing retry input")
    validate_retry(case["result"])
    return pair


def reconcile(paths, output):
    table, traces, logical, common = {}, {}, {}, {}
    source = None
    linker = None
    for path in paths:
        doc = read(path)
        dev, target = validate_route(doc)
        route = f"{dev}-to-{target}"
        require(route not in table, f"duplicate route {route}")
        build = doc["build"]
        selected = build.get("linker", "python")
        require(selected in ("python", "lean", "rust") and linker in (None, selected), "mixed or unknown host linkers")
        linker = selected
        source = source or build["identity"]
        require(source == build["identity"], "mixed source revisions")
        if dev in MAC:
            for mac in MAC:
                require("expected Lean" in build["negative"][mac+"-version"]
                        and "missing "+mac.split("-")[1]+" slice" in build["negative"][mac+"-slice"],
                        f"missing negative SDK evidence for {mac}")
        common_inputs = (build["commonInputs"],build["profile"])
        require(common.setdefault(dev, common_inputs) == common_inputs, f"{dev}: different link inputs")
        table[route] = dict(developer=build["system"], target=doc["system"], profile=build["profile"],
                            portable=build["portable"],
                            sdk=build["runtime"], tools=build["tools"], combinations={})
        require(traces.setdefault("retry",doc["portable"]["cases"]) == doc["portable"]["cases"],
                f"{route}: portable event drift")
        for flags in FLAGS:
            rows = [build["programs"][flags+"-"+k] for k in ("first", "second", "reuse")]
            key = flags+"-first"
            cases = doc["results"][key]["cases"]
            # Compare execution events across targets for the same
            # logical program. The exact oracle also checks both LTO settings.
            require(traces.setdefault(flags[:2],cases)==cases, f"{route}: event drift for {flags}")
            require(logical.setdefault(flags[:2],rows[0]["logical"]) == rows[0]["logical"],
                    f"{route}: logical digest drift for {flags}")
            table[route]["combinations"][flags] = dict(
                links=[dict(bytes=r["executable"]["bytes"], sha256=r["executable"]["sha256"],
                            seconds=r["linkSeconds"], runtimeObjects=r["runtimeObjects"]) for r in rows],
                intermediateCount=len(rows[0]["intermediates"]), image=rows[0]["executable"]["image"],
                index=rows[0]["executable"]["index"], comparison=build["comparisons"][flags])
    require(set(table) == {f"{a}-to-{b}" for a,b in ROUTES}, "missing host routes")
    result = dict(identity=source, linker=linker, routes=table, traces=traces, logical=logical,
                  cleanBuilds=2*len(FLAGS)*len(ROUTES), reuseLinks=(len(FLAGS)+1)*len(ROUTES))
    write(output,result)
    print("5 routes, 20 pairs, 40 clean builds, 25 host relinks and 5 portable relinks passed.")
    print("Every executable ran all four inputs continuously and one instruction at a time.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    b = sub.add_parser("build", help="build all target combinations on this developer machine")
    b.add_argument("--cross-sdk", type=Path, help="other Mac architecture's Lean SDK")
    b.add_argument("--linker", choices=("lean", "rust", "python"), default="lean",
                   help="host linker for every route (python is a legacy spelling of lean)")
    b.add_argument("--output", type=Path, required=True, help="new directory for transfer packages")
    r = sub.add_parser("run", help="run one trusted transfer package on its native target")
    r.add_argument("source", type=Path)
    r.add_argument("--output", type=Path, required=True)
    r.add_argument("--local-smoke", action="store_true", help="allow a non-isolated smoke test only")
    c = sub.add_parser("check", help="verify all five independent execution records offline")
    c.add_argument("results", type=Path, nargs="+")
    c.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.action == "build":
        from host_trials import build
        build(args.output, args.cross_sdk, linker=args.linker)
    elif args.action == "run":
        run_package(args.source, args.output, not args.local_smoke)
    else:
        reconcile(args.results, args.output)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError, RuntimeError, subprocess.SubprocessError) as error:
        sys.exit(f"check_hosts: {error}")
