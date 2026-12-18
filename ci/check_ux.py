#!/usr/bin/env python3
"""Shared fixtures, answer checks and paired UX release criteria."""
import argparse
import os
import json
from pathlib import Path
import statistics
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "python"))
import llvqm
from llvqm.core import block, flow, instruction as gate
from llvqm.qir import _DRIVER, llvm, llvm_run, parse, slots, verify_generated

TASKS = ("repair", "replay", "reduce")
PARTICIPANTS = 12
LIMIT_MS = 600_000
TRIALS = 128
PATHS = json.loads((ROOT / "tests/ux/paths.json").read_text())


def reduction_case():
    return flow(2, [block([gate("h", 1), gate("x", 1), gate("x", 0),
                           gate("z", 1), gate("measure", 0)], [0])], 1)


def prepare(directory):
    """Only a local, regenerated fixture receives the ORC batch driver."""
    directory.mkdir(parents=True, exist_ok=True)
    ir = llvqm.load(ROOT / "examples/adaptive.llq")
    original = llvqm.export(ir, "ll").decode()
    verify_generated(ir, original)
    broken = original.replace("label %b4,", "label %missing,", 1)
    if broken == original:
        raise ValueError("repair fixture lost its branch")
    (directory / "repair.ll").write_text(broken)
    (directory / "replay.ll").write_text(original)
    (directory / "reduce.ll").write_bytes(llvqm.export(reduction_case(), "ll"))
    (directory / "driver.ll").write_text(original + _DRIVER)
    rows = [f'{ir["qubits"]} {slots(ir)} {len(PATHS)}']
    for case in PATHS:
        draws = case["samples"]
        rows.append(f"{len(draws)} " + " ".join(map(str, draws)))
    (directory / "samples.txt").write_text("\n".join(rows) + "\n")
    return original


def replay_ok(rows):
    if len(rows) != len(PATHS):
        return False
    for row, case in zip(rows, PATHS, strict=True):
        if not isinstance(row, dict):
            return False
        wanted = dict(bits=[v == "1" for v in case["bits"]], draws=len(case["samples"]),
                      measurements=case["measurements"])
        # Python's == would also accept integers in place of booleans.
        if json.dumps({k: row.get(k) for k in wanted}) != json.dumps(wanted):
            return False
    return True


def circuit(path):
    text = path.read_text()
    llvm_run([llvm("llvm-as"), "-", "-o", os.devnull], text)
    return llvqm.kernel(parse(text))


def count(ir):
    return sum(len(b["ops"]) for b in ir["blocks"])


def same_fault(ir):
    """Synthetic fault: erase X on q0. Demand the original 1 -> 0 mismatch."""
    if ir["qubits"] != 2 or len(ir["blocks"]) != 1:
        return False
    b, = ir["blocks"]
    if b["output"] != [0] or not b["ops"] or b["ops"][-1] != gate("measure", 0):
        return False
    ops = [op for op in b["ops"] if op != gate("x", 0)]
    if len(ops) == len(b["ops"]):
        return False
    altered = dict(ir, blocks=[dict(b, ops=ops)])
    for graph, bit in ((ir, True), (altered, False)):
        shot = llvqm.run(graph, [.25])
        if (shot["bits"], shot["measurements"], shot["draws"]) != ([bit], [[0, bit]], 1):
            return False
    return True


def grade(task, path):
    if task == "replay":
        return replay_ok([json.loads(line) for line in path.read_text().splitlines()])
    candidate = circuit(path)
    if task == "repair":
        reference = llvqm.load(ROOT / "examples/adaptive.llq")
        return candidate == llvqm.kernel(parse(llvqm.export(reference, "ll").decode()))
    return same_fault(candidate) and (task == "interesting" or count(candidate) < count(reduction_case()))


def score(records):
    """One anonymous row per participant and task. Null means attempted but unfinished."""
    by_task = {name: {} for name in TASKS}
    for record in records:
        if not isinstance(record, dict) or set(record) != {"participant", "task", "llvm_ms", "llvqm_ms"}:
            raise ValueError("expected participant, task, llvm_ms and llvqm_ms")
        user, task = record["participant"], record["task"]
        if type(user) is not int or not 1 <= user <= PARTICIPANTS or task not in TASKS:
            raise ValueError("invalid participant or task")
        if user in by_task[task]:
            raise ValueError("duplicate observation")
        times = (record["llvm_ms"], record["llvqm_ms"])
        if any(t is not None and (type(t) is not int or not 0 < t <= LIMIT_MS) for t in times):
            raise ValueError("use elapsed milliseconds in range or null for an unfinished attempt")
        by_task[task][user] = times

    results = {}
    for task, observed in by_task.items():
        pairs = [t for t in observed.values() if None not in t]
        a, b = [sum(t[i] is not None for t in observed.values()) for i in (0, 1)]
        ref, new = [statistics.median(t[i] for t in pairs) if pairs else None for i in (0, 1)]
        results[task] = dict(observed=len(observed), paired=len(pairs),
                             llvm_completed=a, llvqm_completed=b,
                             llvm_unfinished=len(observed)-a, llvqm_unfinished=len(observed)-b,
                             llvm_median_ms=ref, llvqm_median_ms=new,
                             maintained=bool(pairs) and b >= a and new <= ref,
                             faster=bool(pairs) and new * 5 <= ref * 4)
    ready = all(t["observed"] == PARTICIPANTS and t["paired"] for t in results.values())
    passed = all(t["maintained"] for t in results.values()) and sum(t["faster"] for t in results.values()) >= 2
    return dict(verdict=("pass" if passed else "fail") if ready else "unverified", tasks=results)


def reserve_trial(counter):
    """Both reducers run serially and charge every candidate, including invalid IR."""
    with counter.open("a+b") as stream:
        stream.seek(0, 2)
        if stream.tell() >= TRIALS:
            return False
        stream.write(b".")
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["prepare", "score", "interesting", *TASKS])
    parser.add_argument("path", type=Path)
    parser.add_argument("--counter", type=Path, help="fresh per-run trial counter for interesting")
    args = parser.parse_args()
    if args.counter and args.action != "interesting":
        parser.error("--counter is only valid with interesting")
    if args.counter and not reserve_trial(args.counter):
        return 1
    if args.action == "prepare":
        prepare(args.path)
        return 0
    if args.action == "score":
        result = score(json.loads(args.path.read_text()))
        print(json.dumps(result, indent=2))
        return {"pass": 0, "fail": 1, "unverified": 3}[result["verdict"]]
    return 0 if grade(args.action, args.path) else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, LookupError, TypeError) as exc:
        print(f"check_ux: {exc}", file=sys.stderr)
        sys.exit(1)
