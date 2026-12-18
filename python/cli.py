#!/usr/bin/env python3
import argparse
import json
from pathlib import Path
import sys
from llvqm import load, run, export, trace, replay
from llvqm.core import PASSES, run_shots


def main():
    p = argparse.ArgumentParser(prog="llvqm", description="Compile, check and execute Lean quantum circuits.")
    p.add_argument("--version", action="version", version="llvqm 1.0.0")
    p.add_argument("command", choices="compile verify inspect opt run export replay check-isa".split())
    p.add_argument("input", type=str)
    p.add_argument("--from", dest="src")
    p.add_argument("--to", dest="dst")
    p.add_argument("-o", "--output")
    p.add_argument("--entry", help="Lean expression instead of the file's #run")
    p.add_argument("-I", "--include", action="append", default=[], help="directory of built Lean modules")
    p.add_argument("--bind", action="append", default=[], metavar="ANGLE=EXPR")
    p.add_argument("--passes", default=",".join(PASSES))
    p.add_argument("--trace", type=Path)
    target = p.add_mutually_exclusive_group()
    target.add_argument("--isa", type=Path)
    target.add_argument("--target", choices=["ibm-kingston-composer-v1"])
    p.add_argument("--qasm-version", choices=["3.0", "3.1"], default="3.0")
    p.add_argument("--consumer", choices=["standard", "ibm-composer-v1"])
    p.add_argument("--seed", type=int)
    p.add_argument("--samples", help="comma-separated reproducible samples for a single shot")
    p.add_argument("--shots", type=int, default=1)
    p.add_argument("--jit", action="store_true")
    p.add_argument("--json", action="store_true")
    p.add_argument("--max-qubits", type=int, default=20)
    a = p.parse_args()
    if a.command == "run":
        if a.shots < 1:
            p.error("--shots must be positive")
        if a.shots > 1 and a.samples is not None:
            p.error("--samples requires a single shot, use --seed with --shots instead")
    bindings = [x.split("=", 1) for x in a.bind]
    if any(len(b) != 2 for b in bindings):
        p.error("expected --bind NAME=ANGLE")
    if a.command == "check-isa" or (a.command == "verify" and (a.isa or a.target)):
        from llvqm.physical import check_input
        if not (a.isa or a.target):
            p.error("provide --isa or --target")
        isa = json.loads(a.isa.read_text()) if a.isa else a.target
        if a.isa and not isinstance(isa, dict):
            p.error("--isa requires a JSON object")
        fmt = a.src
        if a.command == "check-isa" and a.input == "-" and (a.target or "llvqm_isa" in isa):
            fmt = fmt or "qasm"
        result = check_input(a.input, isa, a.entry, fmt, a.include)
        print(json.dumps(result))
        return result["status"]
    ir = load(a.input, a.entry, a.src, a.include)
    if a.command == "verify":
        return 0
    if a.command == "run":
        options = dict(bindings=bindings, seed=a.seed, jit=a.jit, max_qubits=a.max_qubits)
        if a.shots == 1:
            samples = list(map(float, a.samples.split(","))) if a.samples is not None else None
            results = [run(ir, samples, **options)]
        else:
            results = run_shots(ir, a.shots, **options)
        rows = []
        for result in results:
            rows.append(json.dumps(result) if a.json else "".join("1" if b else "0" for b in result["bits"]))
        data = ("\n".join(rows) + "\n").encode()
    elif a.command == "inspect":
        from llvqm.metrics import metrics
        data = (json.dumps(metrics(ir), indent=2) + "\n").encode()
    else:
        if a.command == "opt":
            ir, history = trace(ir, a.passes.split(","))
            if a.trace:
                a.trace.write_text(json.dumps(history, indent=2) + "\n")
        if a.command == "replay":
            if not a.trace:
                p.error("replay requires --trace")
            ir = replay(ir, json.loads(a.trace.read_text()))
        fmt = a.dst or (Path(a.output).suffix[1:] if a.output else None) or "llqir"
        data = export(ir, fmt, bindings, target=a.target, version=a.qasm_version, consumer=a.consumer)
    if a.output and a.output != "-":
        Path(a.output).write_bytes(data)
    else:
        sys.stdout.buffer.write(data)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, ImportError, OSError, LookupError, RuntimeError, TypeError) as e:
        print(f"llvqm: {e}", file=sys.stderr)
        sys.exit(1)
