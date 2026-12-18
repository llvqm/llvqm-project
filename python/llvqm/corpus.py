"""Mine adjacent gate templates and replay registered rewrites offline."""
import argparse
from collections import Counter
import json
from pathlib import Path
from .core import KERNEL, PASSES, Error, digest, invoke, load, replay, trace


def validate_rule(candidate):
    return json.loads(invoke([KERNEL, "--rule"], json.dumps(candidate)))


def mine(circuits):
    counts = Counter()
    for ir in circuits:
        for b in ir["blocks"]:
            for a, z in zip(b["ops"], b["ops"][1:]):
                if a["name"] in ("measure", "reset", "barrier") or z["name"] in ("measure", "reset", "barrier"):
                    continue
                wires = list(dict.fromkeys(a["wires"] + z["wires"]))
                key = tuple((op["name"], tuple(wires.index(i) for i in op["wires"])) for op in (a,z))
                counts[key] += 1
    for ((a, x), (b, y)), count in counts.most_common():
        registered = None
        if x == y and a == b:
            registered = {"x": "x", "cx": "cx", "ccx": "ccx", "rz": "merge-rz"}.get(a)
        yield dict(window=[[a, list(x)], [b, list(y)]], occurrences=count, registered=registered)


def rewrite(circuits, passes=PASSES):
    items = []
    for ir in circuits:
        new, rows = trace(ir, passes)
        items.append(dict(source=digest(ir), trace=rows, result=digest(new)))
    return dict(format="llvqm.corpus/1", items=items)


def replay_all(circuits, record):
    if record.get("format") != "llvqm.corpus/1":
        raise Error("unknown corpus format")
    final = []
    for ir, row in zip(circuits, record["items"], strict=True):
        if row["source"] != digest(ir):
            raise Error("corpus input mismatch")
        new = replay(ir, row["trace"])
        if row["result"] != digest(new):
            raise Error("corpus replay mismatch")
        final.append(new)
    return final


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=("mine", "rewrite", "replay", "validate-rule"))
    parser.add_argument("files", type=Path, nargs="+")
    parser.add_argument("--record", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.action == "validate-rule":
        result = [validate_rule(json.loads(f.read_text())) for f in args.files]
    else:
        corpus = [load(f) for f in args.files]
        if args.action == "mine":
            result = list(mine(corpus))
        elif args.action == "rewrite":
            result = rewrite(corpus)
        else:
            if args.record is None:
                parser.error("replay requires --record")
            result = replay_all(corpus, json.loads(args.record.read_text()))
    data = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(data)
    else:
        print(data, end="")


if __name__ == "__main__":
    main()
