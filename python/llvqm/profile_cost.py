"""Snapshot-based placement estimates, separate from device eligibility checks."""
from collections import Counter
from dataclasses import dataclass, replace
from fractions import Fraction
from pathlib import Path
import re

from . import execution_profile as frequency
from .artifacts import compare, strict_json
from .core import Error, conflicts, digest
from .profiles import profile

SCHEMA = "llvqm.placement-cost/1"
CALIBRATION = "llvqm.calibration/1"
NOISE = "llvqm.noise/1"
FORMULA = "sum(multiplicity * calibration * factor * completed block visits) / completed shots"


def add_options(parser):
    parser.add_argument("--calibration", type=Path, help="physical operation weights for one device")
    parser.add_argument("--noise-model", type=Path, help="versioned operation cost model")
    parser.add_argument("--profile-use", "-fprofile-use", type=Path, help="counts from llvqm profile")
    parser.add_argument("--prefer-estimated", action="store_true",
                        help="rank checked candidates by the estimate, then by the normal objective")


@dataclass(frozen=True)
class Inputs:
    calibration: Path
    noise_model: Path
    profile_use: Path
    prefer_estimated: bool = False
    source: dict | None = None
    bindings: tuple = ()

    def bind(self, ir, bindings):
        """The driver has already bound and simplified the gate lists before search."""
        return replace(self, source=ir, bindings=tuple(frequency._pairs(bindings)))

    @property
    def paths(self):
        return self.calibration, self.noise_model, self.profile_use


def options(args):
    paths = {key: getattr(args, key, None) for key in ("calibration", "noise_model", "profile_use")}
    prefer = getattr(args, "prefer_estimated", False)
    if not prefer and not any(paths.values()):
        return None
    missing = ["--" + key.replace("_", "-") for key, path in paths.items() if path is None]
    if missing:
        raise Error("placement estimates require " + ", ".join(missing))
    return Inputs(**paths, prefer_estimated=prefer)


def _read(path):
    try:
        return strict_json(Path(path).read_bytes())
    except (OSError, Error) as exc:
        raise Error(f"cannot read placement input {path}: {exc}") from exc


def _snapshot(cost):
    return dict(calibration=_read(cost.calibration), noise=_read(cost.noise_model),
                frequency=_read(cost.profile_use), preferEstimated=cost.prefer_estimated)


def _number(value, label):
    # Exact decimal strings avoid binary rounding on ties.
    if ((type(value) is int and value >= 0)
            or (isinstance(value, str) and re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", value))):
        return Fraction(value)
    raise Error(f"{label}: expected a nonnegative integer or exact decimal string")


def _device_record(doc, data, schema, fields):
    if not isinstance(doc, dict) or doc.get("schema") != schema:
        raise Error(f"expected {schema}")
    if (doc.get("device"), doc.get("revision")) != (data["device"], data["revision"]):
        raise Error(f"{schema}: expected {data['device']} revision {data['revision']}")
    if (set(doc) != {"schema", "device", "revision", "id", *fields}
            or not isinstance(doc["id"], str) or not doc["id"].strip()):
        raise Error(f"{schema}: provide a nonempty id and exactly {', '.join(fields)}")


def _weights(data, calibration, noise):
    _device_record(calibration, data, CALIBRATION, ("origin", "operations"))
    if calibration["origin"] not in ("synthetic", "measured"):
        raise Error("expected calibration origin synthetic or measured")
    _device_record(noise, data, NOISE, ("factors",))
    if not isinstance(calibration["operations"], list) or not isinstance(noise["factors"], dict):
        raise Error("expected a calibration operation list and a noise model factor table")
    # Forte performs terminal readout outside the native pulse list.
    arity = {"measure": 1, **{k: v[0] for k, v in data["instructions"].items() if v[0]}}
    factors = {}
    for name, factor in noise["factors"].items():
        if name not in arity:
            raise Error(f"unknown {data['device']} operation {name!r} in noise model")
        factors[name] = _number(factor, f"noise factor for {name}")
    edges = None if data["coupling"] == "all-to-all" else set(map(tuple, data["coupling"]))
    weights = {}
    for row in calibration["operations"]:
        if not isinstance(row, dict) or set(row) != {"name", "wires", "weight"}:
            raise Error("calibration operations require name, wires and weight")
        name, wires = row["name"], row["wires"]
        if (not isinstance(name, str) or not isinstance(wires, list) or len(wires) != arity.get(name)
                or any(type(i) is not int or not 0 <= i < data["qubits"] for i in wires)
                or len(wires) != len(set(wires))
                or len(wires) == 2 and edges is not None and tuple(wires) not in edges):
            raise Error(f"invalid {data['device']} calibration address: {name} {wires}")
        key = (name, tuple(wires))
        if key in weights:
            raise Error(f"duplicate calibration for {name} {wires}")
        weights[key] = _number(row["weight"], f"calibration for {name} {wires}")
    return weights, factors


def _operations(program, labels):
    """Count native calls per original block, including routing and phase corrections."""
    counts = Counter()
    blocks = program["flow"]["blocks"]
    if labels is None:
        labels = range(len(blocks))
    if len(blocks) != len(labels):
        raise Error("placement profile needs one source label per physical block")
    seen = set()
    for label, block in zip(labels, blocks, strict=True):
        native = [op for op in block["ops"] if op["name"] != "barrier"]
        if not native:
            continue
        if label is None:
            raise Error("physical operation without a profile block")
        if label in seen:
            raise Error(f"profile cannot distinguish physical copies of block {label}. "
                        "Omit placement estimates or split the source block.")
        seen.add(label)
        counts.update((label, op["name"], tuple(op["wires"])) for op in native)
    return [dict(block=b, name=name, wires=list(wires), count=n)
            for (b, name, wires), n in sorted(counts.items())]


def _estimate(operations, weights, factors, visits, shots):
    terms, total = [], Fraction(0)
    for op in operations:
        name, wires = op["name"], tuple(op["wires"])
        label = frequency.natural(op["block"], "block")
        if label not in visits:
            raise Error(f"missing execution frequency for block {label}")
        if (name, wires) not in weights:
            raise Error(f"missing calibration for {name} on physical wires {list(wires)}, block {label}")
        if name not in factors:
            raise Error(f"missing noise factor for {name}, block {label}")
        weight, factor = weights[name, wires], factors[name]
        n = frequency.natural(op["count"], "operation count")
        value = n * weight * factor * visits[label] / shots
        total += value
        terms.append(dict(**op, visits=visits[label], weight=str(weight), factor=str(factor),
                          contribution=str(value)))
    try:
        shown = float(total)
    except OverflowError as exc:
        raise Error("estimated cost exceeds the numeric reporting range") from exc
    return total, dict(estimatedCost=shown, exact=str(total), terms=terms)


def _calculate(facts):
    """Rank only eligible rows. No trace, random draws or filesystem paths are needed."""
    from .search import rank, ranking_order, structural_reason
    data = profile(facts["device"])
    compare(digest(data), facts["profileHash"], "$.cost.profileHash")
    model = facts["model"]
    prefer = model["preferEstimated"]
    if type(prefer) is not bool:
        raise Error("expected a Boolean placement priority")
    counts = model["frequency"]
    visits = frequency.validate(counts, facts["source"], facts["bindings"], facts["inputs"])
    shots = {key: counts[key]["shots"] for key in frequency.STATES.values()}
    if not shots["completed"]:
        raise Error("no completed shots for placement estimates. Increase --max-steps or check failed shots.")
    weights, factors = _weights(data, model["calibration"], model["noise"])
    rows = facts["candidates"]
    if facts["mode"] == "analysis":
        ranked = rows  # Explicit static assignments of the same logical gates.
    elif facts["mode"] == "device":
        ranked = rank(rows, facts["objective"], global_phase=facts["globalPhase"])
    else:
        raise Error("unknown placement estimate mode")
    if not ranked:
        raise Error("no eligible placement candidates")
    totals, scores = {}, {}
    for row in ranked:
        key = row["id"]
        totals[key], scores[str(key)] = _estimate(row["operations"], weights, factors, visits, shots["completed"])
    original = [r["id"] for r in ranked]
    estimated = sorted(original, key=totals.get)
    selected = (estimated if prefer else original)[0]
    leader = estimated[0]
    for row in ranked:
        key = row["id"]
        if facts["mode"] == "device":
            structural = structural_reason(row, ranked[0], ranking_order(facts["objective"]))
        else:
            structural = "First assignment" if row is ranked[0] else "Same operations, later assignment"
        if key == leader:
            comparison = "Lowest estimated cost, breaking ties by the structural order"
        elif totals[key] == totals[leader]:
            comparison = "Equal estimated cost, later in the structural order"
        else:
            comparison = f"Estimated cost {totals[key]} exceeds selected {totals[leader]}"
        scores[str(key)].update(structuralReason=structural, estimatedReason=comparison,
                                reason=comparison if prefer else structural)
    unobserved = [dict(block=site["block"], arm=arm, target=site[arm + "Target"])
                  for site in counts["completed"]["outcomes"] if site["kind"] == "branch"
                  for arm in ("zero", "one") if site[arm] == 0]
    result = dict(schema=SCHEMA, facts=facts, hashes={k: digest(v) for k, v in model.items()},
                  calibrationOrigin=model["calibration"]["origin"],
                  kind="estimate", formula=FORMULA, shots=shots, unobserved=unobserved, scores=scores,
                  structuralOrder=original, estimatedOrder=estimated,
                  priority="estimated" if prefer else "structural", selected=selected,
                  reason=scores[str(selected)]["reason"])
    return dict(result, sha256=digest(result))


def _comparison(model, ir, bindings, data, report, ordered, programs, labels, inputs):
    fields = ("id", "status", "verdict", "checks", "theorem", "ancillas", "metrics", "plan")
    rows = [{k: row[k] for k in fields if k in row} for row in report["candidates"]]
    for row in ordered:
        key = row["id"]
        program = programs[key]
        target = digest(program)
        compare(target, row["evidence"]["fields"]["target"], f"$.candidates[{key}].target")
        rows[key].update(target=target, operations=_operations(program, labels))
    facts = dict(mode="device", source=ir, bindings=frequency._pairs(bindings), inputs=inputs,
                 device=data["device"], profileHash=digest(data), model=model, candidates=rows,
                 objective=report["objective"], globalPhase=report["globalPhase"])
    result = _calculate(facts)
    compare([r["id"] for r in ordered], result["structuralOrder"], "$.cost.structuralOrder")
    index = {row["id"]: row for row in ordered}
    if model["preferEstimated"]:
        ordered = [index[key] for key in result["estimatedOrder"]]
    return ordered, result


def order(cost, ir, bindings, data, report, ordered, programs, labels=None, inputs=None):
    """Apply a preference only after complete physical verification and readback."""
    if cost.source is not None:
        ir, bindings = cost.source, cost.bindings
    ranked, report["cost"] = _comparison(_snapshot(cost), ir, bindings, data, report, ordered, programs,
                                         labels, inputs)
    return ranked


def recheck(report, ir, bindings, data, ordered, programs, labels=None, inputs=None):
    """Recompute costs using independently reconstructed programs and pinned inputs."""
    if "cost" not in report:
        return ordered
    saved = report["cost"]
    try:
        ranked, costs = _comparison(saved["facts"]["model"], ir, bindings, data, report, ordered,
                                     programs, labels, inputs)
        compare(costs, saved, "$.cost")
        for row in ranked:
            expected = costs["scores"][str(row["id"])]["reason"]
            compare(expected, row.get("reason"), f"$.cost.candidates[{row['id']}].reason")
        return ranked
    except (KeyError, IndexError, TypeError, AttributeError) as exc:
        raise Error(f"invalid device cost record: {exc}") from exc


def replay(record):
    """Replay the ranking only. verify-build additionally reconstructs physical programs."""
    try:
        if "devices" in record:
            choices = [v["search"]["cost"] for v in record["devices"].values() if "cost" in v.get("search", {})]
            if len(choices) != 1:
                raise Error("expected exactly one placement cost record")
            record = choices[0]
        elif "search" in record:
            record = record["search"]["cost"]
        elif "cost" in record and "schema" not in record:
            record = record["cost"]
        if record["schema"] != SCHEMA:
            raise Error(f"expected {SCHEMA}")
        compare(digest({k: v for k, v in record.items() if k != "sha256"}), record["sha256"], "$.cost.sha256")
        result = _calculate(record["facts"])
        compare(result, record, "$.cost")
        return result
    except (KeyError, IndexError, TypeError, AttributeError) as exc:
        raise Error(f"invalid placement cost record: {exc}") from exc


def analyze(ir, placements, cost, *, bindings=(), inputs=None):
    """Compare proposed assignments for native operations without device emission.

    A cycle does not have a finite worst path. Each assignment preserves the
    original operation list, so the user's order breaks structural ties.
    """
    if not isinstance(placements, list) or not placements:
        raise Error("expected a nonempty JSON array of placements")
    model = _snapshot(cost)
    calibration = model["calibration"]
    if not isinstance(calibration, dict):
        raise Error(f"expected {CALIBRATION}")
    data = profile(calibration.get("device"))
    rows = []
    for i, placement in enumerate(placements):
        if (not isinstance(placement, list) or len(placement) != ir["qubits"]
                or any(type(q) is not int or not 0 <= q < data["qubits"] for q in placement)
                or len(set(placement)) != len(placement)):
            raise Error(f"invalid physical placement #{i}, assign one distinct physical wire per qubit")
        labels, blocks = [], []
        for label, ops, _, _ in frequency._graph(ir):
            physical = []
            for op in ops:
                kind = op.get("op", op.get("name"))
                if "op" in op and kind not in ("gate", "measure", "reset"):
                    continue
                name = op.get("name", kind)
                wires = [op["wire"]] if "wire" in op else op["wires"]
                physical.append(dict(name=name, wires=[placement[q] for q in wires]))
            labels.append(label)
            blocks.append(dict(ops=physical))
        rows.append(dict(id=i, placement=placement, operations=_operations(dict(flow=dict(blocks=blocks)), labels)))
    return _calculate(dict(mode="analysis", source=ir, bindings=frequency._pairs(bindings), inputs=inputs,
                           device=data["device"], profileHash=digest(data), model=model, candidates=rows,
                           objective="same native operations in input order"))


def command(argv):
    import argparse
    import json
    import sys
    import tempfile
    from .archive import library_paths
    from .core import load

    def samples(text):
        numbers = list(map(float, text.split(","))) if text else []
        if any(not 0 <= x < 1 for x in numbers):
            raise argparse.ArgumentTypeError("expected samples in [0,1)")
        return numbers

    def binding(text):
        name, _, angle = text.partition("=")
        if not name.strip() or not angle.strip() or "=" in angle:
            raise argparse.ArgumentTypeError("expected NAME=ANGLE")
        return [name, angle]

    parser = argparse.ArgumentParser(prog="llvqm profile", allow_abbrev=False,
                                     description="Count block visits and outcomes or replay placement estimates.")
    parser.add_argument("input", nargs="?", help="LLVQM program to sample or analyze")
    parser.add_argument("--replay", type=Path, help="repeat a recorded cost comparison without executing the program")
    parser.add_argument("-o", "--output", type=Path, help="save JSON (default stdout)")
    parser.add_argument("--entry")
    parser.add_argument("--from", dest="fmt")
    parser.add_argument("-I", "--include", action="append", default=[])
    parser.add_argument("-L", dest="library_dirs", type=Path, action="append", default=[])
    parser.add_argument("-l", dest="libraries", action="append", default=[])
    parser.add_argument("--bind", type=binding, action="append", default=[])
    parser.add_argument("--inputs", help="version 2 runtime inputs as JSON")
    parser.add_argument("--samples", type=samples, action="append", help="comma-separated draws for one shot (repeatable)")
    parser.add_argument("--shots", type=int)
    parser.add_argument("--seed", type=int, help="default 0")
    parser.add_argument("--max-qubits", type=int)
    parser.add_argument("--max-steps", type=int, help="per-shot step budget")
    parser.add_argument("--session", action="store_true", help="read step increments for one shot from stdin")
    parser.add_argument("--placements", help="compare a JSON array of wire assignments without emitting a device file")
    add_options(parser)
    args = parser.parse_args(argv)
    cost = options(args)
    protected = [Path(v).resolve() for v in (args.input, args.replay) if v]
    if cost:
        protected.extend(path.resolve() for path in cost.paths)
    if args.output and conflicts(args.output, protected):
        parser.error("cannot overwrite a profile input")
    execution = (args.session or args.samples is not None or args.shots is not None
                 or args.seed is not None or args.max_steps is not None or args.max_qubits is not None)
    if args.replay:
        if (execution or args.input or args.placements or cost or args.inputs is not None or args.entry
                or args.bind or args.fmt or args.include or args.library_dirs or args.libraries):
            parser.error("--replay accepts only the saved comparison and -o")
        result = replay(_read(args.replay))
    else:
        if not args.input:
            parser.error("expected a source file or --replay FILE")
        if bool(cost) != (args.placements is not None):
            parser.error("--placements requires --calibration, --noise-model and --profile-use together")
        if cost and execution:
            parser.error("--placements uses the saved execution frequencies")
        if args.session and args.input == "-":
            parser.error("--session reads step counts from stdin and needs a named program")
        inputs = strict_json(args.inputs.encode()) if args.inputs is not None else None
        if args.inputs is not None and not isinstance(inputs, dict):
            parser.error("--inputs requires a JSON object")
        with library_paths(args) as paths:
            ir = load(args.input, args.entry, args.fmt, paths, verify_only=True)
        if cost:
            result = analyze(ir, strict_json(args.placements.encode()), cost, bindings=args.bind, inputs=inputs)
        else:
            result = frequency.collect(ir, inputs, bindings=args.bind, samples=args.samples, shots=args.shots,
                                       seed=args.seed, max_qubits=20 if args.max_qubits is None else args.max_qubits,
                                       max_steps=args.max_steps, budgets=map(int, sys.stdin) if args.session else None)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, indent=2) + "\n"
    if args.output and str(args.output) != "-":
        with tempfile.TemporaryDirectory(dir=args.output.parent) as directory:
            tmp = Path(directory)/"profile.json"
            tmp.write_text(payload, encoding="utf-8")
            tmp.replace(args.output)
    else:
        sys.stdout.write(payload)
    return 0
