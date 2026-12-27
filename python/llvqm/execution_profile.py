"""Per-shot aggregate observations from the live LLVQM interpreter."""
from collections import Counter
from itertools import repeat
import random

from .artifacts import compare
from .control import ControlSession
from .core import Error, _draw_count, check, digest, kernel, load

SCHEMA = "llvqm.frequency/1"
STATES = {"returned": "completed", "failed": "failed", "running": "cutoff"}


def natural(value, field):
    if type(value) is not int or value < 0:
        raise Error(f"expected a nonnegative integer for {field}")
    return value


def _graph(ir):
    for i, block in enumerate(ir["blocks"]):
        if ir["format"] == "llvqm.ir/2":
            term = block["term"]
            op = term["op"]
            keys = {"br": ("zero", "one"), "jump": ("edge",)}.get(op, ())
            targets = tuple(term[k]["target"] for k in keys)
        else:
            op = {-1: "return", -2: "jump"}.get(block["test"], "br")
            targets = {"return": (), "jump": (block["one"],), "br": (block["zero"], block["one"])}[op]
        yield block.get("id", i), block["ops"], op, targets


def _start(ir):
    blocks, outcomes = [], []
    for label, ops, _, targets in _graph(ir):
        blocks.append(dict(block=label, visits=0))
        for i, op in enumerate(ops):
            if op.get("op", op.get("name")) == "measure":
                wire = op["wire"] if "wire" in op else op["wires"][0]
                outcomes.append(dict(block=label, instruction=i, kind="measure", wire=wire, zero=0, one=0))
        if len(targets) == 2:
            outcomes.append(dict(block=label, instruction=len(ops), kind="branch",
                                 zeroTarget=targets[0], oneTarget=targets[1], zero=0, one=0))
    return dict(shots=0, steps=0, blocks=blocks, outcomes=outcomes)


def _merge(group, result):
    """Take exactly one terminal (or final interrupted) snapshot per shot."""
    if "profile" not in result:
        raise Error("the interpreter did not provide counters. Rebuild LLVQM with lake build.")
    group["shots"] += 1
    group["steps"] += result["steps"]
    counts = result["profile"]
    visits = dict(counts["visits"])
    for row in group["blocks"]:
        row["visits"] += visits.pop(row["block"], 0)
    sites = {(r["block"], r["instruction"]): r for r in counts["outcomes"]}
    for site in group["outcomes"]:
        found = sites.pop((site["block"], site["instruction"]), None)
        if found:
            for key in ("zero", "one"):
                site[key] += found[key]
    if sites or visits:
        raise Error("execution counters disagree with the input graph")


def _check_group(ir, state, group):
    expected = _start(ir)
    for key in ("steps", "shots"):
        expected[key] = natural(group[key], key)
    visits = {}
    for row, other in zip(expected["blocks"], group["blocks"]):
        row["visits"] = visits[row["block"]] = natural(other["visits"], "visits")
    branches = {}
    for site, other in zip(expected["outcomes"], group["outcomes"]):
        for key in ("zero", "one"):
            site[key] = natural(other[key], "outcomes")
        label = site["block"]
        count = site["zero"] + site["one"]
        if count > visits[label] or (state == "completed" and count != visits[label]):
            raise Error(f"execution outcomes disagree with visits in block {label}")
        if site["kind"] == "branch":
            branches[label] = site["zero"], site["one"]
    compare(expected, group, "$.frequency." + state)
    if state != "completed":
        # Interrupted and failed shots can stop in a block before a site.
        return visits
    entry = ir.get("entry", len(visits)-1)
    incoming = Counter({entry: group["shots"]})
    edges = {}
    steps = returned = 0
    for label, ops, op, targets in _graph(ir):
        n = visits[label]
        steps += (len(ops) + 1) * n
        if op == "return":
            returned += n
        elif op == "fail" and n:
            raise Error(f"completed profile visits failure block {label}")
        edges[label] = []
        for target, count in zip(targets, branches.get(label, (n,))):
            incoming[target] += count
            if count:
                edges[label].append(target)
    if steps != group["steps"] or returned != group["shots"] or any(incoming[k] != n for k, n in visits.items()):
        raise Error("inconsistent completed execution profile: check visits, branches and step counts")
    # Conservation alone admits an unobserved cycle with arbitrary positive circulation.
    seen, pending = set(), [entry] if group["shots"] else []
    while pending:
        label = pending.pop()
        if label not in seen:
            seen.add(label)
            pending.extend(edges[label])
    if seen != {k for k, n in visits.items() if n}:
        raise Error("execution profile has visits disconnected from the entry")
    return visits


def _pairs(bindings):
    return sorted(list(b) for b in (bindings.items() if isinstance(bindings, dict) else bindings))


def validate(doc, ir, bindings, inputs=None):
    """Verify graph identity and every frequency, including zero-frequency sites."""
    if not isinstance(doc, dict) or doc.get("schema") != SCHEMA:
        raise Error(f"expected {SCHEMA} execution profile")
    if doc.get("ir") != digest(ir):
        raise Error("execution profile IR mismatch. Collect a profile for this checked input.")
    compare(_pairs(bindings), doc.get("bindings"), "$.frequency.bindings")
    if inputs is not None:
        compare(inputs, doc.get("inputs"), "$.frequency.inputs")
    if (set(doc) != {"schema", "origin", "ir", "bindings", "inputs", *STATES.values(), "sha256"}
            or doc["origin"] != "reference" or not isinstance(doc["inputs"], dict)):
        raise Error("incomplete or unknown execution profile fields")
    if doc["sha256"] != digest({k: v for k, v in doc.items() if k != "sha256"}):
        raise Error("execution profile checksum mismatch")
    try:
        totals = {key: _check_group(ir, key, doc[key]) for key in STATES.values()}
    except (TypeError, KeyError, IndexError) as exc:
        raise Error(f"invalid execution profile counts: {exc}") from exc
    return totals["completed"]


def collect(program, inputs=None, *, bindings=(), samples=None, shots=None, seed=None, max_steps=None,
            budgets=None, max_qubits=20, trace_limit=0):
    """Collect complete counters independently of the requested trace window.

    samples is an iterable of rows. budgets advances one shot by consecutive
    increments. A running shot at EOF is a cutoff, never a completed sample.
    """
    if not isinstance(program, dict):
        ir = load(program, verify_only=True)
    elif program.get("format") == "llvqm.ir/2":
        ir = check(program, "--llqir2")
    else:
        ir = kernel(program)
    inputs = {} if inputs is None else inputs
    bindings = _pairs(bindings)
    doc = dict(schema=SCHEMA, origin="reference", ir=digest(ir), bindings=bindings, inputs=inputs,
               **{state: _start(ir) for state in STATES.values()})
    if max_steps is not None:
        natural(max_steps, "max_steps")
    if samples is not None and (seed is not None or shots is not None):
        raise Error("supply sample rows or seed and shots")
    if shots is not None and not natural(shots, "shots"):
        raise Error("expected at least one shot")
    if budgets is not None and (max_steps is not None or shots not in (None, 1)):
        raise Error("a session advances one shot and supplies its own step counts")
    legacy = ir["format"] == "llvqm.ir/1"
    if samples is None:
        seed = 0 if seed is None else natural(seed, "seed")
        samples = repeat(None, shots or 1)
        if legacy:
            # Preserve the legacy draw sequence even when a cutoff requires a new process.
            rng, width = random.Random(seed), _draw_count(ir)
            samples = ([rng.random() for _ in range(width)] for _ in samples)
            seed = None
    rows = iter(samples)
    shot, row = 0, next(rows, None)
    if row is None and seed is None:
        raise Error("expected at least one sample row")
    while True:
        with ControlSession(ir, inputs, samples=row, seed=seed, shot=0 if legacy else shot, profile=True,
                            bindings=bindings, max_qubits=max_qubits, trace_limit=trace_limit) as session:
            while True:
                if budgets is not None:
                    result = session.advance(0)
                    for budget in budgets:
                        result = session.advance(budget)
                        if result["status"] != "running":
                            break
                else:
                    result = session.run() if max_steps is None else session.advance(max_steps)
                _merge(doc[STATES[result["status"]]], result)
                shot += 1
                try:
                    row = next(rows)
                except StopIteration:
                    doc["sha256"] = digest(doc)
                    validate(doc, ir, bindings, inputs)
                    return doc
                if budgets is not None:
                    raise Error("a session accepts one sample row")
                if result["status"] == "running":
                    break
                session.restart(samples=row)
