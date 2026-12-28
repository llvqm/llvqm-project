"""Seeded proposals, exact kernel reconstruction, per-file verification and ranking."""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations
import random

from . import h2, ionq, kingston
from .artifacts import AngleLimit, Verified, compare
from .core import Error, LocalLimit, ToolUnavailable, VERSION, default_passes, digest, kernel, replay, trace
from .metrics import TUNINGS, device_metrics
from .native import THEOREM, contract, lower, residual_scalar, theorem_for
from .profiles import UnknownCapability, profile, require
from .result import Diagnostic
from .routing import RouteError, graph as topology, refine_layout

OBJECTIVES = {
    **TUNINGS,
    "two-qubit": ("path_two_qubit_max", "path_depth_bound"),
    "depth": ("path_depth_bound", "path_two_qubit_max"),
    "total": ("two_qubit", "path_two_qubit_max", "path_depth_bound"),
}
CODECS = {"kingston": kingston.CODEC, "forte": ionq.CODEC, "h2": h2.CODEC}
UNITS = {"kingston": "physical OpenQASM gates", "forte": "native IonQ pulses",
         "h2": "H2 QIR calls before vendor optimization"}
DEFAULT_BUDGET = 6
MAX_BUDGET = 64


def options(objective, budget, seed):
    if not isinstance(objective, str) or objective not in OBJECTIVES:
        raise Error(f"unknown optimization objective {objective!r}")
    if type(budget) is not int or not 1 <= budget <= MAX_BUDGET:
        raise Error(f"search budget must be between 1 and {MAX_BUDGET}")
    if type(seed) is not int or seed < 0:
        raise Error("expected a nonnegative integer seed")


def ranking_order(objective, *, legacy=False):
    fields = OBJECTIVES[objective]
    return ["ancillas", *fields, "id"] if legacy else [*fields, "ancillas", "id"]


def _score(row, order):
    return tuple(row[k] if k in ("ancillas", "id") else row["metrics"][k] for k in order)


def rank(rows, objective="two-qubit", *, global_phase="exact", legacy=False):
    """Compare checked costs first. Prefer fewer phase wires on a tie."""
    order = ranking_order(objective, legacy=legacy)
    theorem = theorem_for(global_phase)

    def eligible(r):
        return (type(r.get("status")) is int and r["status"] == 0 and r.get("verdict") == "checked"
                and r.get("theorem") == theorem
                and type(r.get("ancillas")) is int and r["ancillas"] in (0, 1)
                and all(r.get("checks", {}).get(k) == "checked"
                        for k in ("proof", "constraints", "readback", "isa"))
                and all(v == "checked" for v in r["checks"].values()))

    return sorted((r for r in rows if eligible(r)), key=lambda r: _score(r, order))


def structural_reason(row, winner, order):
    if row is winner:
        return "Best checked candidate under " + ", ".join(order)
    keys = order[:-1]
    scores = zip(keys, _score(row, keys), _score(winner, keys), strict=True)
    return next((f"{k} {a} exceeds selected {b}" for k, a, b in scores if a != b),
                "Equal objective, later proposal")


def _embedding(neighbors, links, tie, *, limit=100_000):
    """Try to realize every interaction on an edge, with a bounded backtrack."""
    n = len(neighbors)
    if not any(neighbors) or max(map(len, neighbors)) > max(map(len, links)):
        return None
    # Place a chain from a tip. For a branching graph start at a high-degree
    # vertex, then choose the most constrained unassigned neighbor.
    todo = set(range(n))
    order = []
    while todo:
        if not order and max(map(len, neighbors)) <= 2:
            q = min(todo, key=lambda i: (len(neighbors[i]) != 1, i))
        else:
            q = max(todo, key=lambda i: (len(neighbors[i].keys() - todo), len(neighbors[i]), -i))
        order.append((q, neighbors[q].keys() - todo))
        todo.remove(q)
    labels = [None] * n
    taken = set()
    remaining = max(limit, 32*n)

    def place(depth, frontier):
        nonlocal remaining
        if depth == n:
            return True
        q, placed = order[depth]
        choices = frontier if taken else set(range(len(links)))
        for i in placed:
            choices = choices & links[labels[i]]
        need = len(neighbors[q]) - len(placed)
        for addr in sorted(choices, key=lambda x: tie[x]):
            if remaining == 0:
                return False
            remaining -= 1
            if len(links[addr] - taken) < need:
                continue
            labels[q] = addr
            taken.add(addr)
            if place(depth + 1, (frontier | links[addr]) - taken):
                return True
            taken.remove(addr)
        return False

    return labels if place(0, set()) else None


def _interaction_graph(ir, data):
    if data["coupling"] == "all-to-all":
        return None
    n = ir["qubits"]
    weights = Counter()
    for b in ir["blocks"]:
        for op in b["ops"]:
            if op["name"] != "barrier":
                weights.update(combinations(sorted(op["wires"]), 2))
    links = [set() for _ in range(data["qubits"])]
    for a, b in data["coupling"]:
        links[a].add(b)
    neighbors = [Counter() for _ in range(n)]
    for (a, b), w in weights.items():
        neighbors[a][b] = neighbors[b][a] = w
    return neighbors, links


def _layout(ir, data, rng=None, *, graph=None, rules=None):
    """Try a direct embedding, then favor the heaviest logical interactions."""
    n = ir["qubits"]
    if data["coupling"] == "all-to-all":
        return list(reversed(range(n))) if rng is None else rng.sample(range(n), n)
    neighbors, links = graph or _interaction_graph(ir, data)
    tie = list(range(data["qubits"]))
    if rng is not None:
        rng.shuffle(tie)
    # Spend the larger budget once on the deterministic placement. Preserve
    # the old proposal sequence for replay and bound the cost of seeded retries.
    extended = rng is None and (rules is None or rules >= 4)
    embedded = _embedding(neighbors, links, tie, limit=100_000 if extended else 2048)
    if embedded is not None:
        return embedded
    priority = [sum(row.values()) for row in neighbors]
    remaining = set(range(n))
    assigned, taken = {}, set()
    frontier, active = set(), Counter()
    while remaining:
        q = max(remaining, key=lambda i: (active[i], priority[i], -i))

        def affinity(x):
            weight = sum(w for other, w in neighbors[q].items() if assigned.get(other) in links[x])
            return weight, len(links[x]-taken), -tie[x]

        addr = max(frontier or set(range(data["qubits"]))-taken, key=affinity)
        assigned[q] = addr
        taken.add(addr)
        remaining.remove(q)
        frontier.update(links[addr])
        frontier.difference_update(taken)
        active.update(neighbors[q])
    return [assigned[q] for q in range(n)]


class EmptyForteRequest(Error):
    """The physical register cannot be empty, even for a valid source family."""


def check_capacity(ir, data):
    if data.get("device") == "forte" and ir["qubits"] == 0:
        raise EmptyForteRequest("Forte requires a positive physical register width, got zero qubits")
    if ir["qubits"] > data["qubits"]:
        raise Error(f"{ir['qubits']} data qubits exceed {data['backend']} capacity {data['qubits']}")


def _layouts(ir, data, budget, seed, *, lookahead=True, omit=(), rules=None, physical_only=False,
             calibrated=False):
    """A stable prefix includes the baseline and varies all four decision types."""
    check_capacity(ir, data)
    rng = random.Random(seed)
    first = list(range(ir["qubits"]))
    if physical_only and data["coupling"] == "all-to-all":
        # Renaming the wires cannot change any structural cost here and
        # there are no routing moves. Keep readout stable and try both
        # verified native decompositions on the original placement.
        for alternate in (False, True)[:budget]:
            yield dict(placement=first, passes=[], alternate=alternate, retain=False, reverse=False)
        if calibrated and first and budget > 2:
            # Structural cost ignores wire identity on a complete coupling graph.
            # A per-wire calibration makes another placement worth comparing.
            other = first[::-1] if len(first) > 1 else [1]
            for alternate in (False, True)[:budget-2]:
                yield dict(placement=other, passes=[], alternate=alternate, retain=False, reverse=False)
        return
    graph = _interaction_graph(ir, data)
    layout = _layout(ir, data, graph=graph, rules=rules)
    # A driver input has already gone through the requested -O level.
    # No search candidate may silently enable another logical pass.
    passes = [] if physical_only else default_passes(ir, omit=omit, check_original=True)
    rz = ["merge-rz"] if "merge-rz" in passes else []
    orders = [passes, rz + passes, passes + [p for p in passes if p != "merge-rz"], []]
    seen = set()

    def attempts():
        yield first, 0, False, False, False
        if lookahead:
            refined = refine_layout(ir, topology(data), layout, random.Random(seed), rules)
            if refined is not None:
                yield refined, 0, True, True, False
        yield layout, 0, True, False, False
        if physical_only:
            yield layout, 0, False, False, False
        yield layout, 1, False, True, False
        yield _layout(ir, data, rng, graph=graph), 0, True, True, True
        yield layout, 2, False, True, True
        for _ in range(budget*8):
            labels = _layout(ir, data, rng, graph=graph)
            yield (labels, rng.randrange(len(orders)), bool(rng.getrandbits(1)),
                   bool(rng.getrandbits(1)), bool(rng.getrandbits(1)))

    for labels, order, alternate, retain, reverse in attempts():
        plan = dict(placement=labels, passes=orders[order], alternate=alternate,
                    retain=retain, reverse=reverse)
        if lookahead and retain and data["coupling"] != "all-to-all":
            plan["lookahead"] = True
        key = digest(plan)
        if key in seen:
            continue
        seen.add(key)
        yield plan
        if len(seen) == budget:
            return


def _optional_wire(ir, data, passes, bindings, rules=None):
    """Return "optional" when a clean wire can carry a phase of the separate
    templates, "merged" when only joined pulses leave a phase, otherwise None."""
    try:
        preview = kernel(ir, "phasePlan", passes=passes, bindings=bindings, device=data["device"],
                         capacity=data["qubits"], initialZero=data["initial_zero"],
                         **({} if rules is None else {"rules": rules}))
        return "optional" if preview["optionalWire"] else "merged" if preview["mergedWire"] else None
    except Error:
        # The regular trial reports invalid bindings or expansion failures.
        return None


def proposals(ir, data, budget, seed, *, bindings=(), global_phase="exact", legacy=False,
              lookahead=True, omit=(), rules=None, physical_only=False, calibrated=False):
    """Count both exact phase strategies against the same proposal budget.

    The preview is independent of synthesis and its limits. Only Kingston
    inserts routing swaps, which have zero phase debt there. The kernel
    rechecks the allocation on the actual routed program in every trial.
    """
    plans = _layouts(ir, data, budget, seed, lookahead=lookahead and not legacy, omit=omit,
                     rules=rules, physical_only=physical_only, calibrated=calibrated)
    if legacy:
        yield from plans
        return
    eligible = global_phase == "exact" and data["initial_zero"] and ir["qubits"] < data["qubits"]
    kinds = {}

    def kind(plan):
        order = tuple(plan["passes"])
        if eligible and order not in kinds:
            kinds[order] = _optional_wire(ir, data, order, bindings, rules)
        return kinds.get(order)

    remaining = budget
    for i, plan in enumerate(plans):
        # Joined pulses use the wire only when that lowers the cost, so a pair of
        # proposals would take the place of another layout.
        merged = i > 0 and kind(plan) == "merged"
        yield dict(plan, phaseSpare=merged)
        remaining -= 1
        if not remaining:
            return
        if kind(plan) == "optional":
            yield dict(plan, phaseSpare=True)
            remaining -= 1
            if not remaining:
                return


def not_tried(ir, data, plans, budget, *, bindings=(), global_phase="exact", rules=None):
    """Name an eligible clean-spare variant that the budget excluded.

    This is only the bounded preview of the allocation. The variant was not
    routed, checked or compared, so nothing is said about its cost.
    """
    if (global_phase != "exact" or not data["initial_zero"] or ir["qubits"] >= data["qubits"]
            or len(plans) < budget or budget == MAX_BUDGET or any(p["phaseSpare"] for p in plans)):
        return []
    # An earlier proposal with the same passes already had an ineligible preview.
    order = plans[-1]["passes"]
    if any(p["passes"] == order for p in plans[:-1]):
        return []
    kind = _optional_wire(ir, data, order, bindings, rules)
    if kind is None or (kind == "merged" and rules is not None and rules < 4):
        return []
    return [dict(variant="phaseSpare", reason="budget", budget=budget+1)]


def diagnostic(exc, stage):
    """Preserve a definite location if the backend supplied one."""
    if isinstance(exc, EmptyForteRequest):
        return Diagnostic("request", str(exc), "Request at least one qubit or use the local simulator.",
                          "error").json()
    if isinstance(exc, RouteError):
        tips = {"branch": "Use Kingston or H2 for control flow or remove feedback.",
                "mid-measure": "Move readout to the end only if this preserves the circuit, or use H2.",
                "repeat": "Measure each Forte data wire once or use H2.",
                "conditional-op": "Use H2 for measurement or reset inside a conditional.",
                "nested": "Use H2 for nested control or simplify the condition."}
        issue = Diagnostic(exc.code, str(exc), tips.get(exc.code, "Try another layout or target."),
                           "violation", exc.block, exc.instruction, exc.line).json()
        if exc.locations:
            issue["locations"] = exc.locations
        if exc.transformed:
            issue["transformed"] = exc.transformed
        return issue
    reason = str(exc) or type(exc).__name__
    unknown = isinstance(exc, (UnknownCapability, ImportError, FileNotFoundError))
    code = stage
    tip = "Inspect the circuit and bindings, or select another device."
    if isinstance(exc, LocalLimit):
        code = "simulation-limit"
        tip = "Check --max-qubits and the local executor limits, or omit local simulation."
    elif isinstance(exc, AngleLimit):
        code = "angle-limit"
        tip = "Use smaller exact angle coefficients or split the rotation into shorter terms."
    elif isinstance(exc, ToolUnavailable):
        code = "tool"
        tip = ("Install the required Lean toolchain or use .llqir." if "Lean" in reason
               else "Set LLVM_BIN to a complete LLVM installation including lli for --jit.")
    elif isinstance(exc, (ImportError, UnknownCapability)) and "openqasm3" in reason:
        code, tip = "adapter", "Install python/requirements.txt for Kingston validation."
    elif "projective export requires" in reason:
        code, tip = "projective-scope", "Use exact mode for reusable, dynamic or unmeasured circuits."
    elif "spare wire" in reason:
        code, tip = "phase-capacity", "Free one zero-initialized wire or select a larger target."
    elif "capacity" in reason or "qubit count" in reason:
        code, tip = "capacity", "Reduce circuit width or choose a target with more qubits."
    elif "native correction gates" in reason:
        code, tip = "phase-limit", "Reduce the phase correction cost or choose another target."
    elif "coupled path" in reason:
        code, tip = "phase-placement", "Try a different placement or another target."
    elif "phase synthesis" in reason:
        code, tip = "phase-unverified", "Use a supported exact phase or a different target."
    elif any(term in reason for term in ("parameter", "binding", "unbound angle", "unknown angle")):
        code, tip = "bindings", "Supply a value for each parameter with --bind NAME=ANGLE."
    elif "theorem" in reason:
        code, tip = "proof", "Rebuild the matching Lean kernel and run the proof audit."
    elif unknown:
        tip = "Check the pinned device profile, adapters and toolchain."
    elif stage == "readback":
        tip = "Inspect the decoded field and the tool versions before using this file."
    severity = "unverified" if unknown else "error" if code in ("bindings", "projective-scope") else "violation"
    return Diagnostic(code, reason, tip, severity).json()


@dataclass
class Selection:
    report: dict
    result: dict | None = None
    receipt: Verified | None = None


def _prepare(ir, plan, cache, timings, index):
    order = tuple(plan["passes"])
    if order not in cache:
        stages = [] if timings is not None else None
        optimized, history = trace(ir, order, timings=stages)
        if stages is not None:
            timings.extend(dict(candidate=index, **row) for row in stages)
        compare(optimized, replay(ir, history))
        cache[order] = optimized, history
    return cache[order]


def _coverage(result, data, plan, optimized, global_phase):
    """Check the conditions of the selected reconstruction independently of search."""
    fields = {"optimized", "program", "expanded", "parts", "hints", "allocation", "phase",
              "constraints", "control", "theorem", "equivalence"}
    projection = {"h2": {"qir"}, "forte": {"terminal"}, "kingston": set()}[data["device"]]
    if not (fields | projection) <= result.keys() or result.get("theorem") != theorem_for(global_phase):
        raise UnknownCapability("missing audited proof conditions or device projection")
    residual = result["equivalence"]["residual"] if global_phase == "projective" else None
    compare(contract(global_phase, result["theorem"], residual, result["phase"]), result["equivalence"])
    checks = result["constraints"]
    if (checks.get("status") != 0 or checks.get("verdict") != "checked"
            or checks.get("isa") != data["revision"] or checks.get("placement_unverified") != []):
        raise UnknownCapability("incomplete native constraint verification")
    program = result["program"]
    width = len(optimized["blocks"])
    if (result["optimized"] != optimized or len(result["expanded"]["blocks"]) != width
            or len(result["hints"]) != width or len(result["parts"]) != width
            or program["device"] != data["device"] or program["revision"] != data["revision"]
            or program["placement"] != plan["placement"]):
        raise Error("proof conditions do not match the input or proposal")
    wire = program["ancilla"]
    if (wire != result["allocation"]["wire"] or (wire is not None and
            (type(wire) is not int or wire in plan["placement"] or not data["initial_zero"]
             or not 0 <= wire < data["qubits"]))):
        raise Error("invalid proof conditions for phase correction")
    if ((data["device"] == "h2" and (result["qir"].get("major"), result["qir"].get("minor")) != (2, 0))
            or (data["device"] == "forte" and not isinstance(result["terminal"], dict))
            or (data["device"] == "kingston" and not isinstance(result["control"], list))):
        raise UnknownCapability("missing proof projection for the pinned device")


def _check(ir, data, bindings, plan, optimized, lines, global_phase):
    result = lower(ir, data, bindings, labels=plan["placement"], alternate=plan["alternate"],
                   retain=plan["retain"], reverse=plan["reverse"], passes=plan["passes"],
                   optimized=optimized, lines=lines, global_phase=global_phase, phase_spare=plan["phaseSpare"],
                   lookahead=plan.get("lookahead", False))
    if result.get("theorem") != theorem_for(global_phase):
        raise UnknownCapability("missing audited pipeline theorem")
    _coverage(result, data, plan, optimized, global_phase)
    return result


TRANSFORMATION = ("source", "bindings", "profile", "proposal", "transformation", "target", "equivalence")


def transformation_fields(ir, bindings, data, plan, result):
    """The part of the evidence that needs no file."""
    return dict(source=digest(ir), bindings=digest(bindings), profile=digest(data),
                proposal=digest(plan), transformation=digest(result),
                target=digest(result["program"]), equivalence=digest(result["equivalence"]))


def evidence(ir, bindings, data, plan, result, receipt, global_phase="exact"):
    """Bind one reconstruction to the selected bytes, including classical decoding."""
    _coverage(result, data, plan, result["optimized"], global_phase)
    doc = dict(transformation_fields(ir, bindings, data, plan, result),
               artifact=receipt.sha256, readback=receipt.readbackHash)
    if receipt.tools:
        doc["tools"] = digest(receipt.tools)
    if (doc["target"] != receipt.targetHash or receipt.device != data["device"]
            or receipt.revision != data["revision"]):
        raise Error("file does not belong to the checked target")
    return dict(fields=doc, sha256=digest(doc))


def search(ir, device, store, *, bindings=(), seed=0, budget=DEFAULT_BUDGET,
           objective="two-qubit", lines=None, timings=None, global_phase="exact", physical_only=False,
           cost=None, control=None):
    theorem_for(global_phase)
    options(objective, budget, seed)
    data = profile(device) if isinstance(device, str) else require(device)
    name = data["device"]
    ir = kernel(ir)
    bindings = [list(pair) for pair in bindings]
    report = dict(device=name, revision=data["revision"], compiler=VERSION, seed=seed,
                  budget=budget, objective=objective, globalPhase=global_phase, unit=UNITS[name], selected=None,
                  order=ranking_order(objective), candidates=[])
    trials = report["candidates"]
    cache, best = {}, None
    checked = {}
    plans = proposals(ir, data, budget, seed, bindings=bindings, global_phase=global_phase,
                      physical_only=physical_only, calibrated=cost is not None)
    for i, plan in enumerate(plans):
        checks = dict(proof="pending", constraints="pending", readback="pending")
        row = dict(id=i, baseline=i == 0, plan=plan, checks=checks)
        trials.append(row)
        stage = "optimization"
        try:
            optimized, records = _prepare(ir, plan, cache, timings, i)
            stage = "native"
            result = _check(ir, data, bindings, plan, optimized, lines, global_phase)
            result["trace"] = records
            target = result["program"]
            checks.update(proof="checked", constraints="checked")
            row.update(metrics=device_metrics(name, target["flow"], objective), theorem=result["theorem"],
                       ancillas=int(target["ancilla"] is not None), allocation=result["allocation"],
                       phase=result["phase"], equivalence=result["equivalence"])
            if global_phase == "projective":
                row["residualScalar"] = residual_scalar(row["equivalence"]["residual"], result["realization"]["stage"])
            stage = "readback"
            receipt = store.stage(target, CODECS[name])
            if (not receipt.checks or receipt.checks.get("readback") != "checked"
                    or receipt.checks.get("isa") != "checked"
                    or any(v != "checked" for v in receipt.checks.values())):
                raise UnknownCapability("incomplete file verification")
            binding = evidence(ir, bindings, data, plan, result, receipt, global_phase)
            checks.update(receipt.checks)
            row.update(status=0, verdict="checked", evidence=binding)
            if cost is not None:
                checked[i] = row, result, receipt
            elif best is None or rank([best[0], row], objective, global_phase=global_phase)[0] is row:
                best = row, result, receipt
        except (ValueError, ImportError, OSError, LookupError, RuntimeError, TypeError) as exc:
            failure = diagnostic(exc, stage)
            unknown = failure["severity"] == "unverified"
            row.update(status=3 if unknown else 1, verdict=failure["severity"],
                       diagnostic=failure, reason=failure["message"])
            key = "proof" if failure["code"] == "proof" or stage == "optimization" else "constraints"
            checks["readback" if stage == "readback" else key] = row["verdict"]
    report["tried"] = len(trials)
    report["notTried"] = not_tried(ir, data, [r["plan"] for r in trials], budget,
                                   bindings=bindings, global_phase=global_phase)
    qualified = rank(trials, objective, global_phase=global_phase)
    report["eligible"] = len(qualified)
    if not qualified:
        unknown = any(row["status"] == 3 for row in trials)
        verdict = "error" if all(row["verdict"] == "error" for row in trials) else "violation"
        report.update(status=3 if unknown else 1, verdict="unverified" if unknown else verdict)
        return Selection(report)
    if cost is not None:
        from . import profile_cost
        programs = {key: value[1]["program"] for key, value in checked.items()}
        source = control or dict(ir=ir, bindings=bindings)
        qualified = profile_cost.order(cost, source["ir"], source["bindings"], data, report, qualified,
                                       programs, labels=source.get("labels"), inputs=source.get("inputs"))
        best = checked[qualified[0]["id"]]
    winner = qualified[0]
    for index, row in enumerate(qualified):
        row["rank"] = index+1
        if cost is not None:
            row["reason"] = report["cost"]["scores"][str(row["id"])]["reason"]
        else:
            row["reason"] = structural_reason(row, winner, report["order"])
    report.update(status=0, verdict="checked", selected=winner["id"])
    if best is None or best[0] is not winner:
        raise Error("inconsistent ranking of verified proposals")
    return Selection(report, best[1], best[2])
