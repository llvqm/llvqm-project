"""Propose layouts and ask Lean to reconstruct and check native templates."""
from fractions import Fraction

from .artifacts import coefficients
from .core import Error, instruction, kernel
from .profiles import UnknownCapability, inspect, profile, require
from .routing import RouteError, check_control, graph, propose

THEOREM = "LLVQM.Target.Check.rebuild_sound"
SEGMENTS = "LLVQM.Target.Check.rebuild_segments"


PROJECTIVE = "LLVQM.Target.Projective.rebuild_sound"
PROJECTIVE_SEGMENTS = "LLVQM.Target.Projective.rebuild_segments"


def theorem_for(global_phase):
    if global_phase == "exact":
        return THEOREM
    if global_phase == "projective":
        return PROJECTIVE
    raise Error("global phase must be exact or projective")


def contract(global_phase, theorem, residual, correction):
    if theorem != theorem_for(global_phase):
        raise UnknownCapability("missing audited pipeline theorem for requested global phase")
    if global_phase == "projective":
        if (not isinstance(residual, dict) or set(residual) != {"zeta8Exponent", "nativeAngle"}
                or type(residual["zeta8Exponent"]) is not int or residual["zeta8Exponent"] < 0
                or not isinstance(residual["nativeAngle"], str) or not residual["nativeAngle"]
                or any(correction[k] != 0 for k in ("gates", "two_qubit", "corrected"))):
            raise Error("invalid projective scalar witness or correction cost")
        scope = "standalone-terminal-readout"
    else:
        if residual is not None:
            raise Error("unexpected projective scalar in exact mode")
        residual = dict(zeta8Exponent=0, nativeAngle="0")
        scope = "exact-segments"
    return dict(requested=global_phase, effective=global_phase, scope=scope, theorem=theorem,
                residual=residual, correction=correction)


def residual_scalar(witness, stage):
    """Canonical display only. Preserve the original two-part proof witness."""
    radians, pi = coefficients(witness["nativeAngle"])
    turns = (pi/2 + Fraction(witness["zeta8Exponent"], 8)) % 1
    if not radians:
        if not turns:
            return "1"
        bits = turns.denominator.bit_length() - 1
        if turns.denominator == 1 << bits and (stage is None or bits <= stage):
            # Avoid constructing a huge root order from an untrusted stage.
            k = stage if stage is not None and stage <= 128 else max(3, bits)
            order = str(1 << k).translate(str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉"))
            exponent = str(turns.numerator << (k - bits)).translate(str.maketrans("0123456789", "⁰¹²³⁴⁵⁶⁷⁸⁹"))
            return f"ζ{order}{exponent}"
    terms = [str(radians)] if radians else []
    if turns:
        multiple = 2*turns
        numerator = "" if multiple.numerator == 1 else f"{multiple.numerator}*"
        denominator = "" if multiple.denominator == 1 else f"/{multiple.denominator}"
        terms.append(f"{numerator}pi{denominator}")
    return "exp(i·(" + "+".join(terms) + "))"


def realization(ir, global_phase="exact"):
    """Describe the logical coefficients before the device's complex lowering."""
    model = ir["coefficients"]
    name = model["name"] or ""
    stage = int(name.split("/")[1]) if name.startswith("llvqm.dyadic/") else None
    return dict(coefficients=model, target="complex", stage=stage,
                term=PROJECTIVE_SEGMENTS if global_phase == "projective" else SEGMENTS)


def rows(ir, view=None):
    """Check every physical operation, including both arms of a conditional."""
    result = []

    def add(op, depth):
        result.append(dict(line=len(result)+1, depth=depth, op=op))

    def visit(nodes, depth):
        for node in nodes:
            if "block" in node:
                for op in ir["blocks"][node["block"]]["ops"]:
                    add(op, depth)
            else:
                add(instruction("if_else"), depth)
                visit(node["one"], depth+1)
                visit(node["zero"], depth+1)

    if view is None:
        for b in reversed(ir["blocks"]):
            for op in b["ops"]:
                add(op, 0)
            if b["test"] >= 0:
                add(instruction("if_else"), 0)
        return result
    visit(view, 0)
    return result


def _findings(rows):
    """Summarize repeated ISA failures without losing the first location."""
    grouped = {}
    for item in rows:
        key = (item.get("severity"), item["message"])
        first, count = grouped.get(key, (item, 0))
        grouped[key] = first, count + 1
    messages = []
    for first, count in list(grouped.values())[:5]:
        message = first["message"]
        if count > 1:
            message += f" ({count} occurrences)"
        if first.get("line") is not None:
            where = " first" if count > 1 else ""
            message += f"{where} at native instruction {first['line']}"
            if first.get("instruction"):
                message += " (" + first["instruction"] + ")"
        messages.append(message)
    if len(grouped) > len(messages):
        messages.append(f"{len(grouped)-len(messages)} other distinct findings")
    return " · ".join(messages)


def require_checked(report):
    if report["status"]:
        error = UnknownCapability if report["status"] == 3 else Error
        raise error(_findings(report["findings"]))
    return report


def _source_error(exc, ir, optimized, expanded, passes, bindings, lines, shortened):
    """Replay provenance only on rejection. Never link an ambiguous index to input."""
    from .core import trace_steps
    from .debug_info import _explain, _origins

    i, j = exc.block, exc.instruction
    original = ir["blocks"][i]["ops"]
    ops = expanded["blocks"][i]["ops"]
    if j == len(ops):
        # These transformations preserve the block graph and its terminators.
        return RouteError(exc.code, exc.detail, i, len(original), lines)
    if ops[j]["name"] == "measure":
        for k, op in enumerate(original):
            if op["name"] == "measure" and op["slot"] == ops[j]["slot"]:
                return RouteError(exc.code, exc.detail, i, k, lines)

    fallback = RouteError(exc.code, exc.detail, i, j, stage="expanded")
    if shortened:
        return fallback
    before = optimized["blocks"][i]["ops"]
    k = j
    if before != ops:
        row = kernel(optimized, "expandOrigins", bindings=bindings)[i]
        if len(row) != len(ops):
            return fallback
        k = row[j]
    if original != before:
        positions = _origins(ir, {})
        previous = ir
        for after, record in trace_steps(ir, passes):
            positions, _ = _explain(previous, after, record["pass"], positions)
            previous = after
        if previous != optimized:
            return fallback
        if len(positions[i, k]) != 1:
            return RouteError(exc.code, exc.detail, i, j, lines, stage="expanded", origins=positions[i, k])
        k = positions[i, k][0]["instruction"]
    return RouteError(exc.code, exc.detail, i, k, lines)


def lower(ir, device, bindings=(), *, labels=None, retain=False, reverse=False,
          alternate=False, lines=None, hints=None, passes=(), optimized=None, global_phase="exact",
          phase_spare=False, lookahead=False, projective_prefix=0, rules=None):
    theorem = theorem_for(global_phase)
    data = profile(device) if isinstance(device, str) else require(device)
    labels = list(range(ir["qubits"])) if labels is None else list(labels)
    topology = graph(data)
    passes = list(passes)
    if optimized is None:
        # Normalize optional or ignored input metadata through the same
        # decoder used by the reconstructed pipeline, even for an empty pass list.
        optimized = kernel(ir, "opt", passes=passes)
    if global_phase == "projective":
        preview = kernel(optimized, "projectivePreview", bindings=bindings, projectivePrefix=projective_prefix)
        expanded = preview["expanded"]
        action = "projectivePipeline"
    else:
        expanded = kernel(optimized, "expand", bindings=bindings)
        action = "pipeline"
    try:
        view = check_control(expanded, data, rules=rules)
        if hints is None:
            hints = propose(expanded, labels, topology, retain=retain, reverse=reverse,
                            lookahead=lookahead, rules=rules)
    except RouteError as exc:
        shortened = global_phase == "projective" and preview["shortened"]
        raise _source_error(exc, ir, optimized, expanded, passes, bindings, lines, shortened) from exc
    try:
        result = kernel(ir, action, passes=passes, bindings=bindings, device=data["device"],
                        revision=data["revision"], graph=topology, placement=labels,
                        hints=hints, alternate=alternate, initialZero=data["initial_zero"], phaseSpare=phase_spare,
                        projectivePrefix=projective_prefix, **({} if rules is None else {"rules": rules}))
    except Error as exc:
        if "phase synthesis" in str(exc):
            raise UnknownCapability(str(exc)) from exc
        raise
    if result.get("theorem") != theorem:
        raise UnknownCapability("missing audited pipeline theorem")
    if result.get("realization") != realization(optimized, global_phase):
        raise Error("coefficient realization differs from the original declaration")
    if result.get("optimized") != optimized or result.get("expanded") != expanded:
        raise Error("native input differs from proposed circuit")
    program = result["program"]
    aux = result["allocation"]["wire"]
    if (program["device"] != data["device"] or program["revision"] != data["revision"]
            or program["placement"] != labels or program["ancilla"] != aux
            or (phase_spare and aux is None and rules in (1, 2))
            or (aux is not None and (not data["initial_zero"] or aux in labels
                                      or not 0 <= aux < data["qubits"]))):
        raise Error("inconsistent native target or phase allocation")
    result["equivalence"] = contract(global_phase, theorem, result.pop("residual", None), result["phase"])
    if global_phase == "projective":
        exponent = result["equivalence"]["residual"]["zeta8Exponent"]
        if (preview.get("mode") != global_phase or exponent != preview.get("zeta8Exponent")
                or aux is not None):
            raise Error("projective input or phase allocation differs from preview")
    physical = program["flow"]
    if check_control(physical, data, rules=rules) != view:
        raise Error("native control structure changed")
    if data["device"] == "forte":
        from .forte import check_native
        report = require_checked(check_native(program, result["terminal"], data))
    else:
        report = require_checked(inspect(data, rows(physical, view), program["angleUnit"]))
    return dict(**result, hints=hints, control=view, constraints=report)
