"""Device scheduling for checked acyclic version 2 programs.

Only the checker specializes classical inputs and constructs the native
slot schedule. The driver keeps source labels for profiles, diagnostics
and repeatable verification, independent of the native block numbering.
"""
import re

from .core import Error, UnknownCapability, check, digest, flow, run, width
from .debug_info import _locations_after, _points
from .diagnostics import Diagnostic, LocatedError, control_position
from .metrics import static_size
from .profiles import profile
from .search import check_capacity


def _error(ir, sites, message, code="control", pos=None, arch=None):
    if pos is None:
        pos = control_position(ir, message)
    points = _points(sites.get(pos)) if pos else []
    context = dict(stage="input")
    if pos:
        context.update(block=pos[0], instruction=pos[1])
    if "cycle on edge" in message:
        code = "cycle"
        message += f" (entry block {ir['entry']})"
    if "uint[64]" in message:
        code = "range"
    if arch:
        context["device"] = arch
        message = f"{arch}: {message}"
    return LocatedError(Diagnostic(message, "llvqm.device." + code, points=points, context=context))


def validate(ir, bindings=(), inputs=None, info=None, *, arch=None):
    """Check all original blocks, even when a later pass erases an operation."""
    sites = _locations_after(info.origins, include_origins=True) if info else {}
    return schedule(ir, bindings, inputs, sites, arch=arch)


def _require_capacity(ir, targets):
    """A shared schedule is useful if at least one selected device fits.
    The search still checks each target and reports its own verdict."""
    failures = []
    for name in targets:
        try:
            check_capacity(ir, profile(name))
        except Error as exc:
            failures.append(exc)
        else:
            return
    if len(failures) == 1:
        raise failures[0]
    failure = UnknownCapability if all(isinstance(e, UnknownCapability) for e in failures) else Error
    raise failure(" / ".join(map(str, failures)))


def schedule(ir, bindings, inputs, sites, *, source=None, arch=None):
    sites = sites or {}
    targets = (arch,) if isinstance(arch, str) else arch
    arch = ", ".join(targets) if targets else None
    if ir["format"] == "llvqm.host-layout/1":
        for b in ir["blocks"]:
            for j, op in enumerate(b["ops"]):
                if op["op"] == "host":
                    raise _error(ir, sites, f"block {b['id']}, instruction {j}: host-only control cannot run on a device. "
                                 "Use a local executable for Lean host calls.", "host", (b["id"], j), arch)
        raise Error("expected portable control for device output")
    if targets:
        _require_capacity(ir, targets)
    if inputs is None:
        inputs = {}
    if not isinstance(inputs, dict) or any(not isinstance(k, str) for k in inputs):
        raise Error("--inputs requires a JSON object")
    bindings = [list(b) for b in (bindings.items() if isinstance(bindings, dict) else bindings)]
    try:
        plan = check(dict(program=ir, inputs=inputs, bindings=bindings), "--device2")
    except Error as exc:
        if "limit exceeded" in str(exc) and any(k in str(exc) for k in ("device decision", "native schedule",
                                                                       "range analysis")):
            raise UnknownCapability(f"{arch}: {exc}" if arch else str(exc)) from exc
        raise _error(ir, sites, str(exc), arch=arch) from exc

    # Keep exact gate expressions, with the original stage obligations and
    # register order. All slots, cuts and edges came from the checker.
    schedule = dict(flow(ir["qubits"], plan["blocks"], width(ir), ir["registers"], ir["params"]),
                    coefficients=ir["coefficients"])
    labels, indices = plan["labels"], plan["sites"]
    source = source if source is not None else ir
    doc = dict(schema="llvqm.device-control/1", source=digest(source), optimized=digest(ir),
               inputs=inputs, bindings=bindings, nativeSchedule=digest(schedule),
               labels=labels, sites=indices, ranges=plan["ranges"])
    # A computed result may expand to decision blocks. Retain the distinction
    # between those decisions and a branch written by the programmer.
    returns = {b["id"] for b in ir["blocks"] if b["term"]["op"] == "return"}
    return dict(ir=source, bindings=bindings, inputs=inputs, labels=labels, sites=indices, returns=returns,
                schedule=schedule, record=dict(doc, hash=digest(doc)))


def positions(control, lines):
    """Compose source → optimized operation → native input positions."""
    sites = {}
    for i, (label, ops) in enumerate(zip(control["labels"], control["sites"], strict=True)):
        for j, source in enumerate(ops):
            if (label, source) in lines:
                sites[i, j] = lines[label, source]
    return sites


def locate(control, report, lines, origins=None):
    """Map a rejected native operation back through scheduling and driver passes."""
    if control is not None:
        origins = control.get("origins")
    for row in report["candidates"]:
        if row["status"] == 0:
            continue
        issue = row["diagnostic"]
        if (control is not None and report["device"] == "kingston" and issue["code"] == "readback"
                and issue["message"].startswith("classical output assignment is outside the pinned ISA")):
            # An OpenQASM store is produced by the return, outside the list
            # of quantum operations. Point to the affected return sites.
            exits = [(i, len(b["ops"])) for i, b in enumerate(control["schedule"]["blocks"])
                     if b["test"] == -1]
            i, j = exits[0]
            points, seen = [], set()
            for site in exits:
                for p in _points(lines.get(site)):
                    key = (p.get("file"), p.get("line"), p.get("column"))
                    if key not in seen:
                        seen.add(key)
                        points.append(p)
            issue.update(block=i, instruction=j, message=f"block {i}, instruction {j}: {issue['message']}",
                         suggestion="Use the same distinct measurement slots on every Kingston return.")
            if points:
                issue.update(locations=points, line=points[0].get("line"))
        i, j = issue.get("block"), issue.get("instruction")
        if i is None or j is None:
            continue
        label, index = (control["labels"][i], control["sites"][i][j]) if control else (i, j)
        if (control is not None and issue["code"] in ("branch", "nested")
                and label in control["returns"] and control["schedule"]["blocks"][i]["test"] >= 0):
            issue.update(code="computed-output",
                         message=f"block {i}, instruction {j}: {report['device']} requires direct measurement "
                                 "bits for this output. Computing the return value would require conditional execution.",
                         suggestion="Return the same distinct measured bits in order on every path, "
                                    "then compute the value after the shot.")
        # A local gate rewrite may have shifted the terminator even in a
        # saved graph without a source file or a line table.
        points = (origins or {}).get((label, index), [])
        if len(points) == 1:
            label, index = points[0]["block"], points[0]["instruction"]
        if origins and len(points) != 1:
            # Several inputs can contribute to one fused gate.
            issue.pop("block")
            issue.pop("instruction")
            issue.update(transformed=dict(stage="optimized", block=label, instruction=index))
        else:
            issue.update(block=label, instruction=index)
        issue["message"] = re.sub(r"^block \d+, instruction \d+: ",
                                  f"block {label}, instruction {index}: ", issue["message"])
        row["reason"] = issue["message"]


def signature(result):
    """A device shot preserves output order and every intermediate observation."""
    if result["status"] != "returned" or result.get("truncated"):
        raise Error(result.get("message", "incomplete device simulation"))
    measured = [(e["kind"], e["bit"]) for e in result["events"] if e["kind"] in ("measure", "reset")]
    return result["bits"], result["draws"], measured


def execution(ir, optimized, control, samples, seed, jit, max_qubits):
    """Compare the same shot in both source graphs and the checked schedule."""
    def observe(program, *, jit=False, seed=None):
        ports = control["inputs"] if program["format"] == "llvqm.ir/2" else None
        return run(program, inputs=ports, trace_limit=static_size(program), jit=jit, samples=samples,
                   seed=seed, bindings=control["bindings"], max_qubits=max_qubits)

    # Version 2 generates draws on demand. Record exactly those consumed by
    # the source shot for replay, including when an arm skips a measurement.
    samples = list(samples) if samples is not None else None
    original = observe(ir, seed=seed if samples is None else None)
    if samples is None:
        samples = [e["sample"] for e in original["events"] if e["kind"] in ("measure", "reset")]
    selected = observe(optimized)
    scheduled = observe(control["schedule"])
    result = dict(samples=samples, original=original, optimized=selected, scheduled=scheduled,
                  matches=signature(original) == signature(selected) == signature(scheduled))
    if jit:
        result["jit"] = observe(optimized, jit=True)
        result["matches"] &= signature(result["jit"]) == signature(original)
    return result
