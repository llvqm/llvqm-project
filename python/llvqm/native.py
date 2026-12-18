"""Propose layouts and ask Lean to reconstruct and check native templates."""
from .core import Error, instruction, kernel
from .profiles import UnknownCapability, inspect, profile, require
from .routing import check_control, graph, propose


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
        view = [dict(block=i) for i in reversed(range(len(ir["blocks"])))]
    visit(view, 0)
    return result


def require_checked(report):
    if report["status"]:
        error = UnknownCapability if report["status"] == 3 else Error
        raise error("; ".join(item["message"] for item in report["findings"]))
    return report


def lower(ir, device, bindings=(), *, labels=None, retain=False, reverse=False,
          alternate=False, lines=None, hints=None):
    data = profile(device) if isinstance(device, str) else require(device)
    if data["device"] not in ("kingston", "forte"):
        raise UnknownCapability(f"no physical backend for {data['device']}")
    labels = list(range(ir["qubits"])) if labels is None else list(labels)
    topology = graph(data)
    expanded = kernel(ir, "kingston", bindings=bindings)
    view = check_control(expanded, data, lines)
    if hints is None:
        hints = propose(expanded, labels, topology, retain=retain, reverse=reverse, lines=lines)
    try:
        result = kernel(ir, "native", bindings=bindings, device=data["device"],
                        revision=data["revision"], graph=topology, placement=labels,
                        hints=hints, alternate=alternate, initialZero=data["initial_zero"])
    except Error as exc:
        if "phase synthesis exceeds" in str(exc):
            raise UnknownCapability(str(exc)) from exc
        raise
    if result["expanded"] != expanded:
        raise Error("native input differs from proposed circuit")
    program = result["program"]
    physical = program["flow"]
    if check_control(physical, data) != view:
        raise Error("native control structure changed")
    if data["device"] == "forte":
        from .forte import check_native
        report = require_checked(check_native(program, result["terminal"], data))
    else:
        report = require_checked(inspect(data, rows(physical, view), program["angleUnit"]))
    return dict(**result, hints=hints, control=view, constraints=report)
