"""Reuse checked local gate passes on cyclic control programs.

The work graph is a batch of independent gate lists. Its dummy edges
only make the lists reachable to the version 1 checker. No path score,
entry, output, or control instruction ever comes from that graph.
"""
from graphlib import CycleError, TopologicalSorter
from itertools import groupby
import re

from .core import Error, block, check, flow, instruction, kernel


def _gate(op):
    return op["op"] == "gate"


def _fence(op):
    # Every non-gate occupies exactly one non-movable position. Even a
    # host call with no wire operands must prohibit crossing this boundary.
    return instruction("barrier", *(op["wires"] if op["op"] == "barrier" else [0]))


def project(ir):
    blocks = []
    for i, b in enumerate(ir["blocks"]):
        ops = [instruction(op["name"], *op["wires"], angles=op["angles"]) if _gate(op)
               else _fence(op) for op in b["ops"]]
        blocks.append(block(ops, test=-2, one=i-1, zero=i-1) if i else block(ops))
    # Classical-only programs may have fences but no physical wires.
    return dict(flow(max(1, ir["qubits"]), blocks, 0, params=ir["params"]), coefficients=ir["coefficients"])


def gate_kernel(ir, action, **options):
    """Keep diagnostic addresses in the original (possibly sparse) label space."""
    try:
        return kernel(project(ir), action, **options)
    except Error as exc:
        match = re.match(r"block ([0-9]+)(?=, instruction |:)", str(exc))
        if match and int(match[1]) < len(ir["blocks"]):
            label = ir["blocks"][int(match[1])]["id"]
            raise Error(f"block {label}" + str(exc)[match.end():]) from exc
        raise


def restore(ir, result):
    blocks = []
    for b, new in zip(ir["blocks"], result["blocks"], strict=True):
        fences = iter(op for op in b["ops"] if not _gate(op))
        ops = []
        for op in new["ops"]:
            if op["name"] == "barrier":
                previous = next(fences, None)
                if previous is None or _fence(previous) != op:
                    raise Error(f"unexpected optimization fence in block {b['id']}")
                ops.append(previous)
            else:
                ops.append(dict(op="gate", name=op["name"], wires=op["wires"], angles=op["angles"]))
        if next(fences, None) is not None:
            raise Error(f"lost optimization fence in block {b['id']}")
        blocks.append(dict(b, ops=ops))
    selected = dict(ir, blocks=blocks, params=result["params"], coefficients=result["coefficients"])
    return check(selected, "--llqir2") if selected["format"] == "llvqm.ir/2" else selected


def gate_edits(before, after):
    """Only send replacement gate runs to a process holding actual Lean callbacks."""
    if len(before["blocks"]) != len(after["blocks"]) or dict(before, blocks=after["blocks"]) != after:
        raise Error("unexpected control program change during gate optimization")
    edits = []
    for b, updated in zip(before["blocks"], after["blocks"], strict=True):
        new = iter(updated["ops"])
        op = next(new, None)
        start = 0
        for gate, items in groupby(b["ops"], _gate):
            old = list(items)
            if gate:
                replacement = []
                while op is not None and _gate(op):
                    replacement.append(op)
                    op = next(new, None)
                if old != replacement:
                    edits.append(dict(block=b["id"], offset=start, original=old, replacement=replacement))
            else:
                for item in old:
                    if item != op:
                        raise Error("unexpected control change during gate optimization")
                    op = next(new, None)
            start += len(old)
        if op is not None or dict(b, ops=updated["ops"]) != updated:
            raise Error("unexpected block change during gate optimization")
    return edits


def metrics(ir):
    """Worst acyclic path, or no finite depth claim for a reachable cycle."""
    successors = {}
    local = {}
    gates = multi = rotations = 0
    for b in ir["blocks"]:
        term = b["term"]
        edges = {"jump": ("edge",), "br": ("one", "zero")}.get(term["op"], ())
        successors[b["id"]] = [term[k]["target"] for k in edges]
        times, doubles = {}, 0
        for op in b["ops"]:
            if _gate(op):
                wires = op["wires"]
                gates += 1
                rotations += op["name"] == "rz"
                doubles += len(wires) >= 2
            elif op["op"] == "barrier":
                wires = op["wires"]
            elif op["op"] in ("measure", "reset"):
                wires = [op["wire"]]
            else:
                continue
            end = max((times.get(q, 0) for q in wires), default=0) + (op["op"] != "barrier")
            times.update((q, end) for q in wires)
        local[b["id"]] = (max(times.values(), default=0), doubles)
        multi += doubles
    costs = {}
    try:
        for key in TopologicalSorter(successors).static_order():
            costs[key] = tuple(value + max((costs[k][i] for k in successors[key]), default=0)
                               for i, value in enumerate(local[key]))
        depth, worst = costs[ir["entry"]]
    except CycleError:
        depth = worst = None
    return dict(gates=gates, multi_qubit=multi, non_rz_gates=gates-rotations,
                path_depth_bound=depth, path_multi_qubit_max=worst)
