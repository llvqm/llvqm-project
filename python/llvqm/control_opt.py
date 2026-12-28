"""Reuse checked local gate passes on cyclic control programs.

The work graph is a batch of independent gate lists. Its dummy edges
only make the lists reachable to the version 1 checker. No path score,
entry, output, or control instruction ever comes from that graph.
"""
from collections import defaultdict, deque
from copy import deepcopy
from graphlib import CycleError, TopologicalSorter
from itertools import compress, groupby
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
    header = dict(before, blocks=after["blocks"])
    if before["format"] == "llvqm.host-layout/1" and not after["params"]:
        header["params"] = []
    if len(before["blocks"]) != len(after["blocks"]) or header != after:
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


# Control passes operate only on checked, portable IR. In particular, the
# presence of an 'out' field does not imply purity (measure has one too).
def _edges(term):
    for key in ("edge", "one", "zero"):
        if key in term:
            yield term[key]


def _fold(op, args):
    if any(x is None for x in args):
        return None
    if op == "select":
        return args[1] if args[0]["bool"] else args[2]
    if op == "eq":
        return {"bool": args[0] == args[1]}
    if op in ("not", "and", "or", "xor"):
        a = args[0]["bool"]
        if op == "not":
            return {"bool": not a}
        b = args[1]["bool"]
        return {"bool": {"and": a and b, "or": a or b, "xor": a != b}[op]}
    # Do not manufacture literals beyond the portable format's digit cap
    # or depend on Python's configurable limit for decimal conversion.
    if any(len(x["nat"]) > 256 for x in args):
        return None
    a, b = (int(x["nat"]) for x in args)
    if op == "lt":
        return {"bool": a < b}
    return {"nat": str({"add": a+b, "sub": max(0, a-b), "mul": a*b}[op])}


def _propagate(ir):
    """Absent block = bottom. Each reached slot is a literal or unknown.
    Joining an additional predecessor can only lose a constant."""
    blocks = {b["id"]: b for b in ir["blocks"]}
    entry = ir["entry"]
    incoming = {entry: [None]*len(ir["inputs"])}
    pending = deque([entry])
    queued = {entry}
    rewritten = {}
    while pending:
        key = pending.popleft()
        queued.remove(key)
        block = blocks[key]
        env = {p["name"]: x for p, x in zip(block["params"], incoming[key], strict=True)}

        def subst(arg):
            return env.get(arg.get("ref")) or arg

        ops = []
        for op in block["ops"]:
            if "args" in op:
                args = list(map(subst, op["args"]))
                op = dict(op, args=args)
                env[op["out"]] = _fold(op["op"], [None if "ref" in x else x for x in args])
            elif "out" in op:
                env[op["out"]] = None
            ops.append(op)
        term = deepcopy(block["term"])
        if term["op"] == "return":
            term["bits"] = list(map(subst, term["bits"]))
        if term["op"] == "br":
            test = term["cond"] = subst(term["cond"])
            if "bool" in test or term["one"] == term["zero"]:
                term = dict(op="jump", edge=term["one" if test.get("bool", True) else "zero"],
                            _origin=term["_origin"])
        for edge in _edges(term):
            target = edge["target"]
            args = edge["args"] = list(map(subst, edge["args"]))
            row = [None if "ref" in x else x for x in args]
            if target in incoming:
                old = incoming[target]
                row = [x if x == y else None for x, y in zip(old, row, strict=True)]
                if row == old:
                    continue
            incoming[target] = row
            if target not in queued:
                pending.append(target)
                queued.add(target)
        rewritten[key] = dict(block, ops=ops, term=term)
    ir["blocks"] = [rewritten[k] for k in blocks if k in rewritten]


def _dead(ir):
    """Backwards closure over block-local definitions and all incoming
    arguments. Compute every projection before touching an edge."""
    blocks = {b["id"]: b for b in ir["blocks"]}
    uses = defaultdict(list)
    todo = [(ir["entry"], p["name"]) for p in ir["inputs"]]
    for key, block in blocks.items():
        for op in block["ops"]:
            if "args" in op:
                uses[key, op["out"]] = [(key, x["ref"]) for x in op["args"] if "ref" in x]
        term = block["term"]
        for x in term.get("bits", [term.get("cond", {})]):
            if "ref" in x:
                todo.append((key, x["ref"]))
        for e in _edges(term):
            dest = e["target"]
            for p, x in zip(blocks[dest]["params"], e["args"], strict=True):
                if "ref" in x:
                    uses[dest, p["name"]].append((key, x["ref"]))
    live = set()
    while todo:
        name = todo.pop()
        if name not in live:
            live.add(name)
            todo.extend(uses.get(name, ()))
    masks = {k: [(k, p["name"]) in live for p in b["params"]] for k, b in blocks.items()}
    for key, block in blocks.items():
        block["ops"] = [op for op in block["ops"] if "args" not in op or (key, op["out"]) in live]
        block["params"] = list(compress(block["params"], masks[key]))
        for edge in _edges(block["term"]):
            edge["args"] = list(compress(edge["args"], masks[edge["target"]]))


def _hoist(ir):
    """A dedicated jump executes immediately before the first iteration.
    Only move total primitives whose inputs are identical on every latch."""
    incoming = defaultdict(list)
    for b in ir["blocks"]:
        for e in _edges(b["term"]):
            incoming[e["target"]].append((b, e))
    for b in ir["blocks"]:
        if b["id"] == ir["entry"]:
            continue
        preds = incoming[b["id"]]
        back = [e for src, e in preds if src is b]
        outside = [(src, e) for src, e in preds if src is not b]
        if not back or len(outside) != 1:
            continue
        pre, first = outside[0]
        if pre["term"]["op"] != "jump":
            continue
        stable = {p["name"]: x for i, (p, x) in enumerate(zip(b["params"], first["args"], strict=True))
                  if all(e["args"][i] == {"ref": p["name"]} for e in back)}
        types = {p["name"]: p["type"] for p in b["params"]}
        used = {p["name"] for p in pre["params"]} | {op.get("out") for op in pre["ops"]}
        keep = []
        fresh = 0
        for op in b["ops"]:
            if "args" not in op or any("ref" in x and x["ref"] not in stable for x in op["args"]):
                keep.append(op)
                continue
            while f"hoist{fresh}" in used:
                fresh += 1
            name = f"hoist{fresh}"
            fresh += 1
            dest = op["out"]
            args = op["args"]
            ty = "Nat" if op["op"] in ("add", "mul", "sub") else "Bool"
            if op["op"] == "select":
                x = args[1]
                ty = types[x["ref"]] if "ref" in x else ("Nat" if "nat" in x else "Bool")
            pre["ops"].append(dict(op, out=name, args=[stable.get(x.get("ref"), x) for x in args]))
            types[dest] = ty
            stable[dest] = {"ref": name}
            b["params"].append(dict(name=dest, type=ty))
            first["args"].append({"ref": name})
            for e in back:
                e["args"].append({"ref": dest})
        b["ops"] = keep


def rewrite(source, stage):
    if source["format"] != "llvqm.ir/2":
        raise Error(f"{stage} requires a portable version 2 graph without host callbacks")
    ir = check(source, "--llqir2")
    for b in ir["blocks"]:
        for i, op in enumerate([*b["ops"], b["term"]]):
            op["_origin"] = [b["id"], i]
    {"control-const": _propagate, "control-dead": _dead, "control-hoist": _hoist}[stage](ir)
    origins = []
    for b in ir["blocks"]:
        origins.append([op.pop("_origin") for op in [*b["ops"], b["term"]]])
    # No backend certificate survives a rewrite. The consumers run --plan2
    # on this newly checked graph with their actual target and input widths.
    return check(ir, "--llqir2"), origins
