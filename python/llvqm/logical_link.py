"""Composition of independently checked coherent stages on the same wires.

Link before numerical lowering, without manufacturing measurements, changing
callbacks or redirecting any existing edge. A cyclic entry gets a distinct
one-time preheader, which is deliberately outside the optimization window.
"""
from pathlib import Path

from .core import Error, check, kernel, width
from .debug_info import SourceMap
from .diagnostics import Diagnostic, LocatedError


def saved_stages(files, stages):
    if not stages or len(files) != 1 or files[0].suffix != ".llqir":
        return []
    paths = [Path(name) for name in stages]
    if any(path.suffix != ".llqir" for path in paths):
        raise Error("with a saved .llqir main program each --stage must be a saved .llqir file")
    return paths


def require_stages(programs, maps, *, exact=True):
    """Validate all of the original boundaries before a pass can hide an error."""
    main = programs[-1]
    legacy_entry = main["format"] == "llvqm.ir/1"
    for part, ir in enumerate(programs[:-1]):
        legacy = ir["format"] == "llvqm.ir/1"
        blocks = ir["blocks"]
        first = blocks[0]
        label = first.get("id", 0)
        ops = first["ops"]

        def invalid(reason, index=0, block=label):
            points = maps[part].origins.get((block, index), []) if maps else []
            sites = [p for p in points if "line" in p]
            raise LocatedError(Diagnostic(f"stage {part+1} {reason}", "llvqm.link.stage", points=sites))

        if not legacy and (legacy_entry or ir["format"] != "llvqm.ir/2"):
            if ir["format"] == "llvqm.host-layout/1":
                for b in blocks:
                    for j, op in enumerate(b["ops"]):
                        if op["op"] == "host":
                            invalid("cannot contain a host call", j, b["id"])
            invalid("must have the same IR version as the entry")
        if ir["qubits"] != main["qubits"]:
            invalid(f"qubit count {ir['qubits']} differs from entry count {main['qubits']}")
        if width(ir) or len(blocks) != 1:
            invalid("must have no output and a single straight-line block", len(ops))
        if legacy:
            if first["test"] != -1 or first["output"]:
                invalid("must have no output and return without a branch", len(ops))
        else:
            if ir["inputs"]:
                invalid("cannot require runtime input ports. Specialize the stage with constants.")
            if first["term"] != {"op": "return", "bits": []}:
                invalid(f"must end in return [] (got {first['term']['op']})", len(ops))
        for j, op in enumerate(ops):
            name = op["name"] if legacy else op["op"]
            coherent = name not in ("measure", "reset") if legacy else name in ("gate", "barrier")
            if not coherent:
                invalid(f"must contain only gates and barriers, got {name}", j)
        if exact and ir["coefficients"] != main["coefficients"]:
            invalid("coefficient model differs from the entry. Use the same exact model for all stages.")


def control_stages(programs):
    """Lift only checked, straight-line prefixes. Every instruction retains
    its original (0, index) address, including barriers and the return."""
    if programs[-1]["format"] == "llvqm.ir/1":
        return programs
    result = []
    for p in programs[:-1]:
        if p["format"] == "llvqm.ir/1":
            ops = [dict(op="barrier", wires=op["wires"]) if op["name"] == "barrier" else
                   dict(op="gate", name=op["name"], wires=op["wires"], angles=op["angles"])
                   for op in p["blocks"][0]["ops"]]
            block = dict(id=0, params=[], ops=ops, term=dict(op="return", bits=[]))
            p = check(dict(p, format="llvqm.ir/2", inputs=[], registers=[], entry=0, blocks=[block]),
                      "--llqir2")
        result.append(p)
    return [*result, programs[-1]]


def _back_edge(ir):
    for b in ir["blocks"]:
        term = b["term"]
        if any(key in term and term[key]["target"] == ir["entry"] for key in ("edge", "one", "zero")):
            return True
    return False


def join(programs, maps):
    """Concatenate already validated and bound parts, retaining part-local origins."""
    if len(programs) == 1:
        return programs[-1], maps[-1] if maps else None
    body = programs[-1]
    legacy = body["format"] == "llvqm.ir/1"
    # For the startup edit script only, compare with the original Lean
    # callback body. The prefix is already bound in both views.
    required = programs[:-1] if body["format"] == "llvqm.host-layout/1" else programs
    if any(p["params"] for p in required):
        raise Error("bind all angles before linking coherent stages")
    entry = len(body["blocks"])-1 if legacy else body["entry"]
    split = not legacy and _back_edge(body)
    start = max(b["id"] for b in body["blocks"])+1 if split else entry
    ops, origins, changes = [], {}, []
    for part, program in enumerate(programs):
        final = part == len(programs)-1
        if maps:
            for (i, j), points in maps[part].origins.items():
                if final:
                    # Branches back to an entry do not include the prefix.
                    key = (i, j) if split or i != entry else (i, len(ops) + j)
                else:
                    if j == len(program["blocks"][0]["ops"]) and not (split and part == len(programs)-2):
                        continue  # The stage return is a fall-through.
                    key = (start, len(ops) + j)
                origins[key] = [dict(point, part=part) for point in points]
            changes.extend(dict(change, part=part) for change in maps[part].changes)
        if not final:
            ops.extend(program["blocks"][0]["ops"])
    if split:
        edge = dict(target=entry, args=[{"ref": p["name"]} for p in body["inputs"]])
        head = dict(id=start, params=body["inputs"], ops=ops, term=dict(op="jump", edge=edge))
        ir = dict(body, entry=start, blocks=[*body["blocks"], head])
    else:
        blocks = [dict(b, ops=ops+b["ops"]) if b.get("id", i) == entry else b
                  for i, b in enumerate(body["blocks"])]
        ir = dict(body, blocks=blocks)
    if legacy:
        ir = kernel(ir)
    elif ir["format"] == "llvqm.ir/2":
        ir = check(ir, "--llqir2")
    # Host-only layouts are never decoded as portable control. The generated
    # driver rebuilds the prefix over the real callbacks and calls prepareHost.
    return ir, SourceMap(origins, changes) if maps else None
