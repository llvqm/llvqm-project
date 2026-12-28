"""Source maps for the logical instructions in a compiler output."""
from dataclasses import dataclass, field
from functools import cache
import hashlib
import json
from pathlib import Path

from .core import Error, FOLD_PASSES, ROOT, digest, inverse_rule, kernel
from .objects import source_path, source_reference

SCHEMA = "llvqm.debug-info/1"


def sidecar(path):
    return Path(str(path) + ".debug.json")


def _document(info):
    data = json.loads(info.read_bytes())
    if not isinstance(data, dict) or data.get("schema") != SCHEMA:
        raise Error("unknown schema")
    if data.pop("checksum", None) != digest(data):
        raise Error("checksum mismatch")
    return data


def _previous_map(path, info):
    # A rebuild without -g can produce byte-identical IR from different
    # source positions. Retire only the previous output's intact companion.
    if info.is_symlink() or not info.is_file() or path.is_symlink() or not path.is_file():
        return False
    try:
        return _document(info).get("artifactSha256") == hashlib.sha256(path.read_bytes()).hexdigest()
    except (ValueError, RecursionError, OSError):
        return False


def check_companion(output):
    info = sidecar(output)
    if info.is_symlink() or info.exists() and not _previous_map(output, info):
        raise Error(f"unrelated debug file at destination: {info}")


def publish(staged, output, companion=None):
    from .driver import report
    info = sidecar(output)
    if companion is not None:
        check_companion(output)
    retire = companion is None and _previous_map(output, info)
    staged.replace(output)
    report("write", output)
    if companion is not None:
        companion.replace(info)
        report("write", info)
    elif retire:
        info.unlink()


def _points(site):
    return site.get("origins", [site]) if site else []


def matches_file(name, point):
    """Accept a recorded relative path or its spelling under the current root."""
    file = point.get("file")
    if name is None or str(name) == file:
        return True
    if file is None:
        return False
    given, recorded = Path(name), Path(file).absolute()
    return given.absolute() == recorded or given.name == recorded.name and source_path(given) == recorded


def _point_encoder(root):
    # Keep full paths for live diagnostics. Resolve directory aliases once
    # per source for this snapshot, without retaining state between builds.
    @cache
    def reference(name):
        path, sdk = source_reference(Path(name), root)
        return dict(file=str(path), sdkRelative=True) if sdk else dict(file=str(path))

    def encode(point):
        name = point.get("file")
        return dict(point, **reference(name)) if name else point
    return encode


def _load_point(point):
    if "sdkRelative" not in point:
        return point
    path = Path(point["file"])
    if point["sdkRelative"] is not True or path.is_absolute() or ".." in path.parts:
        raise Error("invalid SDK source reference")
    live = dict(point, file=str(ROOT/path))
    del live["sdkRelative"]
    return live


def _map_locations(rows, transform):
    return [dict(transform(row), origins=[transform(p) for p in row["origins"]]) for row in rows]


def _map_changes(rows, transform):
    return [dict(row, originals=[transform(p) for p in row["originals"]]) for row in rows]


def stored_changes(rows, root):
    return _map_changes(rows, _point_encoder(root))


def _origins(ir, sites):
    def source(i, j):
        points = _points(sites.get((i, j)))
        # An origin from a previous optimization keeps its original index.
        return [{"block": i, "instruction": j, **p} for p in points or [{}]]
    return {(i, j): source(i, j) for n, block in enumerate(ir["blocks"]) for i in [block.get("id", n)]
            for j in range(len(block["ops"])+1)}


def _locations_after(origins, *, include_origins=False):
    sites = {}
    for (i, j), points in origins.items():
        known = [p for p in points if "line" in p]
        if known:
            first = next((p for p in known if not p.get("candidate")), known[0])
            row = dict(first, block=i, instruction=j)
            if include_origins or len(known) > 1:
                row["origins"] = known
            sites[i, j] = row
    return sites


def _rotations(items, rounds, block, changes):
    # Lean supplies zero positions after each exact fusion round, including
    # for symbolic angles. Here we only combine their source locations.
    for positions in [*rounds, []]:
        stack = []
        for op, points, start in items:
            if (stack and op["name"] == "rz" and stack[-1][0]["name"] == "rz"
                    and stack[-1][0]["wires"] == op["wires"]):
                stack[-1][1].extend(points)
            else:
                stack.append((op, points, start))
        removed = set(positions)
        for j in positions:
            changes.append(dict(rule="merge-rz", block=block, originals=stack[j][1],
                                reason="An exact zero Z rotation is the identity.", zero=True))
        items = [item for j, item in enumerate(stack) if j not in removed]
    return items


def _explain(previous, current, stage, origins):
    """Track exact source indices across nested cancellations and adjacent Rz runs."""
    rules = [stage] if isinstance(stage, str) else stage
    result, changes = {}, []
    folds = (kernel(previous, "foldTrace", passes=rules)
             if len(rules) == 1 and rules[0] in FOLD_PASSES and previous != current else None)
    rotations = rules == ["merge-rz"]
    erased = kernel(previous, "erased") if rotations and previous != current else None
    for i, (before, after) in enumerate(zip(previous["blocks"], current["blocks"], strict=True)):
        stack = []
        for j, op in enumerate(before["ops"]):
            points = list(origins[i, j])
            if folds is not None:
                action = folds[i][j]
                start = j
                if action in ("merge", "cancel"):
                    _, left, start = stack.pop()
                    points = left + points
                if action in ("drop", "cancel"):
                    changes.append(dict(rule=rules[0], block=i, originals=points, zero=True,
                                        reason="The exact operator is the identity, including its phase."))
                elif action in ("keep", "merge"):
                    stack.append((op if action == "keep" else None, points, start))
                else:
                    raise Error("unknown folding decision")
                continue
            if stack and not rotations:
                prev = stack[-1][0]
                rule = inverse_rule(prev["name"], prev["wires"], op["name"], op["wires"])
                if rule in rules:
                    _, removed, _ = stack.pop()
                    changes.append(dict(rule=rule, block=i, originals=removed+points,
                                        reason="Adjacent inverse gates cancel."))
                    continue
            stack.append((op, points, j))
        if erased:
            stack = _rotations(stack, erased[i], i, changes)
        for j, ((op, points, start), target) in enumerate(zip(stack, after["ops"], strict=True)):
            if op is None:
                changes.append(dict(rule=rules[0], block=i, instruction=j, originals=points,
                                    reason="Adjacent gates on the same wires add their exact angles."))
            elif op["name"] != target["name"] or op["wires"] != target["wires"]:
                raise Error("rewrite location does not match the reconstructed instruction")
            elif rules == ["merge-rz"] and op["name"] == "rz" and len(points) > len(origins[i, start]):
                changes.append(dict(rule="merge-rz", block=i, instruction=j, originals=points,
                                    reason="Adjacent Z rotations on one wire add their exact angles."))
            result[i, j] = points
        result[i, len(after["ops"])] = origins[i, len(before["ops"])]
    return result, changes


def _advance(before, after, trace, sources):
    """Use the selected kernel permutation for both -g and debug --diff."""
    stage = trace["pass"]
    if stage == "bind":
        return sources, []
    if "origins" in trace:
        old = {b["id"]: [*b["ops"], b["term"]] for b in before["blocks"]}
        result, edits, kept = {}, [], set()
        for block, row in zip(after["blocks"], trace["origins"], strict=True):
            for i, (op, origin) in enumerate(zip([*block["ops"], block["term"]], row, strict=True)):
                label, index = origin
                key = (label, index)
                kept.add(key)
                result[block["id"], i] = sources[key]
                if op != old[label][index] or label != block["id"]:
                    edits.append(dict(rule=stage, block=label, instruction=index, originals=sources[key],
                                      reason="Moved invariant computation." if label != block["id"]
                                      else "Rewrote operands or control transfer."))
        for (label, index), points in sources.items():
            if (label, index) not in kept:
                edits.append(dict(rule=stage, block=label, instruction=index, originals=points,
                                  reason="Removed dead computation or unreachable instruction."))
        return result, edits
    if before["format"] != "llvqm.ir/1":
        from .control_opt import project
        labels = [b["id"] for b in before["blocks"]]
        numbers = {key: i for i, key in enumerate(labels)}
        projected = {(numbers[key], j): points for (key, j), points in sources.items()}
        updated, changes = _advance(project(before), project(after), trace, projected)
        return ({(labels[i], j): points for (i, j), points in updated.items()},
                [dict(edit, block=labels[edit["block"]]) for edit in changes])
    if stage != "group-wires":
        return _explain(before, after, stage, sources)
    result, changes = sources.copy(), []
    for i, order in enumerate(trace["order"]):
        for j, start in enumerate(order):
            result[i, j] = sources[i, start]
            if j != start:
                changes.append(dict(rule=stage, block=i, instruction=j, originals=result[i, j],
                                    reason="Independent gates on disjoint wires can exchange order."))
    return result, changes


@dataclass
class SourceMap:
    origins: dict
    changes: list = field(default_factory=list)

    @classmethod
    def start(cls, ir, sites, changes=()):
        return cls(_origins(ir, sites), list(changes))

    def follow(self, ir, steps, history=None):
        origins, changes = self.origins, self.changes.copy()
        for after, trace in steps:
            origins, edits = _advance(ir, after, trace, origins)
            changes.extend(edits)
            if history is not None:
                history.append(trace)
            ir = after
        return ir, SourceMap(origins, changes)

    def encode(self, ir, artifact, stage, level, *, root=None):
        locations = _locations_after(self.origins, include_origins=True)
        save = _point_encoder(root)
        data = dict(schema=SCHEMA, stage=stage, level=level,
                    artifactSha256=hashlib.sha256(artifact).hexdigest(),
                    ir=ir, hash=digest(ir),
                    locations=_map_locations(locations.values(), save), changes=_map_changes(self.changes, save))
        data["checksum"] = digest(data)
        return (json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode()


def _validate_locations(ir, rows):
    seen = set()
    blocks = {b.get("id", i): b for i, b in enumerate(ir["blocks"])}
    for row in rows:
        i, j = row["block"], row["instruction"]
        if (type(i) is not int or type(j) is not int or i not in blocks
                or not 0 <= j <= len(blocks[i]["ops"]) or (i, j) in seen):
            raise Error("invalid instruction index")
        seen.add((i, j))
        if not isinstance(row["origins"], list) or not row["origins"]:
            raise Error("missing source origin")
        for point in [row, *row["origins"]]:
            if (not isinstance(point["file"], str) or not point["file"]
                    or not isinstance(point.get("text", ""), str)
                    or any(type(point[k]) is not int or point[k] < 1 for k in ("line", "column"))):
                raise Error("invalid source position")
            if "endLine" in point or "endColumn" in point:
                if (any(type(point[k]) is not int or point[k] < 1 for k in ("endLine", "endColumn"))
                        or (point["endLine"], point["endColumn"]) <= (point["line"], point["column"])):
                    raise Error("invalid source range")
            if type(point.get("candidate", False)) is not bool:
                raise Error("invalid source alternative")


def read_info(path, *, expected=None, control_only=False):
    """Validate the companion and the checked IR without running the artifact."""
    path = Path(path)
    info = sidecar(path)
    if not info.exists():
        return None
    try:
        data = _document(info)
        if control_only and data["ir"]["format"] == "llvqm.ir/1":
            return None
        artifact = path.read_bytes()
        if data["artifactSha256"] != hashlib.sha256(artifact).hexdigest():
            raise Error(f"artifact mismatch for {path}")
        if data["stage"] in ("checked", "bound", "llqir", "llcir", "lowered", "ir", "json"):
            if json.loads(artifact) != data["ir"]:
                raise Error("saved IR mismatch")
        ir = expected
        if ir is None:
            if data["ir"]["format"] == "llvqm.ir/2":
                from .core import check
                ir = check(data["ir"], "--llcir2" if path.suffix == ".llcir" else "--llqir2")
            elif data["ir"]["format"] == "llvqm.host-layout/1" and data["stage"] == "executable":
                from .executable import read_index, static_size
                # Only positions are recovered. This view cannot restore a callback.
                ir = data["ir"]
                index = read_index(path)
                calls = [op["out"] for b in ir["blocks"] for op in b["ops"] if op["op"] == "host"]
                labels = {b["id"] for b in ir["blocks"]}
                if (not calls or len(calls) != len(index["hosts"])
                        or set(calls) != {h["out"] for h in index["hosts"]}
                        or ir["entry"] not in labels or len(labels) != len(ir["blocks"])
                        or static_size(ir) != index["staticInstructions"]):
                    raise Error("host layout mismatch")
            else:
                ir = kernel(data["ir"])
        if ir != data["ir"] or digest(ir) != data["hash"]:
            raise Error("circuit mismatch")
        _validate_locations(ir, data["locations"])
        if not isinstance(data["changes"], list) or any(
                not isinstance(edit, dict) or not isinstance(edit.get("rule"), str)
                or not isinstance(edit.get("reason"), str) or not isinstance(edit.get("originals"), list)
                or any(not isinstance(p, dict) for p in edit["originals"]) for edit in data["changes"]):
            raise Error("invalid changes")
        return dict(name=str(path), arguments=[], ir=ir, hash=data["hash"],
                    locations=_map_locations(data["locations"], _load_point),
                    changes=_map_changes(data["changes"], _load_point), stage=data["stage"], level=data["level"])
    except (ValueError, TypeError, LookupError, AttributeError, RecursionError) as exc:
        raise Error(f"invalid debug information in {info}: {exc}. Rebuild with -g") from exc


def saved_map(path, ir):
    data = read_info(path, expected=ir)
    if data is None:
        return SourceMap.start(ir, {})
    sites = {(p["block"], p["instruction"]): p for p in data["locations"]}
    return SourceMap.start(ir, sites, data["changes"])
