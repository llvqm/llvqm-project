"""Eligibility and entry selection for frozen, ABI-checked objects."""
import json
from pathlib import Path
import re

from . import core
from .diagnostics import position
from .driver import report
from .inspection import Source, run_lean


def _stage_inputs(modules, stages):
    """Keep the two Lean import graphs separate in an LLQ 1 → LLQ 2 link.
    The index only chooses the graph. Its ABI, imports, selected expression
    and output circuit are checked again within that graph."""
    from .objects import _indexed_object
    if not stages or len(modules) < 2:
        return None
    modes, controls, declarations = {}, set(), set()
    for name, path in modules:
        obj = _indexed_object(path)
        mode = obj.index["dialect"] if obj else "llq1"
        if name in modes:
            raise core.Error(f"duplicate input module {name}")
        modes[name] = mode
        if mode == "llq2":
            controls.update(d["name"] for d in obj.index["controls"])
        elif mode == "llq1" and obj:
            declarations.update(d["name"] for d in obj.index["declarations"])
    if set(modes.values()) - {"lean"} != {"llq1", "llq2"}:
        return None
    prefix = [m for m in modules if modes[m[0]] != "llq2"]
    main = [m for m in modules if modes[m[0]] != "llq1"]
    groups = []
    for expr in stages:
        head = expr.lstrip("( \t\n").partition(")")[0].split()
        target = head[0].removeprefix("_root_.") if head else ""
        if target in controls and target in declarations:
            raise core.Error(f"ambiguous stage '{target}' in LLQ 1 and LLQ 2")
        groups.append(main if target in controls else prefix)
    if prefix not in groups:
        raise core.Error("a mixed link must select an LLQ 1 stage before the LLQ 2 entry")
    return [*groups, main]


def selections(modules, stages, entry, paths, session, warnings):
    """Keep single entries, general expressions and effectful imports independent."""
    names = [*stages, entry]
    groups = _stage_inputs(modules, stages)
    for i, name in enumerate(names):
        sites = {} if session.track or warnings else None
        selected = core.link_objects(groups[i] if groups else modules, name, paths, session=session,
                                     locations=sites, together=names if i == 0 and stages and not groups else ())
        if isinstance(selected, list):
            yield from selected
            return
        yield selected, sites


def plain_objects(rows, *, control=False):
    """Do not bypass initializers or imports of ordinary .olean dependencies."""
    objects = {tuple(r["module"]): r for r in rows if r["kind"] != "sdk"}
    allowed = set(objects) | {("Init",), ("LLVQM",)}
    if control:
        allowed.add(("LLVQM", "Control", "Frontend"))
    for row in objects.values():
        if (row["kind"] != "oq" or not row.get("plain") or not row["index"]
                or any(tuple(dep) not in allowed for dep in row["imports"])):
            return []
    return list(objects.values())


def eligible(names, graph, abi):
    if not all(n and re.fullmatch(r"[a-zA-Z]\w*(?:\.[a-zA-Z]\w*)*", n, re.ASCII) for n in names):
        return False
    if not plain_objects(graph["modules"]):
        return False
    circuits = {d["name"] for item in abi["objects"] if item["index"]["dialect"] == "llq1"
                for d in item["index"]["declarations"] if d["type"].startswith("LLVQM.Circuit ")}
    return all(name in circuits for name in names)


class NamedEntries(Source):
    """Each successful emit moves its result before the next one starts.
    A failed #eval points at the first unfinished selection. Never rerun it.
    """
    def __init__(self, source, names, target):
        super().__init__(**vars(source))
        self.names = names
        self.outputs = [Path(f"{target}.{i}") for i in range(len(names))]
        self.lines = {}

    def input(self):
        lines = [self.body, "#eval show IO Unit from do",
                 "  let __move : String → IO Unit := fun suffix => do",
                 '    for key in ["LLVQM_OUTPUT", "LLVQM_SOURCE_MAP"] do',
                 "      if let some path ← IO.getEnv key then IO.FS.rename path (path ++ suffix)"]
        for i, name in enumerate(self.names):
            self.lines[len(lines) + self.body.count("\n") + 1] = i
            lines.extend([f"  LLVQM.emitEntry ({name})", f'  __move ".{i}"'])
        return "\n".join(lines) + "\n"

    def point(self, line, column, endLine=None, endColumn=None, **_):
        i = self.lines.get(line)
        if i is None:
            i = next((j for j, p in enumerate(self.outputs) if not p.exists()), 0)
        text = self.names[i]
        return position("--entry", 1, 1, 1, len(text) + 1, source=text)

    def run(self, command, env, session):
        report("qlink", "shared Lean import", *self.names)
        body = self.input()
        if session.temps:
            session.temps.lean(body)
        run_lean(command, body, env, self)
        result = []
        for i, target in enumerate(self.outputs):
            ir = core.kernel(json.loads(target.read_bytes()), "check")
            sites = None
            if "LLVQM_SOURCE_MAP" in env:
                path = Path(f"{env['LLVQM_SOURCE_MAP']}.{i}")
                sites = core._source_sites(ir, self, json.loads(path.read_bytes()))
            result.append((ir, sites))
        return result
