"""Logical pass policy and decision records shared by both IR versions."""
from dataclasses import dataclass
import json

from .core import (CANCELLATIONS, Error, FOLD_PASSES, PASSES, _bind_step, _group_step,
                   _score, default_passes, digest, inverse_rule, optimize, trace_steps)
from .debug_info import SourceMap, _advance, stored_changes
from .diagnostics import Diagnostic, emit
from .metrics import static_size

LEVELS = (0, 1, 2, 3, "g", "s", "z")
GROUP = "group-wires"
ANGLE_PASSES = (*FOLD_PASSES, "merge-rz")
BIND_FIRST = "Bind all dyadic angles first to preserve operand constraints."


@dataclass(frozen=True)
class Options:
    """An explicit ordered pipeline or last-wins overrides of the level policy."""
    passes: tuple | None = None
    overrides: tuple = ()
    applied: bool = False
    missed: bool = False

    @property
    def requested(self):
        return self.passes is not None or bool(self.overrides)

    @property
    def reporting(self):
        return self.applied or self.missed

    def label(self, level):
        if self.passes is not None:
            return "--passes=" + ",".join(self.passes)
        return f"-O{level}" if level is not None else "default passes"

    def resolve(self, ir, level):
        symbolic = ir["params"] and (ir["coefficients"]["name"] or "").startswith("llvqm.dyadic/")
        if self.passes is not None:
            if self.overrides or level is not None:
                raise Error("choose --passes or an optimization level and individual pass flags")
            if symbolic and any(p in ANGLE_PASSES for p in self.passes):
                raise Error(BIND_FIRST)
            return list(self.passes), False, {}
        flags = dict(self.overrides)
        for name in flags:
            if name not in (*PASSES, GROUP):
                raise Error(f"unknown optimization pass {name!r}")
        if level is not None and level not in LEVELS:
            raise Error(f"unknown quantum optimization level {level}")
        available = default_passes(ir)
        deferred = {}
        rules = []
        # Preserve the existing order and locations of level-based edits,
        # then fold remaining phases, rotations and nested inverse pairs.
        order = PASSES if level is None else (*CANCELLATIONS, "merge-rz", *FOLD_PASSES)
        disabled = {name for name, enabled in flags.items() if not enabled}
        overlap = {"fold-phase": {"z", "cz", "s", "t"}, "fold-rotations": {"merge-rz"},
                   "fold-nested": {*CANCELLATIONS, "merge-rz", "fold-phase", "fold-rotations"}}
        for name in order:
            default = level != 0 and (level != 1 or name in CANCELLATIONS)
            if not flags.get(name, default):
                if default:
                    deferred[name] = "Disabled by the individual pass flag."
                continue
            if level == "g":
                rules.append(name)
                continue
            if symbolic and name in ANGLE_PASSES:
                deferred[name] = BIND_FIRST
                continue
            if name not in flags and disabled.intersection(overlap.get(name, ())):
                deferred[name] = "An overlapping rule was explicitly disabled."
                continue
            if name not in available:
                if flags.get(name):
                    raise Error(f"unsupported optimization pass '{name}' for this coefficient model")
                continue
            rules.append(name)
        group = flags.get(GROUP, level in (3, "z"))
        if not group and level in (3, "z"):
            deferred[GROUP] = "Disabled by the individual pass flag."
        return rules, group, deferred


def steps(ir, level, bindings, *, record, tune, options, log=None):
    """Yield accepted rewrites only. Report a rejected proposal at the comparison."""
    if bindings:
        ir, event = _bind_step(ir, bindings, record=record)
        yield ir, event
    if level == 0 and not options.requested:
        return
    passes, group, deferred = options.resolve(ir, level)
    if log:
        log.deferred(ir, deferred)
    if level == "g":
        if log:
            log.preserve(ir, passes, group)
        return

    def simplify(source):
        if passes:
            if record:
                yield from trace_steps(source, passes)
            else:
                yield optimize(source, passes), None

    for ir, event in simplify(ir):
        yield ir, event
    if not group:
        return

    # A strict improvement is required at each of at most three rounds.
    # For Oz the initial incumbent is precisely the Os result.
    size = level in ("s", "z")
    score = static_size if size else lambda graph: _score(graph, tune)
    for _ in range(3):
        grouped, permutation = _group_step(ir, record=record)
        if grouped == ir:
            if log:
                log.reject(ir, "No independent grouping changes the gate order.")
            break
        following = list(simplify(grouped))
        candidate = following[-1][0] if following else grouped
        if score(candidate) >= score(ir):
            if log:
                label = "static instruction count" if size else "selected cost"
                log.reject(ir, f"Grouping does not improve the {label}. Keep the earlier result.",
                           permutation, candidate)
            break
        yield grouped, permutation
        yield from following
        ir = candidate


def _cost(ir):
    if ir["format"] == "llvqm.ir/1":
        from .metrics import metrics
    else:
        from .control_opt import metrics
    data = metrics(ir)
    return dict(gates=data["gates"], depth=data["path_depth_bound"], staticInstructions=static_size(ir))


def _locations(ir):
    for n, b in enumerate(ir["blocks"]):
        yield b.get("id", n), b["ops"]


def _kind(op):
    if "op" in op:
        return op["op"]
    return op["name"] if op["name"] in ("measure", "barrier", "reset") else "gate"


def _pairs(ir):
    """Candidates at this pass boundary, with any intervening hard fences."""
    for label, ops in _locations(ir):
        left = None
        for right, op in enumerate(ops):
            if _kind(op) != "gate":
                continue
            if left is not None:
                prev = ops[left]
                rule = inverse_rule(prev["name"], prev["wires"], op["name"], op["wires"])
                if not rule and prev["wires"] == op["wires"]:
                    if prev["name"] == op["name"] == "rz":
                        rule = "merge-rz"
                    elif prev["name"] == op["name"] and op["name"] in ("rx", "ry", "crx", "cry", "crz"):
                        rule = "fold-rotations"
                    elif prev["name"] == op["name"] and op["name"] in ("p", "cp", "gphase", "s", "t"):
                        rule = "fold-phase"
                if rule:
                    yield rule, label, left, right, [_kind(x) for x in ops[left+1:right]]
            left = right


class Log:
    """Pair decisions with the exact selected pass snapshots and their origins."""

    def __init__(self, ir, info, options):
        self.options = options
        self.info = info or SourceMap.start(ir, {})
        self.trace = []
        self.decisions = []
        self.cost = _cost(ir)
        self.initial = self.cost
        self.hash = digest(ir)

    def _points(self, label, start, end):
        return [p for j in range(start, end+1) for p in self.info.origins[label, j]]

    def _record(self, name, reason, points, *, outcome="missed", after=None, event=None, candidate=None,
                explicit_stop=False):
        row = {"pass": name, "outcome": outcome, "reason": reason, "originals": points,
               "before": self.cost, "after": after or self.cost,
               "input": self.hash, "output": event["after"] if event else self.hash}
        if event:
            row["step"] = len(self.trace)
        if candidate:
            row["candidate"] = _cost(candidate)
        self.decisions.append(row)
        if explicit_stop or (self.options.applied if outcome == "applied" else self.options.missed):
            self._emit(row)

    @staticmethod
    def _emit(row):
        a, b = row["before"], row["after"]
        depth = (f"{a['depth']} -> {b['depth']}" if a["depth"] is not None
                 else "unknown (cyclic control flow)")
        text = (f"{row['outcome']} {row['pass']}: {row['reason']} "
                f"Gates {a['gates']} -> {b['gates']}, depth {depth}, "
                f"static instructions {a['staticInstructions']} -> {b['staticInstructions']}.")
        points = [p for p in row["originals"] if "line" in p]
        context = {k: row[k] for k in ("pass", "outcome", "before", "after")}
        context["stage"] = "optimize"
        if row["originals"]:
            context.update({k: row["originals"][0][k] for k in ("block", "instruction")})
            context["instructions"] = [p["instruction"] for p in row["originals"]]
            if not points and len(row["originals"]) > 1:
                text += " Original instructions " + ", ".join(map(str, context["instructions"])) + "."
        emit(Diagnostic(text, "llvqm.opt." + row["outcome"], "note", points, context=context))

    def deferred(self, ir, rules):
        if not rules:
            return
        for name, label, left, right, _ in _pairs(ir):
            if name in rules:
                self._record(name, rules[name], self._points(label, left, right))
        if GROUP in rules:
            self.reject(ir, rules[GROUP])

    def preserve(self, ir, passes, group):
        reason = "-Og preserves every checked IR stop and its execution order."
        seen = set()
        flags = dict(self.options.overrides)
        for name, label, left, right, fences in _pairs(ir):
            if name in passes:
                message = reason if not fences else reason + " " + self._fence_reason(fences)
                self._record(name, message, self._points(label, left, right), explicit_stop=flags.get(name))
                seen.add(name)
        for name, enabled in flags.items():
            if enabled and name not in seen and name in passes:
                self._record(name, reason, [], explicit_stop=True)
        if group:
            self.reject(ir, reason, explicit_stop=True)

    def reject(self, ir, reason, permutation=None, candidate=None, *, explicit_stop=False):
        points = []
        if permutation:
            for (label, _), order in zip(_locations(ir), permutation["order"], strict=True):
                for j, start in enumerate(order):
                    if j != start:
                        points.extend(self.info.origins[label, start])
        if not points:
            points = next((self.info.origins[k, j] for k, ops in _locations(ir)
                           for j, op in enumerate(ops) if _kind(op) == "gate"),
                          next(iter(self.info.origins.values()), []))
        self._record(GROUP, reason, points, candidate=candidate, explicit_stop=explicit_stop)

    @staticmethod
    def _fence_reason(fences):
        return "Cannot cross " + ", ".join(dict.fromkeys(fences)) + " between the two gates."

    def accept(self, before, after, event):
        if self.hash != event["before"]:
            raise Error("optimization decision is out of order")
        stage = event["pass"]
        rules = [stage] if isinstance(stage, str) else stage
        for name, label, left, right, fences in _pairs(before):
            if fences and name in rules:
                self._record(name, self._fence_reason(fences), self._points(label, left, right))
        origins, edits = _advance(before, after, event, self.info.origins)
        cost = _cost(after)
        for edit in edits:
            self._record(edit["rule"], edit["reason"], edit["originals"],
                         outcome="applied", after=cost, event=event)
        self.info = SourceMap(origins, self.info.changes + edits)
        self.hash, self.cost = event["after"], cost
        self.trace.append(event)

    def files(self, *, root=None):
        def data(value):
            return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()
        return {"opt-info.json": data(dict(schema="llvqm.opt-info/1", before=self.initial,
                                          after=self.cost, decisions=stored_changes(self.decisions, root))),
                "opt-trace.json": data(self.trace)}


def run(ir, level, *, bindings=(), info=None, options=Options(), tune="generic"):
    """Record decisions even for non-debug builds and print only requested kinds."""
    log = Log(ir, info, options)
    for after, event in steps(ir, level, bindings, record=True, tune=tune, options=options, log=log):
        log.accept(ir, after, event)
        ir = after
    return ir, log
