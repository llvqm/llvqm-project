"""Replay a single local execution. Keep one bounded pre-instruction view."""
from copy import deepcopy

from .build import _input
from .core import Error, FOLD_PASSES, digest, inverse_rule, kernel, samples_for

KINDS = ("gate", "barrier", "measure", "reset", "branch", "jump", "return")


def _natural(n, label):
    if type(n) is not int or n < 0:
        raise Error(f"expected a nonnegative {label}")
    return n


def _pairs(bindings):
    pairs = [list(item) for item in (bindings.items() if isinstance(bindings, dict) else bindings)]
    if any(len(pair) != 2 or not all(isinstance(v, str) and v for v in pair) for pair in pairs):
        raise Error("expected parameter and exact angle string pairs")
    return pairs


def _observe(ir, samples, bindings, max_qubits, cursor=0, limit=0, offset=0):
    try:
        return kernel(ir, "observe", samples=samples, bindings=bindings, maxQubits=max_qubits,
                      cursor=cursor, maxAmplitudes=limit, amplitudeOffset=offset)
    except Error as exc:
        if "invalid draw" in str(exc):
            raise Error(f"missing replay sample at index {len(samples)} (include resets)") from exc
        raise


def _locations(src):
    return {(row["block"], row["instruction"]): dict(row) for row in src["locations"]}


def _annotate(events, sites):
    for event in events:
        key = event["block"], event["instruction"]
        if key in sites:
            event["source"] = sites[key]
    return events


class Debugger:
    """Step through the recorded path. Every move replays the same validated input."""

    def __init__(self, source, samples=None, *, entry=None, fmt=None, paths=(), bindings=(),
                 seed=0, max_qubits=20, max_amplitudes=256, offset=0):
        self._input = _input(source, entry, fmt, paths)
        self._sites = _locations(self._input)
        self._samples = samples_for(self._input["ir"], samples, seed)
        self._bindings = _pairs(bindings)
        self._max_qubits = _natural(max_qubits, "qubit limit")
        self._limit = _natural(max_amplitudes, "amplitude limit")
        self._offset = _natural(offset, "amplitude offset")
        self._events = None
        self.seek(0)

    @property
    def events(self):
        return deepcopy(self._events)

    @property
    def result(self):
        return deepcopy(self._result)

    @property
    def cursor(self):
        return self._cursor

    @property
    def current(self):
        return deepcopy(dict(event=self._events[self._cursor], state=self._state))

    def seek(self, index, *, offset=None):
        """Return the pre-instruction state. The return event shows the final state."""
        _natural(index, "step")
        if self._events is not None and index >= len(self._events):
            raise Error("step outside execution path")
        offset = self._offset if offset is None else _natural(offset, "amplitude offset")
        data = _observe(self._input["ir"], self._samples, self._bindings, self._max_qubits,
                        index, self._limit, offset)
        events = _annotate(data["events"], self._sites)
        if self._events is not None and (self._events != events or self._result != data["result"]):
            raise Error("replay diverged from the recorded execution")
        self._result, self._events = data["result"], events
        self._state, self._cursor, self._offset = data["state"], index, offset
        return self.current

    def step(self, count=1):
        return self.seek(self._cursor + _natural(count, "step count"))

    def back(self, count=1):
        return self.seek(self._cursor - _natural(count, "step count"))

    def until(self, kind=None, *, wire=None, line=None, occurrence=1, include_current=False):
        """Search forward on this path for the nth matching event."""
        if kind is not None and kind not in KINDS:
            raise Error("unknown breakpoint kind")
        if not _natural(occurrence, "occurrence"):
            raise Error("occurrence starts at one")
        if wire is not None:
            _natural(wire, "wire")
        if line is not None and not _natural(line, "source line"):
            raise Error("source lines start at one")
        for row in self._events[self._cursor + int(not include_current):]:
            if kind is not None and row["kind"] != kind:
                continue
            if wire is not None and wire not in row.get("wires", []):
                continue
            if line is not None and line != row.get("source", {}).get("line"):
                continue
            occurrence -= 1
            if not occurrence:
                return self.seek(row["index"])
        raise Error("no matching breakpoint on this execution path")

    def compare(self, *, passes=None, stages=(), jit=False):
        """Compare adjacent stages and optionally the ORC path at each stage."""
        return _compare(self, passes, stages, jit)

    def record(self):
        return deepcopy(dict(schema="llvqm.debug/1", input=self._input, bindings=self._bindings,
                             samples=self._samples, result=self._result, events=self._events,
                             cursor=self._cursor, state=self._state))

    @classmethod
    def _from_input(cls, src, samples, **options):
        if (not isinstance(src, dict) or not isinstance(src.get("ir"), dict)
                or digest(src["ir"]) != src.get("hash")):
            raise Error("replay input mismatch")
        session = cls(src["ir"], samples, **options)
        if digest(session._input["ir"]) != src["hash"]:
            raise Error("replay input mismatch")
        session._input = deepcopy(src)
        session._sites = _locations(session._input)
        _annotate(session._events, session._sites)
        return session

    @classmethod
    def replay(cls, record, *, max_qubits=20, max_amplitudes=256):
        """Use a recorded IR only. Never open or evaluate the recorded source path."""
        if record["schema"] != "llvqm.debug/1":
            raise Error("unexpected debugging schema")
        src = record["input"]
        session = cls._from_input(src, record["samples"], bindings=record["bindings"],
                                  max_qubits=max_qubits, max_amplitudes=max_amplitudes)
        if digest(session._events) != digest(record["events"]) or digest(session.result) != digest(record["result"]):
            raise Error("recorded execution mismatch")
        session.seek(record["cursor"], offset=record["state"]["offset"])
        return session

def describe(record):
    step, state = record["events"][record["cursor"]], record["state"]
    src = step.get("source")
    pos = f'block {step["block"]}, instruction {step["instruction"]}'
    if src:
        pos = f'{src["file"]}:{src["line"]}:{src["column"]}  ({pos})'
    kind = step["kind"]
    name = step.get("name", kind)
    wires = ", ".join(f"q{q}" for q in step.get("wires", ()))
    rows = [f'Step {step["index"]} of {len(record["events"])-1}  {name} {wires}  {pos}']
    if src and "text" in src:
        rows.append("  " + src["text"].strip())
    if kind in ("measure", "reset"):
        rows.append(f'  P(1) {step["p1"]}  sample[{step["draws"]}] {step["sample"]}  '
                    f'bit {int(step["bit"])}')
    if kind == "branch":
        rows.append(f'  result[{step["slot"]}] = {int(step["bit"])} → block {step["next"]}')
    if kind == "jump":
        rows.append(f'  → block {step["next"]}')
    if kind == "gate" and step["angles"]:
        rows.append("  Radians " + ", ".join(step["angles"]))
    rows.append(f'  Before step  {state["draws"]} draws  '
                f'{len(state["amplitudes"])}/{state["amplitudeCount"]} amplitudes')
    qubits = record["input"]["ir"]["qubits"]
    rows.append("  Basis states are written with q0 on the right.")
    for i, (real, imag) in enumerate(state["amplitudes"], state["offset"]):
        if real or imag:
            bits = format(i, f"0{qubits}b") if qubits else ""
            rows.append(f"    [{i}]  |{bits}⟩  {real} {imag:+}i")
    if state["truncated"]:
        rows.append("  Partial state. Use --offset and --max-amplitudes to change the range.")
    bits = "".join("1" if b else "0" for b in record["result"]["bits"])
    rows.append(f"  Replayed output  {bits}")
    return "\n".join(rows)


def _observable(events):
    return [e for e in events if e["kind"] not in ("gate", "barrier")]


def _mismatch(index, expected, actual, fields):
    # Numerical evidence can suggest a boundary crossing, never its unique cause.
    near = False
    if (expected and actual and expected.get("kind") in ("measure", "reset")
            and actual.get("kind") == expected["kind"] and "bit" in fields
            and expected["sample"] == actual["sample"] and expected["wire"] == actual["wire"]):
        near = all(abs(e["sample"]-e["p1"]) <= 1e-12 for e in (expected, actual))
    return dict(observation=index, fields=fields, expected=expected, actual=actual,
                possibleRounding=near)


def difference(reference, other):
    """Find the earliest unequal observation under a fixed list of samples."""
    from itertools import zip_longest
    a, b = (_observable(run["events"]) for run in (reference, other))
    for i, (x, y) in enumerate(zip_longest(a, b)):
        if not x or not y or x["kind"] != y["kind"]:
            return _mismatch(i, x, y, ["kind"])
        keys = ["block", "draws"]
        if x["kind"] in ("measure", "reset"):
            keys += ["slot", "wire", "sample", "bit"]
        elif x["kind"] == "branch":
            keys += ["slot", "bit", "next"]
        elif x["kind"] == "jump":
            keys += ["next"]
        else:
            keys += ["bits"]
        changed = [key for key in keys if x[key] != y[key]]
        if "p1" in x and abs(x["p1"] - y["p1"]) > 1e-12:
            changed.append("p1")
        if changed:
            return _mismatch(i, x, y, changed)
    changed = [k for k in ("bits", "draws", "measurements", "path")
               if reference["result"][k] != other["result"][k]]
    if changed:
        return _mismatch(len(a), reference["result"], other["result"], changed)
    return None


def _origins(ir, sites):
    return {(i, j): [sites.get((i, j), dict(block=i, instruction=j))]
            for i, block in enumerate(ir["blocks"]) for j in range(len(block["ops"])+1)}


def _locations_after(origins):
    return {key: points[0] for key, points in origins.items()
            if len(points) == 1 and "line" in points[0]}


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


def _edits(before, after, origins):
    """Explain user-supplied stages conservatively. No equivalence is implied."""
    from itertools import zip_longest
    changes = []
    for i, (left, right) in enumerate(zip_longest(before["blocks"], after["blocks"])):
        if left is None or right is None:
            changes.append(dict(rule="external", block=i, originals=[],
                                reason="The supplied stage changes the block count."))
            continue
        a, b = left["ops"], right["ops"]
        if a != b:
            start = 0
            while start < min(len(a), len(b)) and a[start] == b[start]:
                start += 1
            stop = 0
            while stop < min(len(a), len(b))-start and a[-stop-1] == b[-stop-1]:
                stop += 1
            points = [p for j in range(start, len(a)-stop) for p in origins[i, j]]
            changes.append(dict(rule="external", block=i, instruction=start, originals=points,
                                original=a[start:len(a)-stop], replacement=b[start:len(b)-stop],
                                reason="The supplied stage changes this instruction range."))
        fields = ["test", "one", "zero", "output"]
        if any(left[k] != right[k] for k in fields):
            changes.append(dict(rule="external", block=i, instruction=len(a),
                                originals=origins[i, len(a)],
                                original={k: left[k] for k in fields},
                                replacement={k: right[k] for k in fields},
                                reason="The supplied stage changes the terminator."))
    return changes


def _findings(row, expected, actual, comparison):
    mismatch = difference(expected, actual)
    if mismatch is None:
        return None
    # Restrict suspects to visited blocks up to the first divergence.
    visited = set()
    for run in (expected, actual):
        for event in _observable(run["events"])[:mismatch["observation"]+1]:
            visited.add(event["block"])
    candidates = [change for change in row["changes"] if change["block"] in visited]
    if comparison == "Lean vs JIT":
        candidates = []
    if mismatch["possibleRounding"]:
        summary = "A draw lies near both probability thresholds. Floating-point rounding may contribute."
    elif comparison == "Lean vs JIT":
        summary = "The two local executors disagree for this stage."
    elif len(candidates) == 1:
        summary = "One changed region lies on the observed path. Causation is unconfirmed."
    elif candidates:
        summary = "Several changes occurred on this path. The replay isolates the stage only."
    else:
        summary = "The replay isolates the observation but no individual rewrite."
    return dict(stage=row["name"], stageIndex=row["index"], comparison=comparison,
                candidates=candidates, explanation=summary, **mismatch)


def _compare(session, passes, stages, jit):
    from .core import trace_steps
    from .qir import observe as observe_jit

    records = []
    first = None
    previous = None
    ir = session._input["ir"]
    sources = _origins(ir, session._sites)

    def inspect(name, graph, origins, changes, trace=None):
        nonlocal first, previous
        sites = _locations_after(origins)
        bindings = [pair for pair in session._bindings if pair[0] in graph["params"]]
        if previous is None:
            lean = dict(result=session.result, events=_observable(session.events))
        else:
            lean = _observe(graph, session._samples, bindings, session._max_qubits)
            lean = dict(result=lean["result"], events=_annotate(_observable(lean["events"]), sites))
        row = dict(index=len(records), name=name, hash=digest(graph), lean=lean,
                   trace=trace, changes=changes, mismatches=[])
        if previous is not None:
            issue = _findings(row, previous, lean, "previous vs current")
            if issue:
                row["mismatches"].append(issue)
        if jit:
            numeric = kernel(graph, "lower", bindings=bindings)
            row["jit"] = observe_jit(numeric, session._samples, session._max_qubits)
            _annotate(row["jit"]["events"], sites)
            issue = _findings(row, lean, row["jit"], "Lean vs JIT")
            if issue:
                row["mismatches"].append(issue)
        if first is None and row["mismatches"]:
            first = row["mismatches"][0]
        previous = lean
        records.append(row)

    inspect("input", ir, sources, [])
    for after, trace in trace_steps(ir, passes):
        stage = trace["pass"]
        sources, changes = _explain(ir, after, stage, sources)
        inspect(stage if isinstance(stage, str) else " + ".join(stage), after, sources, changes, trace)
        ir = after
    for label, source in stages:
        src = _input(source, None, None, ())
        after = src["ir"]
        changes = _edits(ir, after, sources)
        sites = _locations(src)
        future = _origins(after, sites)
        if not sites:
            # Preserve corresponding measurements from a supplied IR by their unique slots.
            points = {op["slot"]: sources[i, j] for i, b in enumerate(ir["blocks"])
                      for j, op in enumerate(b["ops"]) if op["name"] == "measure"}
            for i, block in enumerate(after["blocks"]):
                if i < len(ir["blocks"]) and block == ir["blocks"][i]:
                    for j in range(len(block["ops"])+1):
                        future[i, j] = sources[i, j]
                    continue
                for j, op in enumerate(block["ops"]):
                    if op["name"] == "measure" and op["slot"] in points:
                        future[i, j] = points[op["slot"]]
        inspect(label, after, future, changes)
        ir, sources = after, future
    return dict(schema="llvqm.comparison/1", matches=first is None, first=first,
                stages=records, scope="one sampled path", probabilityTolerance=1e-12)


def describe_comparison(report):
    heading = f'{len(report["stages"])} stages on one sampled path'
    issue = report["first"]
    if not issue:
        return heading + ". All observed results match."
    rows = [heading, f'First mismatch at stage {issue["stageIndex"]} ({issue["stage"]}), '
            f'observation {issue["observation"]}  {issue["comparison"]}']
    for label, key in (("Expected", "expected"), ("Observed", "actual")):
        event = issue[key]
        if not event:
            rows.append(f"{label}  missing event")
            continue
        point = event.get("source")
        where = (f'{point["file"]}:{point["line"]}' if point else
                 f'block {event.get("block", "?")}, instruction {event.get("instruction", "?")}')
        detail = ", ".join(f'{k}={event.get(k)}' for k in issue["fields"])
        rows.append(f'{label}  {where}  {event.get("kind", "result")}  {detail}')
    rows.append(issue["explanation"])
    for change in issue["candidates"]:
        positions = [str(p["line"]) for p in change["originals"] if "line" in p]
        site = f'lines {", ".join(positions)}' if positions else f'block {change["block"]}'
        rows.append(f'  {site}  {change["reason"]}')
    return "\n".join(rows)
