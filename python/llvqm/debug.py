"""Replay a single local execution. Keep one bounded pre-instruction view."""
from copy import deepcopy

from .build import _input
from .core import Error, digest, kernel, samples_for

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

    def record(self):
        return deepcopy(dict(schema="llvqm.debug/1", input=self._input, bindings=self._bindings,
                             samples=self._samples, result=self._result, events=self._events,
                             cursor=self._cursor, state=self._state))

    @classmethod
    def replay(cls, record, *, max_qubits=20, max_amplitudes=256):
        """Use a recorded IR only. Never open or evaluate the recorded source path."""
        if record["schema"] != "llvqm.debug/1":
            raise Error("unexpected debugging schema")
        src = record["input"]
        if digest(src["ir"]) != src["hash"]:
            raise Error("replay input mismatch")
        session = cls(src["ir"], record["samples"], bindings=record["bindings"],
                      max_qubits=max_qubits, max_amplitudes=max_amplitudes)
        session._input = deepcopy(src)
        session._sites = _locations(session._input)
        _annotate(session._events, session._sites)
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
    for i, (real, imag) in enumerate(state["amplitudes"], state["offset"]):
        if real or imag:
            rows.append(f"    [{i}]  {real} {imag:+}i")
    if state["truncated"]:
        rows.append("  Partial state. Use --offset and --max-amplitudes to change the range.")
    bits = "".join("1" if b else "0" for b in record["result"]["bits"])
    rows.append(f"  Replayed output  {bits}")
    return "\n".join(rows)
