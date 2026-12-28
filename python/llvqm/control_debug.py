"""Version 2 breakpoints on a live portable shot or a recorded native path.

Never launch an executable named on the debug command line. The host view
contains positions for real calls but cannot reconstruct the callbacks.
"""
from pathlib import Path

from .artifacts import strict_json
from .control import ControlSession
from .core import Error
from .debug_info import _points, matches_file, read_info, sidecar
from .executable import read_index


def _event(b, i, hosts):
    if i == len(b["ops"]):
        kind = b["term"]["op"]
        return dict(kind="branch" if kind == "br" else kind)
    op = b["ops"][i]
    kind = op["op"]
    if kind in ("gate", "barrier"):
        return dict(kind=kind, **{k: op[k] for k in ("name", "wires", "angles") if k in op})
    if kind in ("measure", "reset"):
        return dict(kind=kind, wires=[op["wire"]])
    if kind == "host":
        return dict(kind="host", out=op["out"], name=hosts[op["out"]])
    return dict(kind="compute", op=kind, out=op["out"])


def _recorded(path, ir, blocks, events):
    # A --session stream is cumulative. Inspect the last observation only.
    with Path(path).open("rb") as f:
        last = None
        for line in f:
            if line.strip():
                last = line
    result = strict_json(last or b"{}")
    if not isinstance(result, dict) or not isinstance(result.get("events"), list) or not result["events"]:
        raise Error("expected a shot observation with --trace-limit N")
    # The recorded plan contains the kernel's binary64 realizations. Keep
    # symbolic expressions for display, but compare the exact recorded text
    # against that same lowering, once per build even on a cyclic trace.
    numeric = {}
    if any(e.get("angles") for e in events.values()):
        from .control_opt import gate_kernel
        lowered = gate_kernel(ir, "lower")
        numeric = {(b["id"], i): op["angles"]
                   for b, lowered_block in zip(ir["blocks"], lowered["blocks"], strict=True)
                   for i, op in enumerate(lowered_block["ops"]) if op["angles"]}
    key = (ir["entry"], 0)
    for index, actual in enumerate(result["events"]):
        if not isinstance(actual, dict) or key not in events:
            raise Error(f"unexpected recorded event at step {index}")
        event = events[key]
        expected = dict(event, index=index)
        if key in numeric:
            expected["angles"] = numeric[key]
        if event["kind"] == "host":
            del expected["name"]  # Recovered from the checked index via out.
        if any(actual.get(k) != v for k, v in expected.items()):
            raise Error(f"recorded event disagrees with the debug map at step {index}")
        yield dict(actual, **event)
        label, i = key
        b = blocks[label]
        if i < len(b["ops"]):
            key = label, i+1
        elif event["kind"] in ("branch", "jump"):
            if event["kind"] == "branch" and type(actual.get("bit")) is not bool:
                raise Error(f"missing recorded branch condition at step {index}")
            edge = "edge" if event["kind"] == "jump" else "one" if actual["bit"] else "zero"
            key = b["term"][edge]["target"], 0
            if actual.get("next") != key[0]:
                raise Error(f"recorded control edge mismatch at step {index}")
        else:
            key = None


def _matches(a, event, source):
    if a.kind and a.kind != event["kind"]:
        return False
    if a.wire is not None and a.wire not in event.get("wires", []):
        return False
    if a.line is None and a.file is None:
        return True
    return any((a.line is None or a.line == p["line"]) and matches_file(a.file, p)
               for p in _points(source))


def stop(a):
    """Return a pre-instruction observation, without executing beyond a live stop."""
    if (a.input == "-" or a.fmt or Path(a.input).suffix in (".llq", ".llc", ".oq")
            or not sidecar(a.input).is_file()):
        return None
    info = read_info(a.input, control_only=True)
    if info is None:
        return None
    if a.entry or a.diff or a.jit or a.against or a.level is not None or a.passes is not None:
        raise Error("debug a selected version 2 program directly. Apply optimization flags when building it.")
    ir = info["ir"]
    hosts = {}
    if ir["format"] == "llvqm.host-layout/1":
        if not a.events:
            raise Error("supply --events FILE from a trusted run with --trace-limit N to inspect host calls")
        hosts = {h["out"]: h["name"] for h in read_index(a.input)["hosts"]}
    blocks = {b["id"]: b for b in ir["blocks"]}
    events = {(key, i): dict(block=key, instruction=i, **_event(b, i, hosts))
              for key, b in blocks.items() for i in range(len(b["ops"])+1)}
    sites = {(p["block"], p["instruction"]): p for p in info["locations"]}
    matches = {k for k, e in events.items() if _matches(a, e, sites.get(k))}
    if not matches:
        for edit in info["changes"]:
            if (a.line and "instruction" not in edit
                    and any(p.get("line") == a.line and matches_file(a.file, p)
                            for p in edit["originals"])):
                raise Error(f"optimization removed an operation on line {a.line} ({edit['rule']}). {edit['reason']}")
        raise Error("no matching breakpoint in this control program")

    def record(event, state):
        key = event["block"], event["instruction"]
        if key in sites:
            event = dict(event, source=sites[key])
        return dict(schema="llvqm.control-stop/1", cursor=event["index"], event=event, state=state)

    remaining = a.occurrence
    if a.events:
        if a.inputs or a.samples is not None or a.bind or a.max_steps is not None:
            raise Error("--events already specifies the recorded execution path")
        trace = list(_recorded(a.events, ir, blocks, events))
        for i, event in enumerate(trace):
            if i >= a.step and (event["block"], event["instruction"]) in matches:
                remaining -= 1
                if not remaining:
                    if i < a.back:
                        raise Error("step outside execution path")
                    return record(trace[i-a.back], None)
        raise Error("no matching breakpoint in the recorded events")

    inputs = strict_json(a.inputs.encode()) if a.inputs else {}
    if not isinstance(inputs, dict):
        raise Error("--inputs requires a JSON object")

    def session():
        return ControlSession(ir, inputs, samples=a.samples, seed=a.seed if a.samples is None else None, bindings=a.bind,
                              max_qubits=a.max_qubits)

    def observe(live, row):
        e = events[row["block"], row["instruction"]]
        if "draws" in row:
            row.update(live.snapshot(a.offset, a.max_amplitudes))
        return record(dict(e, index=row["steps"]), row)

    if a.max_steps is not None and a.step > a.max_steps:
        raise Error("initial step exceeds --max-steps")
    with session() as live:
        row = live.advance(a.step)
        while row["status"] == "running":
            if (row["block"], row["instruction"]) in matches:
                remaining -= 1
                if not remaining:
                    if not a.back:
                        return observe(live, row)
                    break
            if a.max_steps is not None and row["steps"] >= a.max_steps:
                raise Error(f"breakpoint not reached in {row['steps']} steps")
            row = live.advance(1)
        if row["status"] != "running":
            raise Error(row.get("message", "no matching breakpoint on this execution path"))
    if row["steps"] < a.back:
        raise Error("step outside execution path")
    with session() as live:
        return observe(live, live.advance(row["steps"] - a.back))


def describe(record):
    event = record["event"]
    site = event.get("source")
    origin = f"{site['file']}:{site['line']}:{site['column']}  " if site else ""
    label = event.get("name", event.get("op", event["kind"]))
    return (f"Step {record['cursor']}  {label}  {origin}"
            f"(block {event['block']}, instruction {event['instruction']})")
