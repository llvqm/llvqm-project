"""Typed Lean source -> checked portable flow. No Python evaluation of DSL expressions."""
from __future__ import annotations

import hashlib
import json
import math
import os
import random
import re
import shutil
import subprocess
import tempfile
import tomllib
from decimal import Decimal
from itertools import groupby
from pathlib import Path
from time import perf_counter_ns

ROOT = Path(os.getenv("LLVQM_ROOT", Path(__file__).resolve().parents[2]))
VERSION = tomllib.loads((ROOT / "lakefile.toml").read_text())["version"]
BUILD = ROOT / ".lake/build"
DRIVER = BUILD / "bin/llvqm"
CHECKER = BUILD / "bin/llvqm-checker"
# A verdict or an output file relies on these results without another check.
# The driver simulates and previews proposals, and refuses these operations.
CHECKED = frozenset(("check", "checkClassical", "structure", "native", "pipeline", "projectivePipeline",
                     "route", "targetIR", "place", "opt", "kingston", "bind", "reducePeriods", "lower"))
CANCELLATIONS = ("x", "cx", "ccx", "h", "y", "z", "cy", "cz", "ch", "swap", "cswap", "s", "t")
FOLD_PASSES = ("fold-phase", "fold-rotations", "fold-nested")
PASSES = (*FOLD_PASSES[:2], *CANCELLATIONS, "merge-rz", "fold-nested")
_DAGGERS = {"s": "sdg", "sdg": "s", "t": "tdg", "tdg": "t"}


def inverse_rule(a, x, b, y):
    """Name the registered rule for two checked gate names and operand lists."""
    if a in _DAGGERS:
        if _DAGGERS[a] == b and x == y:
            return a[0]
    elif a == b and a in CANCELLATIONS and (x == y or (a == "swap" and x == y[::-1])):
        return a
    return None


class Error(ValueError):
    pass


class UnknownCapability(Error):
    """The required device information or local capability is unavailable."""


class ToolUnavailable(UnknownCapability):
    """A required executable could not be located or started."""


class LocalLimit(UnknownCapability):
    """A local executor could not perform the requested check."""


def binary64_angle(value: float, source: str) -> str:
    """Write the exact value because IR angle reduction uses rational arithmetic."""
    if not math.isfinite(value):
        raise Error(f"nonfinite {source} angle")
    return format(Decimal.from_float(value), "f")


def invoke(args, text="", env=None):
    p = subprocess.run(args, input=text, text=True, capture_output=True, env=env)
    if p.returncode:
        raise Error((p.stderr + p.stdout).strip() or f"{args[0]} failed ({p.returncode})")
    return p.stdout


def check(request, *flags):
    """Send data to the separate checker executable. It never reads Lean source."""
    try:
        return json.loads(invoke([CHECKER, *flags], json.dumps(request, allow_nan=False)))
    except FileNotFoundError as exc:
        raise Error(f"missing checker {CHECKER}, run lake build") from exc


def kernel(flow, action="check", **options):
    options = {"samples": [], "bindings": [], "maxQubits": 20, **options}
    request = dict(flow=flow, action=action, **options)
    if action in CHECKED:
        return check(request)
    try:
        return json.loads(invoke([DRIVER, "--assist"], json.dumps(request, allow_nan=False)))
    except Error as exc:
        if action in ("run", "runMany", "observe") and str(exc).startswith("state-vector capacity exceeded"):
            raise LocalLimit(str(exc)) from exc
        raise


def _source_sites(ir, source, filename, sites):
    """Resolve Lean's one-based Unicode positions without opening imported files."""
    lines = source.splitlines()
    result = {}
    for i, (block, rows) in enumerate(zip(ir["blocks"], sites, strict=True)):
        for j, (op, (file, (line, column))) in enumerate(zip(block["ops"], rows, strict=True)):
            if not file or line < 1 or column < 1:
                continue
            point = dict(file=file, line=line, column=column)
            if file in ("<stdin>", "stdin", str(filename)):
                if line > len(lines) or column > len(lines[line-1]):
                    continue
                text = lines[line-1]
                point.update(file=str(filename), text=text)
                # A display hint only. Wire identity always comes from validated IR.
                name = re.match(r"(?:measure|reset)\s+([^\W\d]\w*'*)(?=[\s),;]|$)", text[column-1:])
                if op["name"] in ("measure", "reset") and name:
                    point["wireName"] = name[1]
            result[i, j] = point
        if block["test"] >= 0 and (i, len(rows)-1) in result:
            # A DSL feedback edge is created by the final measurement.
            result[i, len(rows)] = dict(result[i, len(rows)-1], origin="measurement")
    return result


def lean_source(source, filename, paths, *, classical=False):
    first, _, rest = source.partition("\n")
    language = "llc" if classical else "llq"
    if first.strip() != f"{language} 1":
        hint = f" (for IR on stdin use --from {language}ir)" if str(filename) == "-" else ""
        raise Error(f"{filename}:1: expected '{language} 1' (Lean DSL){hint}")
    if not shutil.which("lean"):
        toolchain = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
        raise ToolUnavailable(f".{language} input requires Lean {toolchain} on PATH, .{language}ir needs no Lean installation")
    # Keep source line numbers intact. Use Lean's parser for imports and terms.
    module = "LLVQM.ClassicalFrontend" if classical else "LLVQM"
    body = f"import {module}\n" + rest
    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = (ROOT / "lean-toolchain").read_text().strip()
    search = [str(BUILD / "lib/lean"), *map(str, paths)]
    if env.get("LEAN_PATH"):
        search.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = os.pathsep.join(search)
    env.pop("LLVQM_OVERRIDE", None)
    env.pop("LLVQM_SOURCE_MAP", None)
    env.pop("LLVQM_FAMILY_INFO", None)
    env.pop("LLVQM_OUTPUT", None)
    return body, env


def compile_source(source, entry=None, filename="input.llq", paths=(), *, locations=None, family=None,
                   classical=None):
    if classical is None:
        classical = Path(filename).suffix == ".llc" or source.partition("\n")[0].strip() == "llc 1"
    if classical and entry is not None:
        raise Error("LLC 1 uses the file's #run, --entry is unsupported")
    body, env = lean_source(source, filename, paths, classical=classical)
    if entry is not None:
        env["LLVQM_OVERRIDE"] = "1"
        entry_line = body.count("\n") + 2
        body += f"\n#llvqm_entry {entry}\n"
    with tempfile.TemporaryDirectory() as d:
        target = Path(d) / "circuit.json"
        env["LLVQM_OUTPUT"] = str(target)
        family_path = Path(d) / "family.json"
        if family is not None:
            family.clear()
            env["LLVQM_FAMILY_INFO"] = str(family_path)
        map_path = Path(d) / "sites.json"
        if locations is not None:
            env["LLVQM_SOURCE_MAP"] = str(map_path)
        try:
            if classical:
                body = invoke([DRIVER, "--prepare-llc", str(filename)], body, env)
                invoke(["lean", "-DElab.async=false", "--stdin"], body, env)
            else:
                invoke([DRIVER, "--check-imports", str(filename)], body, env)
                invoke(["lean", "--stdin"], body, env)
        except Error as e:
            # Prefer the DSL operation's site over the generated #eval command.
            message = re.sub(r"(?m)^(?:<stdin>|stdin):\d+:\d+: error: ((?:<stdin>|stdin):\d+:\d+:)",
                             r"\1 error:", str(e))
            followup = re.search(r"(?m)^(?:<stdin>|stdin):\d+:\d+: error: Aborting evaluation since ", message)
            if followup and re.search(r": error\b", message[:followup.start()]):
                message = message[:followup.start()].rstrip()
            if entry is not None:
                # The synthetic command and any continuation lines belong to --entry.
                message = re.sub(r"(?m)^(?:<stdin>|stdin):(\d+):\d+:",
                                 lambda m: "--entry:" if int(m[1]) >= entry_line else m[0], message)
            raise Error(re.sub(r"(?:<stdin>|stdin)(?=:)", lambda _: str(filename), message)) from e
        if not target.is_file():
            raise Error(f"{filename}: missing #run or --entry")
        ir = kernel(json.loads(target.read_text()), "checkClassical" if classical else "check")
        if family is not None and family_path.is_file():
            family.update(json.loads(family_path.read_text()))
        if locations is not None:
            locations.clear()
            if map_path.is_file():
                locations.update(_source_sites(ir, source, filename, json.loads(map_path.read_text())))
        return ir


def build_successors(root):
    """Drive a successor-first graph traversal without nesting Python calls.

    A visitor yields a child generator and receives its returned block index.
    Keep the suspended visitors on an explicit stack for long feedback chains.
    """
    stack = [root]
    result = None
    while stack:
        try:
            child = stack[-1].send(result)
        except StopIteration as done:
            stack.pop()
            result = done.value
        else:
            stack.append(child)
            result = None
    return result


def instruction(name, *wires, angles=(), slot=0):
    return dict(name=name, wires=list(wires), angles=list(angles), slot=slot)


# Importers charge every instruction of the graph they build for its wires and
# angle text. The limit grows with the source, so ordinary files stay below it.
SIZE_LIMIT = 4_000_000


def size_limit(source):
    return SIZE_LIMIT + 2*len(source)


def size(ops):
    return sum(1 + len(op["wires"]) + sum(map(len, op["angles"])) for op in ops)


def block(ops, output=(), test=-1, one=0, zero=0):
    return dict(ops=list(ops), test=test, one=one, zero=zero, output=list(output))


def flow(qubits, blocks, width, registers=None, params=()):
    return dict(format="llvqm.ir/1", qubits=qubits, blocks=blocks, params=list(params),
                registers=[dict(name="out", width=width)] if registers is None else registers,
                coefficients=dict(name=None, features=[], symbols=[], equations=[], hadamard=["h"]))


def width(ir):
    return sum(r["width"] for r in ir["registers"])


def digest(ir):
    return hashlib.sha256(json.dumps(ir, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def default_passes(ir, *, omit=()):
    """Use the declared model. An older receipt omits the passes added after it."""
    available = (PASSES if ir.get("coefficients", {}).get("name") is None else kernel(ir, "passes"))
    return [name for name in available if name not in omit]


def optimize(ir, passes=None):
    return kernel(ir, "opt", passes=None if passes is None else list(passes))


def _stages(pipeline):
    # Mirror Checked.optimize. Adjacent cancellations share one stack.
    for single, names in groupby(pipeline, lambda name: name in (*FOLD_PASSES, "merge-rz")):
        if single:
            for name in names:
                yield [name]
        else:
            yield list(names)


def _run_stages(ir, pipeline, timings):
    def run(source, stage):
        if timings is not None:
            start = perf_counter_ns()
        result = optimize(source, stage)
        if timings is not None:
            timings.append(dict(passes=list(stage), elapsedNs=perf_counter_ns()-start))
        return result

    pending = []
    for stage in _stages(default_passes(ir) if pipeline is None else pipeline):
        ir = run(ir, stage)
        yield stage, ir
        if stage != ["merge-rz"]:
            pending = [] if stage[0] in FOLD_PASSES else stage
            continue
        # Each newly exposed pair triggers a productive retry of the group.
        while pending and any(
            inverse_rule(a["name"], a["wires"], b["name"], b["wires"]) in pending
            for block in ir["blocks"] for a, b in zip(block["ops"], block["ops"][1:])
        ):
            ir = run(ir, pending)
            yield pending, ir
            ir = run(ir, stage)
            yield stage, ir
        pending = []


def trace_steps(ir, pipeline, *, timings=None):
    """Yield each kernel result together with its reproducible rewrite record."""
    for stage, result in _run_stages(ir, pipeline, timings):
        changes = []
        for index, (before, after) in enumerate(zip(ir["blocks"], result["blocks"], strict=True)):
            a, b = before["ops"], after["ops"]
            if a == b:
                continue
            start = 0
            while start < min(len(a), len(b)) and a[start] == b[start]:
                start += 1
            end = 0
            while end < min(len(a), len(b))-start and a[-1-end] == b[-1-end]:
                end += 1
            changes.append(dict(block=index, start=start, original=a[start:len(a)-end],
                                replacement=b[start:len(b)-end]))
        yield result, {"pass": stage[0] if len(stage) == 1 else stage,
                       "before": digest(ir), "after": digest(result), "changes": changes}
        ir = result


def trace(ir, pipeline=None, *, timings=None):
    records = []
    for ir, record in trace_steps(ir, pipeline, timings=timings):
        records.append(record)
    return ir, records


def replay(ir, records):
    for row in records:
        if digest(ir) != row["before"]:
            raise Error("rewrite input mismatch")
        stage = row["pass"]
        ir, expected = trace(ir, stage if isinstance(stage, list) else [stage])
        if expected != [row]:
            raise Error("rewrite result mismatch")
    return ir


def _draw_count(ir):
    return sum(op["name"] in ("measure", "reset") for b in ir["blocks"] for op in b["ops"])


def samples_for(ir, samples=None, seed=None):
    if samples is not None:
        samples = list(samples)
        if not all(0 <= s < 1 for s in samples):
            raise Error("samples must be in [0,1)")
        return samples
    rng = random.Random(seed)
    return [rng.random() for _ in range(_draw_count(ir))]


def run(ir, samples=None, *, bindings=(), seed=None, jit=False, max_qubits=20):
    draws = samples_for(ir, samples, seed)
    if jit:
        from .qir import execute
        return execute(kernel(ir, "lower", bindings=bindings), draws, max_qubits)
    return kernel(ir, "run", samples=draws, bindings=bindings, maxQubits=max_qubits)


def run_samples(ir, rows, *, bindings=(), jit=False, max_qubits=20):
    """Execute explicit sample rows in bounded batches with one lowering."""
    from itertools import islice
    rows = iter(rows)
    batch_size = max(1, min(1024, 262144 // max(_draw_count(ir), width(ir), 1)))

    def batches():
        while chunk := list(islice(rows, batch_size)):
            yield [samples_for(ir, row) for row in chunk]

    if jit:
        from .qir import execute_batches
        yield from execute_batches(kernel(ir, "lower", bindings=bindings), batches(), max_qubits)
    else:
        for shots in batches():
            yield from kernel(ir, "runMany", shots=shots, bindings=bindings, maxQubits=max_qubits)


def run_shots(ir, shots, *, bindings=(), seed=None, jit=False, max_qubits=20):
    """Bound transport memory even for circuits with many possible paths."""
    if shots < 1:
        raise Error("shots must be positive")
    count = _draw_count(ir)
    rng = random.Random(seed)

    def samples():
        for _ in range(shots):
            yield [rng.random() for _ in range(count)]

    yield from run_samples(ir, samples(), bindings=bindings, jit=jit, max_qubits=max_qubits)


def input_format(path, fmt=None):
    suffix = "llq" if str(path) == "-" else Path(path).suffix[1:]
    if suffix == "llc" and fmt not in (None, "llc"):
        raise Error("an .llc file requires LLC 1 source checks")
    return fmt or suffix


def load(path, entry=None, fmt=None, paths=(), *, locations=None, family=None):
    import sys
    if family is not None:
        family.clear()
    if locations is not None:
        locations.clear()
    fmt = input_format(path, fmt)
    data = sys.stdin.buffer.read() if str(path) == "-" else Path(path).read_bytes()
    if fmt in ("llq", "llc"):
        return compile_source(data.decode(), entry, path, paths, locations=locations, family=family,
                              classical=fmt == "llc")
    if entry is not None:
        raise Error("--entry requires Lean DSL input")
    if fmt == "llcir":
        return kernel(json.loads(data), "checkClassical")
    if fmt in ("llqir", "json", "ir"):
        return kernel(json.loads(data))
    if fmt in ("ll", "qir"):
        from .qir import parse
        return kernel(parse(data.decode(), locations=locations, filename=str(path)))
    if fmt in ("qasm", "qpy"):
        from .qiskit_io import read
        return kernel(read(data, fmt))
    raise Error(f"unknown input format {fmt!r}")


EXPORT_PHASE_HINT = ("reusable exports require exact global phase. "
                     "Use llvqm build --global-phase projective for a standalone device file")


def export(ir, fmt, bindings=(), *, target=None, version="3.0", consumer=None, global_phase="exact"):
    if global_phase != "exact":
        raise Error(EXPORT_PHASE_HINT)
    if fmt != "qasm" and (target or consumer or version != "3.0"):
        raise Error("target, consumer and version require OpenQASM output (use --to qasm)")
    if fmt == "cudaq":
        from .cudaq import render
        return render(ir, bindings).encode()
    if target is not None:
        if target != "ibm-kingston-composer-v1":
            raise Error("unknown target")
        ir = kernel(ir, "kingston", bindings=bindings)
        bindings = ()
        consumer = consumer or "ibm-composer-v1"
    if fmt == "llcir":
        if bindings:
            raise Error("LLCIR 1 has no parameter bindings")
        ir = kernel(ir, "checkClassical")
    elif bindings and fmt in ("llq", "llqir", "ir", "json"):
        ir = kernel(ir, "bind", bindings=bindings)
    else:
        ir = kernel(ir)
    if fmt in ("llqir", "llcir", "ir", "json"):
        return (json.dumps(ir, ensure_ascii=False, indent=2) + "\n").encode()
    if fmt == "llq":
        from .source import render
        return render(ir).encode()
    if fmt in ("ll", "qir"):
        from .qir import render
        return render(kernel(ir, "lower", bindings=bindings)).encode()
    if fmt in ("qasm", "qpy"):
        from .qiskit_io import write
        return write(ir, fmt, bindings, version, consumer or "standard")
    raise Error(f"unknown output format {fmt!r}")
