"""Bounded, diagnostic-only reduction of a reproducible sampled difference."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from . import qir
from .artifacts import strict_json
from .build import _input
from .core import Error, PASSES, ROOT, digest, kernel, samples_for
from .debug import Debugger, _pairs

MAX_TRIALS = 128
MODES = ("jit", "passes", "omit", "ux")


def _size(graph):
    blocks = graph["blocks"]
    return (sum(len(b["ops"]) for b in blocks), sum(b["test"] >= 0 for b in blocks), len(blocks))


def _prune(graph, index, target):
    """Fix one edge and keep reachable blocks in their original topological order."""
    blocks = graph["blocks"].copy()
    blocks[index] = dict(blocks[index], test=-2, one=target, zero=target)
    live = {len(blocks)-1}
    for i in reversed(range(len(blocks))):
        if i in live and blocks[i]["test"] != -1:
            live.update([blocks[i]["one"], blocks[i]["zero"]])
    mapping = {i: n for n, i in enumerate(sorted(live))}
    result = []
    for i in mapping:
        b = blocks[i]
        if b["test"] != -1:
            b = dict(b, one=mapping[b["one"]], zero=mapping[b["zero"]])
        result.append(b)
    return dict(graph, blocks=result)


def _candidates(graph):
    blocks = graph["blocks"]
    for i in reversed(range(len(blocks))):
        b = blocks[i]
        if b["test"] >= 0:
            for dest in dict.fromkeys((b["one"], b["zero"])):
                yield _prune(graph, i, dest)
    # Keep measurements needed by live branch tests and public outputs.
    used = {v for b in blocks for v in [b["test"], *b["output"]] if v >= 0}
    positions = [(i, j) for i, b in enumerate(blocks) for j, op in enumerate(b["ops"])
                 if op["name"] != "measure" or op["slot"] not in used]
    width = len(positions)
    while width:
        for start in range(0, len(positions), width):
            remove = set(positions[start:start+width])
            yield dict(graph, blocks=[
                dict(b, ops=[op for j, op in enumerate(b["ops"]) if (i, j) not in remove])
                for i, b in enumerate(blocks)])
        if width == 1:
            break
        width = (width+1)//2


def _omit(graph, gate, wire):
    if not gate or gate in ("measure", "reset", "barrier") or type(wire) is not int or wire < 0:
        raise Error("supply a gate and nonnegative wire to omit")
    return dict(graph, blocks=[
        dict(b, ops=[op for op in b["ops"] if op["name"] != gate or wire not in op["wires"]])
        for b in graph["blocks"]])


def _signature(report):
    """Retain the symptom, draw position and public result across block renumbering."""
    issue = report["first"]
    if not issue:
        return None
    stage = report["stages"][issue["stageIndex"]]
    if issue["comparison"] == "Lean vs JIT":
        left, right = stage["lean"], stage["jit"]
    else:
        left, right = report["stages"][issue["stageIndex"]-1]["lean"], stage["lean"]

    def identity(event, result):
        keys = ("kind", "draws", "slot", "wire", "sample", "bit", "bits")
        point = {key: event[key] for key in keys if event is not None and key in event}
        # Include the actual branch destination when it is the symptom.
        if event and "next" in issue["fields"]:
            point["next"] = event.get("next")
        if event and "p1" in issue["fields"]:
            point["p1"] = event.get("p1")
        return dict(event=point, output=result["bits"], draws=result["draws"])

    return dict(stage=issue["stage"], comparison=issue["comparison"], fields=issue["fields"],
                possibleRounding=issue["possibleRounding"],
                expected=identity(issue["expected"], left["result"]),
                actual=identity(issue["actual"], right["result"]))


def _diagnose(graph, options, max_qubits):
    mode = options["mode"]
    session = Debugger(graph, options["samples"], max_qubits=max_qubits, max_amplitudes=0)
    if mode == "omit":
        other = _omit(graph, options["gate"], options["wire"])
        report = session.compare(passes=[], stages=[("omission", other)])
    elif mode == "jit":
        report = session.compare(passes=[], jit=True)
    elif mode == "passes":
        report = session.compare(passes=options["passes"])
    else:
        raise Error("unknown reducer mode")
    return _signature(report)


def _ux_test(path, counter=None):
    """Run the same fixed, serial interestingness test as the LLVM comparison."""
    command = [sys.executable, str(ROOT/"ci/check_ux.py"), "interesting", str(path)]
    if counter is not None:
        command.append(f"--counter={counter}")
    trial = subprocess.run(command, capture_output=True, text=True)
    if trial.returncode not in (0, 1):
        raise Error(trial.stderr.strip() or "UX predicate failed")
    if trial.returncode == 0:
        return dict(predicate="ux-omit-x", wire=0, slot=0, sample=.25, expected=True, actual=False)
    return None


def _checked_qir(graph):
    checked = kernel(graph)
    text = qir.render(checked)
    qir.verify_generated(checked, text)
    qir.assemble(text)
    # The reproduction condition must hold on what a developer will read back.
    return text, kernel(qir.parse(text))


def _minimize(graph, test, limit):
    """First improving deletion, restarting at the largest chunk after progress."""
    seen = set()
    attempts = []
    best_text = None
    fingerprint = None

    def probe(candidate):
        key = digest(candidate)
        seen.add(key)
        info = dict(trial=len(attempts)+1, hash=key, size=list(_size(candidate)))
        attempts.append(info)
        try:
            text, parsed, signature = test(candidate)
        except (Error, ArithmeticError, IndexError, KeyError, ValueError) as exc:
            if len(attempts) == 1:
                raise
            info.update(verdict="invalid", message=str(exc))
            return None
        if signature is None or (fingerprint is not None and digest(signature) != digest(fingerprint)):
            info.update(verdict="different" if signature else "absent")
            return None
        info.update(verdict="reproduced", parsedSize=list(_size(parsed)))
        return text, parsed, signature

    baseline = probe(graph)
    if not baseline:
        raise Error("the supplied circuit does not reproduce the requested difference")
    best_text, best, fingerprint = baseline
    while True:
        for candidate in _candidates(best):
            if digest(candidate) in seen:
                continue
            if len(attempts) >= limit:
                return best_text, best, fingerprint, attempts, "budget"
            accepted = probe(candidate)
            if accepted and _size(accepted[1]) < _size(best):
                best_text, best, _ = accepted
                break
        else:
            return best_text, best, fingerprint, attempts, "exhausted"


def reduce_circuit(source, *, mode="jit", samples=None, seed=0, bindings=(), entry=None, fmt=None,
                   paths=(), passes=PASSES, gate=None, wire=None, max_qubits=20, max_trials=MAX_TRIALS,
                   output_dir="llvqm-investigations"):
    """Write an independent investigation with the smallest verified candidate seen."""
    if mode not in MODES or type(max_trials) is not int or not 1 <= max_trials <= MAX_TRIALS:
        raise Error(f"expected a reducer mode and a trial budget of 1 through {MAX_TRIALS}")
    if mode == "ux" and samples is not None:
        raise Error("the shared UX predicate supplies its own draws")
    if mode != "omit" and (gate is not None or wire is not None):
        raise Error("gate and wire require omit mode")
    source_data = _input(source, entry, fmt, paths)
    graph = kernel(source_data["ir"], "lower", bindings=_pairs(bindings))
    options = dict(mode=mode, samples=[.25] if mode == "ux" else samples_for(graph, samples, seed))
    if mode == "omit":
        options.update(gate=gate, wire=wire)
    if mode == "passes":
        options["passes"] = list(passes)
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp)/"trial.ll"
        counter = Path(temp)/"trials.counter"

        def test(candidate):
            try:
                text, parsed = _checked_qir(candidate)
            except (Error, ArithmeticError, LookupError, ValueError):
                if mode == "ux":
                    # A structure failure still consumes one call to the common grader.
                    path.write_text("")
                    _ux_test(path, counter)
                raise
            if mode == "ux":
                path.write_text(text)
                signature = _ux_test(path, counter)
            else:
                signature = _diagnose(parsed, options, max_qubits)
            return text, parsed, signature

        text, best, signature, attempts, stop = _minimize(graph, test, max_trials)
        if mode == "ux" and counter.stat().st_size != len(attempts):
            raise Error("mismatched trial count")
        payload = text.encode()
        original, final = tuple(attempts[0]["parsedSize"]), _size(best)
        root = Path(output_dir)
        root.mkdir(parents=True, exist_ok=True)
        folder = Path(tempfile.mkdtemp(dir=root, prefix="investigation-")).resolve()
        (folder/"reduced.ll").write_bytes(payload)
        if mode == "ux":
            (folder/"trials.counter").write_bytes(counter.read_bytes())
    manifest = folder/"investigation.json"
    data = dict(schema="llvqm.investigation/1", diagnosticOnly=True, inputHash=source_data["hash"],
                options=options, signature=signature, original=list(original), final=list(final),
                reduced=final < original, stop=stop, trials=len(attempts), limit=max_trials,
                attempts=attempts, sha256=hashlib.sha256(payload).hexdigest(), file="reduced.ll",
                directory=str(folder), replay=["llvqm", "reproduce", str(manifest),
                                              "--max-qubits", str(max_qubits)])
    manifest.write_text(json.dumps(data, allow_nan=False, indent=2)+"\n")
    return data


def reproduce(manifest, *, max_qubits=20):
    """Check the sibling file without executing recorded commands or imported LLVM text."""
    file = Path(manifest)
    data = strict_json(file.read_bytes())
    if (data["schema"] != "llvqm.investigation/1" or data["diagnosticOnly"] is not True
            or data["file"] != "reduced.ll"):
        raise Error("expected a diagnostic reproduction record")
    path = file.with_name("reduced.ll")
    payload = path.read_bytes()
    if hashlib.sha256(payload).hexdigest() != data["sha256"]:
        raise Error("changed investigation file")
    text = payload.decode()
    qir.assemble(text)
    graph = kernel(qir.parse(text))
    if list(_size(graph)) != data["final"]:
        raise Error("inconsistent reproduction size")
    options = data["options"]
    if options["mode"] == "ux":
        signature = _ux_test(path)
    else:
        signature = _diagnose(graph, options, max_qubits)
    if signature is None or digest(signature) != digest(data["signature"]):
        raise Error("original difference no longer reproduced")
    return dict(reproduced=True, sha256=data["sha256"], signature=signature)
