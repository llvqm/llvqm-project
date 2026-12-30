"""An offline view of saved build decisions and optional sampled paths."""
from __future__ import annotations

import base64
from decimal import Decimal, InvalidOperation
import hashlib
import json
import os
from pathlib import Path
import shlex
import tempfile

from .build import RULES, aggregate, devices, family_info
from .core import Error, digest, run, same_file
from .debug import Debugger
from .metrics import static_size

WEB = Path(__file__).with_name("web")


def _path(src, bindings, samples, result, events, max_qubits, inputs=None):
    name = src["name"]
    command = None
    if name not in ("-", "<IR>"):
        args = ["llvqm", "run" if inputs is not None else "debug", name, *src.get("arguments", [])]
        if inputs is not None:
            args.extend(["--inputs", json.dumps(inputs), "--trace-limit", str(static_size(src["ir"]))])
        for key, value in bindings:
            args.extend(["--bind", key+"="+value])
        if max_qubits != 20:
            args.extend(["--max-qubits", str(max_qubits)])
        command = shlex.join([*args, "--samples", ",".join(map(str, samples)), "--json"])
    return dict(bits="".join("1" if x else "0" for x in result["bits"]), result=result,
                events=events, samples=samples, command=command)


def _control_paths(data, build, records, paths, max_qubits):
    from .control_device import signature, validate

    if records:
        raise Error("use --path-samples with a version 2 device build")
    src, inputs, bindings = build["input"], build["inputs"], build["bindings"]
    ir = src["ir"]
    data["input"].update(entry=ir["entry"], inputs=inputs)

    def add(samples, result, limit):
        events = result["events"]
        view = {k: v for k, v in result.items() if k != "events"}
        view["path"] = [e["block"] for e in events if e["instruction"] == 0]
        data["paths"].append(_path(src, bindings, samples, view, events, limit, inputs))

    if saved := build.get("execution"):
        stages = [saved[key] for key in ("original", "optimized", "scheduled")]
        if "jit" in saved:
            stages.append(saved["jit"])
        baseline = signature(saved["original"])
        if all(signature(stage) == baseline for stage in stages) != saved["matches"]:
            raise Error("inconsistent saved simulation")
        data["comparison"] = dict(matches=saved["matches"], first=None,
                                  jit="jit" in saved, stages=len(stages))
        add(saved["samples"], saved["original"], build.get("maxQubits", max_qubits))
    if paths:
        validate(ir, bindings, inputs, arch=devices(build["targets"]))
        limit = static_size(ir)
        for samples in paths:
            result = run(ir, bindings=bindings, inputs=inputs, samples=samples, max_qubits=max_qubits,
                         trace_limit=limit, max_steps=limit)
            signature(result)
            add(samples, result, max_qubits)


def _artifact(receipt):
    """Keep exact decimal maxima per unit without duplicating the angle ledger."""
    maxima = {}
    nonzero = 0
    rows = receipt["rounding"]
    for row in rows:
        try:
            bound = Decimal(row["absoluteErrorUpperBound"])
        except (InvalidOperation, TypeError, KeyError) as exc:
            raise Error("invalid rounding bound") from exc
        if not bound.is_finite() or bound < 0:
            raise Error("invalid rounding bound")
        unit = row["unit"]
        maxima[unit] = max(maxima.get(unit, bound), bound)
        nonzero += int(not bound.is_zero())
    result = {k: v for k, v in receipt.items() if k != "rounding"}
    result["roundingSummary"] = dict(count=len(rows), nonzero=nonzero,
                                     maxAbsoluteErrorUpperBound={k: str(v) for k, v in maxima.items()})
    return result


def report_data(build, records=(), *, paths=(), max_qubits=20):
    """Project the saved verdicts without reranking or filtering devices by path."""
    if (not isinstance(build, dict) or not isinstance(build.get("schema"), str) or build["schema"] not in RULES
            or not isinstance(build.get("devices"), dict)
            or not isinstance(build.get("input", {}), dict)):
        raise Error("expected a build result")
    targets = devices(build["targets"])
    if any(key not in targets for key in build["devices"]):
        raise Error("unexpected device in build")
    files, statuses, results = [], [], {}
    for key in targets:
        item = build["devices"].get(key)
        if item is None:
            if not build["diagnostics"]:
                raise Error("missing device verdict")
            continue
        if item["device"] != key or (item["status"] == 0) != ("artifact" in item):
            raise Error("inconsistent device or file")
        statuses.append(item["status"])
        results[key] = {k: v for k, v in item.items() if k not in ("transformation", "artifact")}
        if "artifact" in item:
            files.append(item["artifact"]["file"])
            results[key]["artifact"] = _artifact(item["artifact"])
    statuses.extend(3 if e["severity"] == "unverified" else 1 for e in build["diagnostics"])
    if (files != build["files"] or aggregate(statuses) != build["status"]
            or {0: "checked", 1: "failed", 3: "unverified"}[build["status"]] != build["verdict"]):
        raise Error("inconsistent saved build verdict")
    src = build.get("input")
    if src and digest(src["ir"]) != src["hash"]:
        raise Error("build input mismatch")
    data = {k: build[k] for k in ("status", "verdict", "targets", "files", "directory", "globalPhase",
                                  "diagnostics", "bindings", "performance", "optimization") if k in build}
    data.update(schema="llvqm.report/1", devices=results, paths=[])
    if not src:
        if records or paths:
            raise Error("missing report input")
        return data
    data["input"] = dict(name=src["name"], hash=src["hash"], locations=src.get("locations", []))
    if family := family_info(src):
        data["input"]["family"] = family
    data["input"]["qubits"] = src["ir"]["qubits"]
    data["input"]["blocks"] = src["ir"]["blocks"]
    data["input"]["registers"] = src["ir"]["registers"]
    if src["ir"]["format"] == "llvqm.ir/2":
        _control_paths(data, build, records, paths, max_qubits)
        return data
    bindings = build["bindings"]
    execution = build.get("execution")
    if execution and "comparison" in execution:
        check = execution["comparison"]
        first = check["stages"][0]
        if (first["hash"] != src["hash"] or first["lean"]["result"] != execution["original"]
                or check["matches"] != execution["matches"]):
            raise Error("inconsistent saved simulation")
        data["comparison"] = dict(matches=check["matches"], first=check["first"],
                                  jit="jit" in execution, stages=len(check["stages"]))
        data["paths"].append(_path(src, bindings, execution["samples"], execution["original"],
                                   first["lean"]["events"], build.get("maxQubits", max_qubits)))
    for record in records:
        if record["input"]["hash"] != src["hash"] or record["bindings"] != bindings:
            raise Error("debug record belongs to a different input or binding")
        session = Debugger.replay(record, max_qubits=max_qubits, max_amplitudes=0)
        data["paths"].append(_path(src, bindings, record["samples"], session.result, session.events, max_qubits))
    for samples in paths:
        session = Debugger._from_input(dict(src, locations=src.get("locations", [])), samples,
                                       bindings=bindings,
                                       max_qubits=max_qubits, max_amplitudes=0)
        data["paths"].append(_path(src, bindings, session.record()["samples"], session.result,
                                   session.events, max_qubits))
    return data


def _hash(text):
    return base64.b64encode(hashlib.sha256(text.encode()).digest()).decode("ascii")


def render_report(build, records=(), *, paths=(), max_qubits=20):
    data = report_data(build, records, paths=paths, max_qubits=max_qubits)
    # A shared key order keeps saved reports reproducible across the two readers.
    payload = json.dumps(data, ensure_ascii=True, allow_nan=False, sort_keys=True, separators=(",", ":"))
    # A JSON script element still ends at a literal closing script tag.
    payload = payload.replace("<", "\\u003c").replace(">", "\\u003e").replace("&", "\\u0026")
    js, css = [(WEB/name).read_text(encoding="utf-8") for name in ("report.js", "report.css")]
    template = (WEB/"report.html").read_text(encoding="utf-8")
    return (template.replace("{{SCRIPT_HASH}}", _hash(js)).replace("{{STYLE_HASH}}", _hash(css))
            .replace("{{CSS}}", css).replace("{{JS}}", js).replace("{{DATA}}", payload))


def write_report(build, path, records=(), *, paths=(), max_qubits=20):
    """Publish one self-contained HTML file separately from any device artifacts."""
    dest = Path(path)
    if dest.suffix.lower() not in (".html", ".htm"):
        raise Error("report path must end in .html or .htm")
    html = render_report(build, records, paths=paths, max_qubits=max_qubits)
    src = build.get("input", {}).get("name")
    if src and same_file(dest, src):
        raise Error("cannot replace the input with a report")
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        staged = Path(tmp)/"report.html"
        staged.write_bytes(html.encode())
        os.replace(staged, dest)
    return dest
