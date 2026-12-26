#!/usr/bin/env python3
import argparse
from collections import Counter
import json
from pathlib import Path
import sys
from llvqm import __version__, load, run, export, trace, replay
from llvqm.core import EXPORT_PHASE_HINT, PASSES, input_format, kernel, run_samples, run_shots


FORMATS = ("llq", "llqir", "ir", "json", "qasm", "qpy", "ll", "qir")


def _binding(text):
    name, _, value = text.partition("=")
    if not name.strip() or not value.strip() or "=" in value:
        raise argparse.ArgumentTypeError("expected --bind NAME=ANGLE")
    return [name, value]


def _export_phase(text):
    if text == "projective":
        raise argparse.ArgumentTypeError(EXPORT_PHASE_HINT)
    return text


def _passes(text):
    names = text.split(",") if text else []
    for name in names:
        if name not in PASSES:
            raise argparse.ArgumentTypeError(f"unknown pass {name!r}, choose from {', '.join(PASSES)}")
    return names


def _natural(text):
    value = int(text)
    if value < 0:
        raise argparse.ArgumentTypeError("expected a nonnegative integer")
    return value


def _path_samples(text):
    try:
        values = [] if not text else list(map(float, text.split(",")))
    except ValueError as exc:
        raise argparse.ArgumentTypeError("expected comma-separated draws in [0,1)") from exc
    if any(not 0 <= v < 1 for v in values):
        raise argparse.ArgumentTypeError("samples must be in [0,1)")
    return values


def _source(parser, formats=FORMATS):
    parser.add_argument("input", help="source file or - for standard input")
    parser.add_argument("--from", dest="fmt", choices=formats)
    parser.add_argument("--entry", help="Lean expression, optionally followed by with { ... }")
    parser.add_argument("-I", "--include", action="append", default=[], help="built Lean modules")


def _bindings(parser):
    parser.add_argument("--bind", type=_binding, action="append", default=[], metavar="NAME=ANGLE")


def qjit_command(argv):
    from llvqm import FamilySession
    from llvqm.artifacts import strict_json
    p = argparse.ArgumentParser(prog="llvqm qjit", allow_abbrev=False, description=(
        "Load one trusted .llq host. Read classical JSON requests, one per line, "
        "and write one LLVM ORC execution record per request."))
    p.add_argument("input", type=Path, help="trusted Lean source defining qjit")
    p.add_argument("-I", "--include", action="append", default=[], help="built Lean modules")
    p.add_argument("--request", action="append", help="JSON request, repeat or omit to read stdin")
    p.add_argument("--max-qubits", type=_natural, default=20)
    draws = p.add_mutually_exclusive_group()
    draws.add_argument("--samples", type=_path_samples)
    draws.add_argument("--seed", type=_natural)
    p.add_argument("--shots", type=int, help="run each instance several times in one batch")
    p.add_argument("--counts", action="store_true", help="group the shots by decoded value")
    a = p.parse_args(argv)
    if a.counts and a.shots is None:
        p.error("--counts requires --shots")
    if a.shots is not None and a.shots < 1:
        p.error("--shots must be positive")
    if a.shots is not None and a.samples is not None:
        p.error("--samples requires a single shot, use --seed with --shots instead")
    status = 0
    with FamilySession(a.input, paths=a.include, max_qubits=a.max_qubits) as session:
        # Decode each line on its own. An invalid byte belongs to one request.
        for line in a.request if a.request is not None else sys.stdin.buffer:
            try:
                request = strict_json(line.encode() if isinstance(line, str) else line)
                record = session.run(request, samples=a.samples, seed=a.seed, shots=a.shots)
                if a.counts:
                    values = Counter(json.dumps(s["decoded"], sort_keys=True) for s in record.pop("shots"))
                    record["counts"] = [dict(decoded=json.loads(key), count=n, fraction=n/a.shots)
                                        for key, n in sorted(values.items())]
                text = json.dumps(record, allow_nan=False)
            except (ValueError, LookupError, RecursionError) as exc:
                status = 1
                text = json.dumps({"error": str(exc)})
            print(text, flush=True)
    return status


def report_command(argv):
    from llvqm.artifacts import strict_json
    from llvqm.report import write_report
    p = argparse.ArgumentParser(prog="llvqm report",
                                description="Explore saved verdicts and replay paths in offline HTML.")
    p.add_argument("manifest", type=Path, help="JSON from llvqm build --json")
    p.add_argument("-o", "--output", type=Path, required=True)
    p.add_argument("--debug", dest="records", action="append", type=Path, default=[],
                   help="JSON from llvqm debug --json (repeatable)")
    p.add_argument("--path-samples", action="append", type=_path_samples, default=[],
                   help="replay extra draws for this report (repeatable)")
    p.add_argument("--max-qubits", type=_natural, default=20)
    a = p.parse_args(argv)
    if a.output.resolve() in {x.resolve() for x in [a.manifest, *a.records]}:
        p.error("cannot overwrite an input record")
    result = strict_json(a.manifest.read_bytes())
    records = [strict_json(path.read_bytes()) for path in a.records]
    print(write_report(result, a.output, records, paths=a.path_samples, max_qubits=a.max_qubits))
    return result["status"]


def build_command(argv):
    from llvqm.build import build, describe, devices
    from llvqm.search import DEFAULT_BUDGET, MAX_BUDGET, OBJECTIVES

    p = argparse.ArgumentParser(prog="llvqm build",
                                description="Check, optimize and compile device files offline.")
    _source(p)
    p.add_argument("-o", "--output", default="llvqm-build", help="parent of the new run directory")
    p.add_argument("--report", type=Path, help="write a self-contained HTML report")
    p.add_argument("--path-samples", action="append", type=_path_samples, default=[],
                   help="replay additional paths for --report (repeatable)")
    p.add_argument("--target", action="append", help="repeat or comma-separate kingston, forte, h2 or use all")
    _bindings(p)
    p.add_argument("--global-phase", choices=("exact", "projective"), default="exact",
                   help="preserve the scalar (default) or certify a standalone terminal readout")
    p.add_argument("--objective", choices=list(OBJECTIVES), default="two-qubit")
    p.add_argument("--budget", type=int, default=DEFAULT_BUDGET, help=f"1 through {MAX_BUDGET}")
    p.add_argument("--seed", type=_natural, default=0)
    p.add_argument("--simulate", action="store_true")
    p.add_argument("--samples", type=_path_samples, help="comma-separated draws, implies --simulate")
    p.add_argument("--jit", action="store_true", help="also compare with the local LLVM JIT")
    p.add_argument("--max-qubits", type=_natural, default=20)
    p.add_argument("--json", action="store_true")
    a = p.parse_args(argv)
    try:
        names = devices([name for group in a.target for name in group.split(",")] if a.target else None)
    except ValueError as exc:
        p.error(str(exc))
    if a.path_samples and a.report is None:
        p.error("--path-samples requires --report")
    if a.report and a.input != "-" and a.report.resolve() == Path(a.input).resolve():
        p.error("cannot replace the input with a report")
    if not 1 <= a.budget <= MAX_BUDGET:
        p.error(f"--budget must be between 1 and {MAX_BUDGET}")
    result = build(a.input, targets=names, output_dir=a.output, entry=a.entry, fmt=a.fmt,
                   paths=a.include, bindings=a.bind, objective=a.objective, budget=a.budget,
                   global_phase=a.global_phase,
                   seed=a.seed, simulate=a.simulate, samples=a.samples, jit=a.jit, max_qubits=a.max_qubits,
                   report=a.report, report_paths=a.path_samples)
    print(json.dumps(result, allow_nan=False) if a.json else describe(result))
    return result["status"]


def recheck_command(argv):
    from llvqm.artifacts import strict_json
    from llvqm.build import recheck_build
    p = argparse.ArgumentParser(prog="llvqm verify-build",
                                description="Recheck the selected files in a saved build result.")
    p.add_argument("manifest", help="JSON from llvqm build --json")
    p.add_argument("--directory", help="override the recorded run directory")
    p.add_argument("--json", action="store_true")
    a = p.parse_args(argv)
    from llvqm.profiles import UnknownCapability
    try:
        data = sys.stdin.buffer.read() if a.manifest == "-" else Path(a.manifest).read_bytes()
        manifest = strict_json(data)
        result = recheck_build(manifest, a.directory)
    except (ValueError, OSError, ImportError) as exc:
        status = 3 if isinstance(exc, (UnknownCapability, ImportError)) else 1
        result = dict(status=status, error=str(exc))
    if a.json:
        print(json.dumps(result, allow_nan=False))
    elif "error" in result:
        print(result["error"], file=sys.stderr)
    else:
        count = result["rechecked"]
        print(f"Rechecked {count} file{'s' if count != 1 else ''}")
        for name, item in manifest["devices"].items():
            if item["status"]:
                print(f"  {name}  {item['verdict']}")
        for issue in manifest["diagnostics"]:
            if "device" not in issue:
                print(f"  {issue['severity']}  {issue['message']}")
    return result["status"]


def debug_command(argv):
    from llvqm.debug import Debugger, KINDS, describe, describe_comparison
    p = argparse.ArgumentParser(prog="llvqm debug",
                                description="Replay a local circuit and inspect a pre-instruction state.")
    _source(p)
    _bindings(p)
    p.add_argument("--samples", type=_path_samples, help="comma-separated replay draws including resets")
    p.add_argument("--seed", type=_natural, default=0)
    p.add_argument("--step", type=_natural, default=0, help="starting event index, zero based")
    p.add_argument("--break", choices=KINDS, dest="kind")
    p.add_argument("--occurrence", type=int, default=1, help="nth matching event starting at --step")
    p.add_argument("--wire", type=_natural)
    p.add_argument("--line", type=_natural)
    p.add_argument("--back", type=_natural, default=0, help="move backward after the breakpoint")
    p.add_argument("--max-qubits", type=_natural, default=20)
    p.add_argument("--max-amplitudes", type=_natural, default=256)
    p.add_argument("--offset", type=_natural, default=0, help="first amplitude index")
    p.add_argument("--diff", action="store_true", help="compare every optimization stage")
    p.add_argument("--passes", type=_passes, help="comma-separated optimization passes")
    p.add_argument("--jit", action="store_true", help="compare Lean and the local ORC path at each stage")
    p.add_argument("--against", type=Path, action="append", default=[],
                   help="append a comparison file after the chosen passes (repeatable)")
    p.add_argument("--json", action="store_true")
    a = p.parse_args(argv)
    if a.occurrence < 1:
        p.error("--occurrence must be positive")
    session = Debugger(a.input, a.samples, fmt=a.fmt, entry=a.entry, paths=a.include,
                       bindings=a.bind, seed=a.seed,
                       max_qubits=a.max_qubits, max_amplitudes=a.max_amplitudes, offset=a.offset)
    if a.step:
        session.seek(a.step)
    if any(v is not None for v in (a.kind, a.wire, a.line)) or a.occurrence != 1:
        session.until(a.kind, wire=a.wire, line=a.line, occurrence=a.occurrence, include_current=True)
    if a.back:
        session.back(a.back)
    data = session.record()
    if a.diff or a.jit or a.against:
        data["comparison"] = session.compare(passes=a.passes,
                                             stages=[(str(p), p) for p in a.against], jit=a.jit)
    if a.json:
        print(json.dumps(data, allow_nan=False))
    elif "comparison" in data:
        print(describe_comparison(data["comparison"]))
    else:
        print(describe(data))
    return int("comparison" in data and not data["comparison"]["matches"])


def _sample_rows(path, ir):
    """Read the plain-text input accepted by the local ORC driver."""
    from llvqm.qir import slots
    with path.open(encoding="utf-8") as stream:
        header = stream.readline().split()
        if len(header) != 3:
            raise ValueError("expected header: qubits result-slots shot-count")
        qubits, results, count = map(int, header)
        if qubits != ir["qubits"] or results != slots(ir) or count < 1:
            raise ValueError(f"sample header does not match the input circuit, expected "
                             f"{ir['qubits']} {slots(ir)} SHOTS with SHOTS positive")
        for index in range(count):
            row = stream.readline().split()
            if not row or int(row[0]) != len(row)-1:
                raise ValueError(f"sample row {index+1} has an invalid draw count")
            yield list(map(float, row[1:]))
        if any(line.strip() for line in stream):
            raise ValueError("extra sample rows")


def reduce_command(argv):
    import shlex
    from llvqm.core import ROOT
    from llvqm.reduce import MODES, MAX_TRIALS, reduce_circuit
    p = argparse.ArgumentParser(prog="llvqm reduce", description="Shrink a local diagnostic example.")
    _source(p)
    _bindings(p)
    p.add_argument("--mode", choices=MODES, default="jit",
                   help="compare local executors, passes, a gate omission or the shared UX predicate")
    p.add_argument("--gate", help="gate name for omit mode")
    p.add_argument("--wire", type=_natural, help="wire for omit mode")
    p.add_argument("--passes", type=_passes, default=",".join(PASSES))
    p.add_argument("--samples", type=_path_samples)
    p.add_argument("--seed", type=_natural, default=0)
    p.add_argument("--max-qubits", type=_natural, default=20)
    p.add_argument("--max-trials", type=int, default=MAX_TRIALS)
    p.add_argument("-o", "--output", default="llvqm-investigations")
    p.add_argument("--json", action="store_true")
    a = p.parse_args(argv)
    if not 1 <= a.max_trials <= MAX_TRIALS:
        p.error(f"--max-trials must be between 1 and {MAX_TRIALS}")
    if a.mode == "ux" and a.samples is not None:
        p.error("--mode ux supplies its own draws")
    if a.mode != "omit" and (a.gate is not None or a.wire is not None):
        p.error("--gate and --wire require --mode omit")
    if a.mode == "omit" and (not a.gate or a.wire is None or a.wire < 0):
        p.error("omit requires --gate and --wire")
    data = reduce_circuit(a.input, mode=a.mode, entry=a.entry, fmt=a.fmt, paths=a.include,
                          bindings=a.bind, samples=a.samples, seed=a.seed,
                          passes=a.passes, gate=a.gate, wire=a.wire,
                          max_qubits=a.max_qubits, max_trials=a.max_trials, output_dir=a.output)
    if a.json:
        print(json.dumps(data, allow_nan=False))
    else:
        change = "Reduced" if data["reduced"] else "No smaller reproducer found"
        stop = "trial limit reached" if data["stop"] == "budget" else "deletion search finished"
        print(f'{change}  {data["original"][0]} → {data["final"][0]} instructions  '
              f'{data["trials"]}/{data["limit"]} trials  {stop}')
        print("Diagnostic QIR only  " + str(Path(data["directory"])/data["file"]))
        print("Replay  " + shlex.join([str(ROOT/"bin/llvqm"), *data["replay"][1:]]))
    return 0


def reproduce_command(argv):
    from llvqm.reduce import reproduce
    p = argparse.ArgumentParser(prog="llvqm reproduce", description="Recheck a reduced QIR investigation.")
    p.add_argument("manifest", type=Path)
    p.add_argument("--max-qubits", type=_natural, default=20)
    p.add_argument("--json", action="store_true")
    a = p.parse_args(argv)
    result = reproduce(a.manifest, max_qubits=a.max_qubits)
    print(json.dumps(result) if a.json else "Reproduced the recorded difference")
    return 0


def main():
    if sys.argv[1:] in (["-h"], ["--help"]):
        print(f"""LLVQM {__version__} · Compile, check and replay quantum circuits

Usage
  llvqm COMMAND INPUT [options]
  llvqm COMMAND --help
  llvqm --version

Device files
  build         Check, optimize and write files for kingston, forte, h2 or all
  verify-build  Read back the selected files from a build manifest
  report        Explore a saved build and measurement paths in offline HTML
  check-isa     Check a physical circuit against an instruction set

Debugging
  debug         Step through a sampled path or compare optimization and JIT
  reduce        Shrink a reproducible difference in a separate directory
  reproduce     Check the saved symptom against the reduced circuit

Circuit tools
  compile       Write portable llvqm.ir/1
  verify        Validate a circuit or check constraints with --target
  inspect       Show gate counts and depth
  opt           Optimize a circuit and optionally save a trace
  replay        Reapply a saved optimization trace
  run           Evaluate .llc in Lean, simulate .llq or use the local LLVM JIT
  qjit          Keep a typed .llq family open for JSON requests and ORC execution
  export        Write Lean source, QIR, OpenQASM, QPY, IR or CUDA-Q C++

Try from the source root
  bin/llvqm run examples/bell.llq --samples .25,.25
  bin/llvqm build examples/bell.llq --target all --report bell.html --json > bell.json
  bin/llvqm verify-build bell.json

Device checks use offline profiles. See docs/Build.md for dependencies and exit codes.""")
        return 0
    if sys.argv[1:2] == ["qjit"]:
        return qjit_command(sys.argv[2:])
    if sys.argv[1:2] == ["report"]:
        return report_command(sys.argv[2:])
    if sys.argv[1:2] == ["reduce"]:
        return reduce_command(sys.argv[2:])
    if sys.argv[1:2] == ["reproduce"]:
        return reproduce_command(sys.argv[2:])
    if sys.argv[1:2] == ["debug"]:
        return debug_command(sys.argv[2:])
    if sys.argv[1:2] == ["build"]:
        return build_command(sys.argv[2:])
    if sys.argv[1:2] == ["verify-build"]:
        return recheck_command(sys.argv[2:])
    p = argparse.ArgumentParser(prog="llvqm", allow_abbrev=False, description="Compile, check and execute Lean quantum circuits.")
    p.add_argument("--version", action="version", version="llvqm " + __version__)
    commands = p.add_subparsers(dest="command", required=True)
    inputs = {"run": ("llc",), "compile": ("llc",), "verify": ("llc", "llcir")}
    for name in ("compile", "verify", "inspect", "opt", "run", "export", "replay", "check-isa"):
        sub = commands.add_parser(name, allow_abbrev=False)
        _source(sub, FORMATS + inputs.get(name, ()))
        if name in ("verify", "check-isa"):
            target = sub.add_mutually_exclusive_group(required=name == "check-isa")
            target.add_argument("--isa", type=Path)
            target.add_argument("--target", choices=["ibm-kingston-composer-v1"])
        if name in ("opt", "replay"):
            sub.add_argument("--trace", type=Path, required=name == "replay")
        if name == "opt":
            sub.add_argument("--passes", type=_passes,
                             help="comma-separated passes from " + ", ".join(PASSES))
        if name in ("compile", "opt", "replay", "export"):
            formats = FORMATS + {"export": ("cudaq",), "compile": ("llcir",)}.get(name, ())
            sub.add_argument("--to", dest="dst", choices=formats)
            if name == "export":
                sub.add_argument("--global-phase", type=_export_phase, choices=("exact",), default="exact",
                                 help="reusable exports preserve exact global phase")
            sub.add_argument("--target", choices=["ibm-kingston-composer-v1"])
            sub.add_argument("--qasm-version", choices=["3.0", "3.1"], default="3.0")
            sub.add_argument("--consumer", choices=["standard", "ibm-composer-v1"])
        if name not in ("verify", "check-isa"):
            sub.add_argument("-o", "--output")
            if name != "inspect":
                _bindings(sub)
        if name == "run":
            draws = sub.add_mutually_exclusive_group()
            draws.add_argument("--samples", type=_path_samples, help="comma-separated draws for one shot")
            draws.add_argument("--samples-file", type=Path, help="ORC header and one draw row per shot")
            draws.add_argument("--seed", type=_natural)
            sub.add_argument("--shots", type=int)
            sub.add_argument("--jit", action="store_true")
            sub.add_argument("--json", action="store_true")
            sub.add_argument("--counts", action="store_true", help="group results by bitstring")
            sub.add_argument("--max-qubits", type=_natural, default=20)
    a = p.parse_args()
    source = input_format(a.input, a.fmt)
    if source == "llcir" and a.command != "verify":
        p.error("LLCIR 1 stores an evaluated result. Use verify or run the .llc source")
    if source in ("llc", "llcir"):
        if a.command not in inputs or getattr(a, "target", None) or getattr(a, "isa", None):
            p.error("LLC 1 supports run, compile and verify without a quantum target")
        if getattr(a, "bind", None):
            p.error("LLC 1 takes its arguments in #run")
        if a.command == "run" and (a.samples is not None or a.samples_file or a.seed is not None
                                   or a.shots is not None or a.counts or a.jit):
            p.error("LLC 1 has no sampling or quantum JIT options")
    if a.command == "run":
        if a.samples_file and a.shots is not None:
            p.error("--samples-file cannot be combined with --shots")
        if a.shots is None:
            a.shots = 1
        if a.shots < 1:
            p.error("--shots must be positive")
        if a.shots > 1 and a.samples is not None:
            p.error("--samples requires a single shot, use --seed with --shots instead")
    if a.command in ("compile", "opt", "replay", "export"):
        suffix = Path(a.output or "").suffix[1:].lower()
        fmt = a.dst or suffix or ("llcir" if source == "llc" else "llqir")
        if source == "llc" and fmt not in ("llcir", "llqir", "json", "ir"):
            p.error("compile .llc to .llcir or compatible LLQIR only")
        if suffix == "llcir" and fmt != "llcir":
            p.error("an .llcir output requires LLCIR 1 validation")
        if fmt == "cudaq" and a.dst is None:
            p.error("select CUDA-Q explicitly with export --to cudaq")
        if fmt not in (*FORMATS, "llcir", "cudaq"):
            p.error(f"unknown output format {fmt!r} (from {a.output}), use --to or one of "
                    + ", ".join("." + name for name in FORMATS))
    if a.command == "check-isa" or (a.command == "verify" and (a.isa or a.target)):
        from llvqm.physical import check_input
        isa = json.loads(a.isa.read_text()) if a.isa else a.target
        if a.isa and not isinstance(isa, dict):
            p.error("--isa requires a JSON object")
        fmt = a.fmt
        if a.command == "check-isa" and a.input == "-" and (a.target or "llvqm_isa" in isa):
            fmt = fmt or "qasm"
        result = check_input(a.input, isa, a.entry, fmt, a.include)
        print(json.dumps(result))
        return result["status"]
    ir = load(a.input, a.entry, a.fmt, a.include)
    if a.command == "verify":
        q, n = ir["qubits"], len(ir["blocks"])
        print(f"valid: {q} qubit{'s' if q != 1 else ''}, {n} block{'s' if n != 1 else ''}")
        return 0
    if a.command == "run":
        options = dict(bindings=a.bind, seed=a.seed, jit=a.jit, max_qubits=a.max_qubits)
        if source == "llc":
            # The checked LLCIR return block contains only false (-1) and
            # true (-2). Lean has already evaluated the entire computation.
            results = [dict(bits=[v == -2 for v in ir["blocks"][0]["output"]])]
        elif a.samples_file:
            results = run_samples(ir, _sample_rows(a.samples_file, ir), bindings=a.bind,
                                  jit=a.jit, max_qubits=a.max_qubits)
        elif a.shots == 1:
            results = [run(ir, a.samples, **options)]
        else:
            results = run_shots(ir, a.shots, **options)
        def bits(result):
            return "".join("1" if b else "0" for b in result["bits"])

        if a.counts:
            frequencies = Counter(map(bits, results))
            total = frequencies.total()
            summary = [dict(bits=key, count=n, fraction=n/total) for key, n in sorted(frequencies.items())]
            rows = [json.dumps(summary)] if a.json else [
                f"{row['bits']}\t{row['count']}\t{row['fraction']:.10g}" for row in summary]
        else:
            rows = [json.dumps(result) if a.json else bits(result) for result in results]
        data = ("\n".join(rows) + "\n").encode()
    elif a.command == "inspect":
        from llvqm.metrics import metrics
        from llvqm.qir import slots
        data = (json.dumps(dict(metrics(ir), result_slots=slots(ir)), indent=2) + "\n").encode()
    else:
        if a.command in ("opt", "replay") and a.bind:
            # Folding can remove the gate that would reject a bound angle.
            kernel(ir, "bind", bindings=a.bind)
        if a.command == "opt":
            ir, history = trace(ir, a.passes)
            if a.trace:
                a.trace.write_text(json.dumps(history, indent=2) + "\n")
        if a.command == "replay":
            ir = replay(ir, json.loads(a.trace.read_text()))
        data = export(ir, fmt, a.bind, target=a.target, version=a.qasm_version, consumer=a.consumer,
                      global_phase=getattr(a, "global_phase", "exact"))
    if a.output and a.output != "-":
        Path(a.output).write_bytes(data)
    else:
        sys.stdout.buffer.write(data)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, ImportError, OSError, LookupError, RuntimeError, TypeError) as e:
        print(f"llvqm: {e}", file=sys.stderr)
        sys.exit(1)
