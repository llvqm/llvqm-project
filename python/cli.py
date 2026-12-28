#!/usr/bin/env python3
import argparse
from collections import Counter
import json
from pathlib import Path
import sys
import tempfile
from llvqm import __version__, run, export, replay
from llvqm import machine, optimization, profile_cost
from llvqm.archive import library_paths, qar
from llvqm.debug_info import SourceMap, check_companion, publish, saved_map, sidecar
from llvqm.diagnostics import control_diagnostics, diagnostic_input, dispatch, emit, from_device, record_request_error
from llvqm.driver import Temps, diagnostics, preview, report
from llvqm.warnings import Warnings, add_options as warning_options
from llvqm.core import (CONTROL_PASSES, EXPORT_PHASE_HINT, PASSES, input_format, UnknownCapability, check_abi, compile_object,
                        compile_objects, conflicts, kernel, optimize_level, run_samples, run_shots, same_file)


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
    available = (*PASSES, *CONTROL_PASSES)
    for name in names:
        if name not in available:
            raise argparse.ArgumentTypeError(f"unknown pass {name!r}, choose from {', '.join(available)}")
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


def _libraries(parser):
    parser.add_argument("-L", dest="library_dirs", metavar="DIR", type=Path, action="append", default=[],
                        help="search DIR for .aq libraries in order (default: current directory)")
    parser.add_argument("-l", dest="libraries", metavar="NAME", action="append", default=[],
                        help="resolve imports from libNAME.aq (repeatable)")


def _source(parser, *, formats=FORMATS):
    parser.add_argument("input", help="source file or - for standard input")
    parser.add_argument("--from", dest="fmt", choices=formats)
    parser.add_argument("--entry", help="Lean expression, optionally followed by with { ... }")
    parser.add_argument("-I", "--include", action="append", default=[], help="directory of .olean or .oq modules")
    _libraries(parser)


def _output_format(a):
    src = input_format(a.input, a.fmt)
    return a.dst or Path(a.output or "").suffix[1:].lower() or ("llcir" if src == "llc" else "llqir")


def _compile_input(a, parser, locations):
    """Object creation must happen before load() specializes the source."""
    src = a.fmt or ("llq" if a.input == "-" else Path(a.input).suffix[1:])
    dst = _output_format(a)
    if a.output and Path(a.output).suffix == ".oq" and dst != "oq":
        parser.error(".oq output conflicts with --to " + dst)
    if dst == "oq":
        if not a.output or Path(a.output).suffix != ".oq":
            parser.error("object output requires -o FILE.oq")
        if src not in ("llq", "llc", "lean"):
            parser.error("object output requires .llq, .llc or .lean input")
        if a.entry is not None or a.bind or a.target or a.consumer or a.qasm_version != "3.0":
            parser.error(".oq output does not accept --entry, --bind or OpenQASM options")
        from llvqm.abi import Session
        compile_object(a.input, a.output, a.include, a.root, session=Session(debug=a.debug_info))
        return None
    from llvqm.core import read_program
    return read_program(a.input, a.entry, a.fmt, a.include, locations=locations,
                        root=a.root, debug=a.debug_info, verify_only=True)


def _bindings(parser):
    parser.add_argument("--bind", type=_binding, action="append", default=[], metavar="NAME=ANGLE")


def qjit_command(argv):
    from llvqm import FamilySession
    from llvqm.control_jit import ControlRequests
    from llvqm.artifacts import strict_json
    p = argparse.ArgumentParser(prog="llvqm qjit", allow_abbrev=False, description=(
        "Load a portable control program or trusted .llq host. Read JSON requests, one per line, "
        "and write one LLVM ORC execution record per request."))
    p.add_argument("input", type=Path, help="LLC/LLQ 2, checked IR 2 or a trusted LLQ 1 qjit host")
    p.add_argument("--max-steps", type=_natural, help="per-shot limit for version 2")
    _bindings(p)
    p.add_argument("-I", "--include", action="append", default=[], help="built Lean modules")
    p.add_argument("--request", action="append", help="JSON request, repeat or omit to read stdin")
    p.add_argument("--max-qubits", type=_natural, default=20)
    draws = p.add_mutually_exclusive_group()
    draws.add_argument("--samples", type=_path_samples)
    draws.add_argument("--seed", type=_natural)
    p.add_argument("--shots", type=int, help="run each instance several times in one batch")
    p.add_argument("--counts", action="store_true", help="group the shots by decoded value")
    a = p.parse_args(argv)
    diagnostic_input(a.input)
    if a.counts and a.shots is None:
        p.error("--counts requires --shots")
    if a.shots is not None and a.shots < 1:
        p.error("--shots must be positive")
    if a.shots is not None and a.samples is not None:
        p.error("--samples requires a single shot, use --seed with --shots instead")
    status = 0
    control = a.input.suffix.lower() in (".llcir", ".llqir", ".ir", ".json", ".llc")
    if not control:
        with a.input.open("rb") as f:
            control = f.readline().strip() in (b"llq 2", b"llc 2")
    if control:
        manager = ControlRequests(a.input, a.include, a.max_qubits, a.bind, a.max_steps)
    else:
        if a.bind or a.max_steps is not None:
            p.error("--bind and --max-steps require version 2")
        manager = FamilySession(a.input, paths=a.include, max_qubits=a.max_qubits)
    with manager as session:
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
                record_request_error(exc)
                text = json.dumps({"error": str(exc)})
            print(text, flush=True)
    return status


def _optimization(parser, *, debug=False, allow_pipeline=True):
    for level, description in zip(optimization.LEVELS, (
        "preserve the input circuit (driver default)", "cancel adjacent inverse gates",
        "also merge compatible Rz rotations",
        "also group independent gates to reduce worst-path multi-qubit gates, then depth",
        "preserve every checked IR stop and its execution order",
        "minimize static instructions with local simplification",
        "also search independent groupings for a strict size reduction",
    ), strict=True):
        parser.add_argument(f"-O{level}", action="store_const", const=level, dest="level", help=description)
    if allow_pipeline:
        parser.add_argument("--passes", type=_passes, help="ordered list of passes from " +
                            ", ".join((*PASSES, *CONTROL_PASSES)))
    if debug:
        return
    parser.add_argument("-fopt-info", action="store_true", help="explain applied logical optimizations")
    parser.add_argument("-fopt-info-missed", action="store_true", help="explain missed logical optimizations")
    for name in (*PASSES, optimization.GROUP):
        for enabled, start in ((True, "-f"), (False, "-fno-")):
            args = [start + name]
            if name in optimization.CANCELLATIONS:
                args.append(start + "cancel-" + name)
            parser.add_argument(*args, dest="pass_flags", action="append_const", const=(name, enabled),
                                help=argparse.SUPPRESS)


def _configure_optimization(a, parser, *, driver=False):
    passes = getattr(a, "passes", None)
    flags = getattr(a, "pass_flags", None) or ()
    if passes is not None and (a.level is not None or flags):
        parser.error("choose either --passes or an optimization level and individual pass flags")
    a.optimization = optimization.Options(None if passes is None else tuple(passes), tuple(flags),
                                          getattr(a, "fopt_info", False), getattr(a, "fopt_info_missed", False))
    if passes is None and getattr(a, "level", None) is None and (driver or flags and a.command != "opt"):
        a.level = 0


def _debug_options(parser):
    parser.add_argument("-g", dest="debug_info", action="store_true",
                        help="write OUTPUT.debug.json for llvqm debug, retain source paths in .oq")
    parser.add_argument("-g0", dest="debug_info", action="store_false", help="disable -g (default)")


def _compile_objects(a, parser, deps):
    from llvqm.abi import Session
    if a.entry is not None or a.stage or a.bind or a.max_qubits is not None:
        parser.error("-c does not accept --entry, --stage, --bind or --max-qubits")
    if a.output is not None:
        if len(a.inputs) > 1:
            parser.error("-c cannot use -o with multiple inputs")
        if a.output.suffix != ".oq":
            parser.error("-c requires an output path ending in .oq")

    for source in a.inputs:
        if source.suffix not in (".llq", ".llc", ".lean"):
            parser.error(f"-c requires .llq, .llc or .lean inputs, got {source}")
    outputs = [a.output or Path(source.name).with_suffix(".oq") for source in a.inputs]
    if any(conflicts(out, a.inputs) for out in outputs):
        parser.error("-c cannot overwrite an input")
    if deps:
        deps.owners = a.inputs
        deps.check_outputs(outputs)
    if a.dry_run:
        return preview(a, deps, objects=outputs)
    session = Session(dependencies=deps, temps=a.temps, debug=a.debug_info)
    if len(outputs) > 1:
        # Use the destination filesystem's case and Unicode rules before replacing any objects.
        with tempfile.TemporaryDirectory(dir=".") as tmp:
            for output in outputs:
                try:
                    (Path(tmp)/output.name).touch(exist_ok=False)
                except FileExistsError:
                    parser.error(f"duplicate output {output}")

        compile_objects(a.inputs, outputs, a.include, a.root, session=session)
    else:
        compile_object(a.inputs[0], outputs[0], a.include, a.root, session=session)


def _emit_ir(a, parser, deps):
    from llvqm.deps import staged_dependencies
    from llvqm.qlink import HOST_STAGES, compile_ir
    if a.check_abi or a.allow_legacy:
        parser.error("-S does not accept --check-abi or --allow-legacy")
    if a.max_qubits is not None and not HOST_STAGES.intersection(a.stage):
        parser.error("-S accepts --max-qubits only for --stage llvm, bitcode, asm or all")
    inputs = {path.resolve() for path in a.inputs}
    if a.cost:
        inputs.update(path.resolve() for path in a.cost.paths)
    if a.output is not None:
        if len(a.stage) != 1:
            parser.error("-S cannot use -o with multiple outputs, select a single --stage")
        if str(a.output) == "-" and deps:
            parser.error("-MD and -MMD need a named IR output")
        if str(a.output) == "-" and a.debug_info:
            parser.error("-g needs a named output")
        if a.stage == ["device"] and str(a.output) != "-":
            machine.check_output(a.inputs, a.output)
        if conflicts(a.output, inputs):
            parser.error("-S cannot overwrite an input")
        if a.output.suffix.lower() in (".llq", ".llc", ".lean", ".oq", ".aq", ".olean"):
            parser.error("-S cannot write a source, object or library file")
    if a.dry_run:
        return preview(a, deps)
    debug_outputs = [] if a.debug_info else None
    outputs = compile_ir(a.inputs, entry=a.entry, paths=a.include, root=a.root, bindings=a.bind,
                         dependencies=deps, level=a.level, stages=a.stage,
                         max_qubits=20 if a.max_qubits is None else a.max_qubits, temps=a.temps,
                         warnings=a.warnings, debug_outputs=debug_outputs, arch=a.march, tune=a.mtune,
                         options=a.optimization, device_inputs=a.device_inputs, cost=a.cost)
    if a.output is not None:
        if len(outputs) != 1:
            parser.error("-S cannot use -o with multiple outputs, omit -o or select one with --entry")
        if a.output.suffix == ".llcir":
            if a.stage[0] not in ("checked", "bound", "llqir", "lowered"):
                parser.error("an .llcir output requires a classical IR stage")
            export(json.loads(outputs[0][1]), "llcir")
        if str(a.output) == "-":
            if a.temps:
                a.temps.publish()
            report("write", "-")
            sys.stdout.buffer.write(outputs[0][1])
            return
        outputs = [(a.output, outputs[0][1])]
    elif any(conflicts(path, inputs) for path, _ in outputs):
        parser.error("-S cannot overwrite an input")

    # All implicit destinations share the working directory. Stage on that
    # filesystem so name collisions follow its case and Unicode rules.
    names = [path for path, _ in outputs]
    if a.debug_info and any(conflicts(sidecar(path), inputs) for path in names):
        parser.error("debug output conflicts with an input")
    if deps:
        deps.check_outputs(names, debug=a.debug_info)
    if debug_outputs is not None:
        # Check the entire batch before publishing any of its outputs.
        for path in names:
            check_companion(path)
        outputs.extend((sidecar(path), data) for path, data in zip(names, debug_outputs, strict=True))
    parent = outputs[0][0].parent
    parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=parent) as tmp:
        for path, data in outputs:
            if path.is_dir():
                parser.error(f"output is a directory: {path}")
            try:
                with (Path(tmp)/path.name).open("xb") as f:
                    f.write(data)
            except FileExistsError:
                parser.error(f"duplicate output {path}")
        with staged_dependencies(deps, names):
            if a.temps:
                a.temps.publish(path for path, _ in outputs)
            for path in names:
                staged = Path(tmp)/path.name
                publish(staged, path, sidecar(staged) if a.debug_info else None)


def _dependency_args(p):
    from llvqm.deps import quote
    modes = p.add_mutually_exclusive_group()
    for flag, help_text in [
        ("-M", "print Make rules for the named .llq sources without compiling"),
        ("-MM", "like -M, omit .olean modules found outside -I directories"),
        ("-MD", "also write a .d file beside each output"),
        ("-MMD", "like -MD, omit .olean modules found outside -I directories"),
    ]:
        modes.add_argument(flag, action="store_const", const=flag, dest="depmode", help=help_text)
    p.add_argument("-MF", type=Path, metavar="FILE", help="combine dependency rules in FILE (- for stdout)")
    p.add_argument("-MT", action="append", dest="targets", metavar="TARGET", help="set the Make target verbatim")
    p.add_argument("-MQ", action="append", dest="targets", metavar="TARGET",
                   type=lambda value: quote(value, target=True), help="set a literal Make target with quoting")
    p.add_argument("-MP", action="store_true", help="add dummy rules for imported modules")


def _dependency_options(a, p):
    from llvqm.deps import Dependencies
    if not a.depmode:
        if a.MF or a.targets or a.MP:
            p.error("-MF, -MT, -MQ and -MP require -M, -MM, -MD or -MMD")
        return None
    if a.check_abi or a.abi_profile:
        p.error("dependency output is incompatible with ABI inspection")
    if any(not t.strip() or "\n" in t or "\r" in t for t in a.targets or ()):
        p.error("expected a nonempty single-line Make target")
    if a.depmode in ("-M", "-MM"):
        if any(x.suffix not in (".llq", ".llc", ".lean") for x in a.inputs):
            p.error("-M and -MM require .llq, .llc or .lean inputs, use -I for compiled dependencies")
        if a.emit_ir or a.entry is not None or a.stage or a.bind or a.max_qubits is not None or a.allow_legacy:
            p.error("-M and -MM scan imports only, use -MD or -MMD while building")
        if a.output and a.MF:
            p.error("choose either -MF or -o for dependency-only output")
        a.MF = a.MF or a.output or Path("-")
    return Dependencies(a)


def _device_options(parser):
    parser.add_argument("--inputs", dest="device_inputs", metavar="JSON",
                        help="bind version 2 input ports to constants for a device file")
    profile_cost.add_options(parser)


def _device_request(a, parser, *, enabled=True):
    from llvqm.artifacts import strict_json
    a.cost = profile_cost.options(a)
    if (a.cost or a.device_inputs is not None) and not enabled:
        parser.error("--inputs and placement profiles require a device output. Choose -march and emit a device file.")
    if a.device_inputs is not None:
        values = strict_json(a.device_inputs.encode())
        if not isinstance(values, dict):
            parser.error("--inputs requires a JSON object")
        a.device_inputs = values


def driver_command(argv, *, link_only=False):
    description = ("Link LLVQM modules or one saved IR into a simulator or checked device file." if link_only else
                   "Build a local simulator, a checked device file, .oq modules or intermediate representations.")
    p = argparse.ArgumentParser(prog="llvqm qlink" if link_only else "llvqm", allow_abbrev=False,
                                description=description,
                                epilog="@FILE reads arguments from a UTF-8 response file, with quotes and nested @FILE.")
    p.set_defaults(emit_ir=False)
    warning_options(p)
    p.add_argument("-v", "--verbose", action="store_true", help="print the toolchain and commands to stderr")
    p.add_argument("-###", dest="dry_run", action="store_true",
                   help="show the plan on stderr without compiling or writing files")
    p.add_argument("-save-temps", "-save-temps=obj", dest="save_temps", action="store_const", const="obj",
                   help="retain intermediates in OUTPUT.temps beside the output")
    p.add_argument("-save-temps=cwd", dest="save_temps", action="store_const", const="cwd",
                   help="retain OUTPUT.temps in the current directory")
    if not link_only:
        _dependency_args(p)
        mode = p.add_mutually_exclusive_group()
        mode.add_argument("-E", dest="expand", action="store_true",
                          help="show LLVQM syntax expansion before type checking")
        mode.add_argument("-fsyntax-only", dest="syntax_only", action="store_true",
                          help="check imports, declarations and entries without running the program")
        mode.add_argument("-c", action="store_true", dest="compile_only",
                          help="compile each .llq, .llc or .lean to NAME.oq without executing its entries")
        mode.add_argument("-S", action="store_true", dest="emit_ir",
                          help="save each entry at the requested --stage (default: NAME.llqir)")
    _optimization(p)
    for dest, flag, description in (
        ("lto", "lto", "quantum IR optimization across coherent --stage boundaries"),
        ("host_lto", "host-lto", "LLVM link-time optimization of host code"),
    ):
        p.add_argument("-f" + flag, action="store_true", dest=dest, help="enable " + description)
        p.add_argument("-fno-" + flag, action="store_false", dest=dest, help="disable " + description)
    _debug_options(p)
    machine.add_options(p)
    _device_options(p)
    p.add_argument("-arch", dest="cpu", choices=("arm64", "x86_64"),
                   help="host executable CPU (default: native, cross builds on macOS)")
    p.add_argument("--lean-sdk", type=Path, help="target Lean installation for a macOS version 2 executable")
    p.add_argument("--linker", choices=("python", "rust"),
                   help="host executable linker (default: python, experimental: rust)")
    p.add_argument("-mmacosx-version-min", dest="minimum", metavar="VERSION",
                   help="minimum macOS version for the host executable")
    p.add_argument("inputs", nargs="*", type=Path, metavar="INPUT",
                   help=".llq, .llc, .lean and .oq in any order (imports first), or one .llqir or .llcir")
    p.add_argument("-o", "--output", type=Path,
                   help="output path (a.out locally, a.qasm, a.json or a.bc with -march)" +
                        ("" if link_only else ". Use one output with -c or -S"))
    p.add_argument("-I", "--include", action="append", default=[], help="directory of .oq or .olean dependencies")
    _libraries(p)
    p.add_argument("--root", type=Path, help="base directory for module names")
    p.add_argument("--check-abi", action="store_true",
                   help="validate .oq dependencies and print ABI manifests as JSON without linking")
    p.add_argument("--abi-profile", action="store_true",
                   help="print the local ABI profile and its artifact inventory as JSON, without inputs")
    p.add_argument("--allow-legacy", action="store_true",
                   help="allow trusted unmarked .oq inputs when linking, with a warning")
    p.add_argument("--entry", help="override defaults with a public Lean expression or control application")
    stage_help = ("prepend a coherent, zero-output circuit (repeatable). "
                  "Use an expression for modules or a .llqir path for a saved .llqir entry")
    if not link_only:
        from llvqm.qlink import STAGE_SUFFIXES
        stage_help = (f"with -S: {', '.join(STAGE_SUFFIXES)}, device (requires -march), all (repeatable). "
                      f"When linking: {stage_help}")
    p.add_argument("--stage", action="append", default=[], metavar="EXPR" if link_only else "NAME|EXPR",
                   help=stage_help)
    p.add_argument("--max-qubits", type=_natural, help="simulation limit (default 20, maximum 24)")
    _bindings(p)
    # argparse otherwise treats -MFfile as -M with a value.
    flags = list(argv)
    for i, arg in enumerate(flags):
        if arg == "--":
            break
        if arg[:3] in ("-MF", "-MT", "-MQ") and len(arg)>3 and arg[3] != "=":
            flags[i] = arg[:3]+"="+arg[3:]
    # argparse's second pass would re-interpret leading '-' after '--'.
    end = flags.index("--") if "--" in flags else len(flags)
    a = p.parse_intermixed_args(flags[:end])
    a.inputs.extend(map(Path, flags[end + 1:]))
    _configure_optimization(a, p, driver=True)
    a.mtune = a.mtune or a.march
    if a.march == "generic":
        a.march = None
    a.warnings = Warnings(a.warning_flags)
    with diagnostics(a, p.prog, argv):
        try:
            return _request(a, p, link_only, argv)
        except UnknownCapability as exc:
            if not a.march:
                raise
            print(f"{p.prog}: unverified: {exc}", file=sys.stderr)
            return 3


def _request(a, p, link_only, argv):
    from llvqm.executable import Target
    from llvqm.qlink import SAVED
    linking = not (a.check_abi or a.abi_profile or not link_only and
                   (a.compile_only or a.emit_ir or a.expand or a.syntax_only or a.depmode in ("-M", "-MM")))
    native_link = linking and not a.march
    if a.linker and not native_link:
        p.error("--linker requires a host executable link")
    if a.host_lto and not native_link:
        p.error("-fhost-lto requires a host executable link. Omit it for a device file or intermediate output.")
    if a.lto and not linking:
        p.error("-flto is a link option. Use it when linking the inputs with llvqm or qlink.")
    if (a.cpu or a.lean_sdk or a.minimum) and not native_link:
        p.error("-arch, --lean-sdk and -mmacosx-version-min apply only to executable links")
    a.target = Target.select(a.cpu, a.minimum, a.lean_sdk) if native_link else None
    flags = [arg for arg in argv if arg not in ("-v", "--verbose", "-###")]
    if a.abi_profile:
        if flags != ["--abi-profile"]:
            p.error("--abi-profile takes no inputs or other options")
        if a.dry_run:
            report("check-abi", "--abi-profile")
        else:
            print(json.dumps(check_abi([], inventory=True), sort_keys=True))
        return 0
    if not a.inputs:
        if not flags and (a.verbose or a.dry_run):
            return 0
        if a.libraries:
            p.error("-l requires a .llq or .oq input that imports the desired modules")
        p.error("expected at least one input")
    diagnostic_input(a.inputs[0])
    if not link_only and a.emit_ir:
        from llvqm.qlink import emission_stages
        if not a.stage and any(x.suffix in SAVED for x in a.inputs):
            p.error("-S expects .llc, .lean, .llq or .oq inputs, select --stage to process saved .llqir or .llcir data")
        try:
            a.stage = emission_stages(a.stage, a.march)
        except ValueError as exc:
            p.error(str(exc))
    _device_request(a, p, enabled=a.march and (linking or a.emit_ir and "device" in a.stage))
    a.stage_files = ([Path(stage) for stage in a.stage] if linking and a.inputs[0].suffix in SAVED else [])
    if any(x.suffix == ".aq" for x in a.inputs):
        p.error("use -L DIR -lNAME to resolve imports from DIR/libNAME.aq")
    if (a.libraries or a.library_dirs) and any(x.suffix in SAVED for x in a.inputs):
        p.error(".llqir input does not accept -L or -l")
    if a.output and any(path.suffix in SAVED and same_file(sidecar(path), a.output)
                        and (a.debug_info or sidecar(path).exists()) for path in [*a.inputs, *a.stage_files]):
        p.error("cannot overwrite an input's debug information")
    if a.dry_run:
        return _drive(a, p, link_only)
    with library_paths(a) as a.include:
        return _drive(a, p, link_only)


def _drive(a, p, link_only):
    if not link_only and (a.expand or a.syntax_only):
        from llvqm.inspection import inspect
        if (a.depmode or a.MF or a.targets or a.MP or a.save_temps or a.check_abi or a.allow_legacy or
                a.stage or a.bind or a.max_qubits is not None or a.output and not (a.expand and str(a.output) == "-")):
            p.error("-E and -fsyntax-only do not produce build, ABI or dependency outputs")
        if a.dry_run:
            report("llvqm", "-E" if a.expand else "-fsyntax-only", *a.inputs)
        else:
            sys.stdout.write(inspect(a.inputs, a.include, a.root, expand=a.expand, entry=a.entry))
        return 0
    deps = None if link_only else _dependency_options(a, p)
    if deps and a.depmode in ("-M", "-MM"):
        if a.dry_run:
            report("llvqm", "--make-deps", *a.inputs, "-MF", deps.dest)
        else:
            deps.scan(a.include, a.root)
        return 0
    a.temps = Temps(a, deps) if a.save_temps and not a.dry_run else None
    if not link_only and a.emit_ir:
        _emit_ir(a, p, deps)
        return 0
    if not link_only and a.compile_only:
        if a.check_abi or a.allow_legacy:
            p.error("-c requires verified dependencies and cannot use --check-abi or --allow-legacy")
        _compile_objects(a, p, deps)
        return 0
    if a.check_abi:
        if (a.output or a.entry is not None or a.stage or a.bind or a.max_qubits is not None
                or a.march or a.mtune != "generic"
                or a.allow_legacy or any(x.suffix != ".oq" for x in a.inputs)):
            p.error("--check-abi accepts only .oq inputs, -I, -L, -l and --root")
        if a.dry_run:
            report("check-abi", *a.inputs)
        else:
            print(json.dumps(check_abi(a.inputs, a.include, a.root), sort_keys=True))
        return 0
    from llvqm.qlink import link, check_link_output
    if a.march and a.max_qubits is not None:
        p.error("--max-qubits is a local simulator limit, -march uses the device capacity")
    output = a.output or machine.default_output(a.march)
    if deps:
        deps.check_outputs([output], debug=a.debug_info)
    if a.dry_run:
        if a.march:
            machine.check_output([*a.inputs, *a.stage_files, *(a.cost.paths if a.cost else ())], output)
        else:
            check_link_output([*a.inputs, *a.stage_files], output)
        preview(a, deps)
        return 0
    link(a.inputs, output, entry=a.entry, stages=a.stage, paths=a.include,
         root=a.root, bindings=a.bind, max_qubits=20 if a.max_qubits is None else a.max_qubits,
         allow_legacy=a.allow_legacy, dependencies=deps, level=a.level, temps=a.temps, warnings=a.warnings,
         debug=a.debug_info, arch=a.march, tune=a.mtune, target=a.target, options=a.optimization,
         lto=a.lto, host_lto=a.host_lto, linker=a.linker or "python", device_inputs=a.device_inputs, cost=a.cost)
    return 0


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
    if conflicts(a.output, [a.manifest, *a.records]):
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
    _source(p, formats=(*FORMATS, "oq"))
    _device_options(p)
    warning_options(p)
    p.add_argument("-o", "--output", default="llvqm-build", help="parent of the new run directory")
    p.add_argument("--report", type=Path, help="write a self-contained HTML report")
    p.add_argument("--path-samples", action="append", type=_path_samples, default=[],
                   help="replay additional paths for --report (repeatable)")
    targets = p.add_mutually_exclusive_group()
    targets.add_argument("--target", action="append", help="repeat or comma-separate kingston, forte, h2 or use all")
    targets.add_argument("-march", choices=machine.DEVICES, help="build for one pinned device")
    _bindings(p)
    p.add_argument("--global-phase", choices=("exact", "projective"), default="exact",
                   help="preserve the scalar (default) or certify a standalone terminal readout")
    cost = p.add_mutually_exclusive_group()
    cost.add_argument("--objective", choices=list(OBJECTIVES))
    machine.add_tune(cost, default=None)
    p.add_argument("--budget", type=int, default=DEFAULT_BUDGET, help=f"1 through {MAX_BUDGET}")
    p.add_argument("--seed", type=_natural, default=0)
    p.add_argument("--simulate", action="store_true")
    p.add_argument("--samples", type=_path_samples, help="comma-separated draws, implies --simulate")
    p.add_argument("--jit", action="store_true", help="also compare with the local LLVM JIT")
    p.add_argument("--max-qubits", type=_natural, default=20)
    p.add_argument("--json", action="store_true")
    a = p.parse_args(argv)
    diagnostic_input(a.input)
    _device_request(a, p)
    if a.cost and a.report and conflicts(a.report, a.cost.paths):
        p.error("cannot replace a placement input with a report")
    try:
        names = devices([name for group in a.target for name in group.split(",")] if a.target else a.march)
    except ValueError as exc:
        p.error(str(exc))
    a.objective = a.objective or a.mtune or a.march or "two-qubit"
    if a.objective == "generic":
        a.objective = "two-qubit"
    if a.path_samples and a.report is None:
        p.error("--path-samples requires --report")
    if a.report and a.input != "-" and same_file(a.report, a.input):
        p.error("cannot replace the input with a report")
    if not 1 <= a.budget <= MAX_BUDGET:
        p.error(f"--budget must be between 1 and {MAX_BUDGET}")
    with library_paths(a) as paths:
        result = build(a.input, targets=names, output_dir=a.output, entry=a.entry, fmt=a.fmt,
                       paths=paths, bindings=a.bind, objective=a.objective, budget=a.budget,
                       global_phase=a.global_phase,
                       seed=a.seed, simulate=a.simulate, samples=a.samples, jit=a.jit, max_qubits=a.max_qubits,
                       report=a.report, report_paths=a.path_samples, warnings=Warnings(a.warning_flags),
                       inputs=a.device_inputs, cost=a.cost)
    print(json.dumps(result, allow_nan=False) if a.json else describe(result))
    for issue in result["diagnostics"]:
        emit(from_device(issue))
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
    from llvqm import control_debug
    from llvqm.debug import Debugger, KINDS, describe, describe_comparison
    p = argparse.ArgumentParser(prog="llvqm debug",
                                description="Replay a circuit or an executable built with -g. "
                                            "Read INPUT.debug.json automatically when available.")
    _source(p)
    _bindings(p)
    p.add_argument("--samples", type=_path_samples, help="comma-separated replay draws including resets")
    p.add_argument("--seed", type=_natural, default=0)
    p.add_argument("--step", type=_natural, default=0, help="starting event index, zero based")
    p.add_argument("--break", choices=(*KINDS, "compute", "host", "fail"), dest="kind")
    p.add_argument("--inputs", help="input ports for a portable version 2 debug build")
    p.add_argument("--events", type=Path, help="recorded version 2 observation with --trace-limit N")
    p.add_argument("--max-steps", type=_natural, help="limit a live version 2 breakpoint search")
    p.add_argument("--occurrence", type=int, default=1, help="nth matching event starting at --step")
    p.add_argument("--wire", type=_natural)
    p.add_argument("--line", type=_natural, help="match any source line contributing to an instruction")
    p.add_argument("--file", help="match the recorded source path, optionally together with --line")
    p.add_argument("--back", type=_natural, default=0, help="move backward after the breakpoint")
    p.add_argument("--max-qubits", type=_natural, default=20)
    p.add_argument("--max-amplitudes", type=_natural, default=256)
    p.add_argument("--offset", type=_natural, default=0, help="first amplitude index")
    p.add_argument("--diff", action="store_true", help="compare every optimization stage")
    _optimization(p, debug=True)
    machine.add_tune(p)
    p.add_argument("--jit", action="store_true", help="compare Lean and the local ORC path at each stage")
    p.add_argument("--against", type=Path, action="append", default=[],
                   help="append a comparison file after the chosen passes (repeatable)")
    p.add_argument("--json", action="store_true")
    a = p.parse_args(argv)
    if a.occurrence < 1:
        p.error("--occurrence must be positive")
    if a.level is not None and a.passes is not None:
        p.error("choose either an optimization level or --passes")
    if a.mtune != "generic" and a.level is None:
        p.error("debug -mtune requires an optimization level such as -O3")
    if stop := control_debug.stop(a):
        print(json.dumps(stop, allow_nan=False) if a.json else control_debug.describe(stop))
        return 0
    if a.inputs is not None or a.events or a.max_steps is not None:
        p.error("--inputs, --events and --max-steps need a version 2 output built with -g")
    with library_paths(a) as paths:
        session = Debugger(a.input, a.samples, fmt=a.fmt, entry=a.entry, paths=paths,
                           bindings=a.bind, seed=a.seed,
                           max_qubits=a.max_qubits, max_amplitudes=a.max_amplitudes, offset=a.offset)
    if a.step:
        session.seek(a.step)
    if any(v is not None for v in (a.kind, a.wire, a.line, a.file)) or a.occurrence != 1:
        session.until(a.kind, wire=a.wire, line=a.line, file=a.file, occurrence=a.occurrence, include_current=True)
    if a.back:
        session.back(a.back)
    data = session.record()
    if a.diff or a.jit or a.against or a.level is not None:
        data["comparison"] = session.compare(passes=a.passes, level=a.level, tune=a.mtune,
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
    with library_paths(a) as paths:
        data = reduce_circuit(a.input, mode=a.mode, entry=a.entry, fmt=a.fmt, paths=paths,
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


def _results(results, args):
    def bits(result):
        return "".join("1" if b else "0" for b in result["bits"])

    if args.counts:
        frequencies = Counter(map(bits, results))
        total = frequencies.total()
        summary = [dict(bits=key, count=n, fraction=n/total) for key, n in sorted(frequencies.items())]
        rows = [json.dumps(summary)] if args.json else [
            f"{row['bits']}\t{row['count']}\t{row['fraction']:.10g}" for row in summary]
    else:
        rows = [json.dumps(result) if args.json else bits(result) for result in results]
    return ("\n".join(rows) + "\n").encode()


def _control_run(a, ir, parser, *, transform=None, checkpoint_info=None):
    from llvqm import ControlSession
    from llvqm.artifacts import strict_json

    if a.samples_file:
        parser.error("live execution accepts --samples or --seed")
    if a.jit and isinstance(ir, dict) and ir["format"] == "llvqm.ir/1":
        parser.error("live qJIT sessions require version 2")
    if a.session and (a.input == "-" or a.output or a.shots is not None or a.counts):
        parser.error("--session advances one shot from stdin and writes observations to stdout")
    if a.trace_limit and a.counts:
        parser.error("--trace-limit requires individual shots")
    if a.trace_limit:
        a.json = True
    inputs = strict_json(a.inputs.encode()) if a.inputs is not None else {}
    if not isinstance(inputs, dict):
        parser.error("--inputs requires a JSON object")
    if transform:
        ir = ir.optimized(transform, host_bindings=a.bind)
    capacity = 20 if a.max_qubits is None else a.max_qubits
    if a.save_checkpoint or a.restore_checkpoint:
        from llvqm.checkpoint import MAX_QUBITS
        capacity = min(capacity, MAX_QUBITS)
    if a.restore_checkpoint:
        live = ControlSession.restore(ir, a.restore_checkpoint, max_qubits=capacity, trace_limit=a.trace_limit)
    else:
        live = ControlSession(ir, inputs, samples=a.samples, seed=a.seed, bindings=() if transform else a.bind,
                              max_qubits=capacity, trace_limit=a.trace_limit, jit=a.jit)
    if (a.restore_checkpoint or a.save_checkpoint) and (a.level is not None or a.optimization.requested):
        def specialize(program, bindings):
            a.bind = bindings
            return _optimize_tool(a, program, checkpoint_info)[0]
        live._specialize_checkpoint(specialize)
    try:
        with live as session:
            result = session.advance(0)
            if "draws" not in result and (a.shots is not None or a.counts or a.samples is not None
                                          or a.seed is not None or a.max_qubits is not None):
                parser.error("classical IR takes --inputs and no quantum execution options")
            if a.save_checkpoint:
                result = session.advance(a.max_steps)
                session.save_checkpoint(a.save_checkpoint)
                print(json.dumps(result))
                return 0
            if a.session:
                for line in sys.stdin:
                    try:
                        count = _natural(line.strip())
                    except (ValueError, argparse.ArgumentTypeError):
                        parser.error("expected one nonnegative step count per line")
                    result = session.advance(count)
                    print(json.dumps(result), flush=True)
                    if result["status"] != "running":
                        return 0 if result["status"] == "returned" else 1
            else:
                def completed():
                    nonlocal result
                    for i in range(a.shots or 1):
                        if i:
                            session.restart()
                        result = session.advance(a.max_steps) if a.max_steps is not None else session.run()
                        if result["status"] != "returned":
                            break
                        yield result

                # Consume the whole batch before publishing anything. Counts
                # need to retain only the distinct output words.
                data = _results(completed(), a)
    except KeyboardInterrupt:
        print("llvqm: execution cancelled", file=sys.stderr)
        return 130
    if result["status"] != "returned":
        limited = result["status"] == "running"
        if limited:
            result["status"] = "step_limit"
        reason = result.get("message", result["status"])
        message = (f"llvqm: {reason} at block {result['block']}, instruction {result['instruction']}"
                   f" after {result['steps']} steps")
        print(json.dumps(result) if a.json else message, file=sys.stderr)
        return 3 if limited else 1
    if a.output and a.output != "-":
        Path(a.output).write_bytes(data)
    else:
        sys.stdout.buffer.write(data)
    return 0


def main():
    # Treat bare -O as -O1 without letting argparse consume the next input
    # or interpret an invalid level as a cluster of short options.
    for i, arg in enumerate(sys.argv[1:], 1):
        if arg == "--":
            break
        if arg == "-O":
            sys.argv[i] = "-O1"
    if sys.argv[1:] in (["-h"], ["--help"]):
        print(f"""LLVQM {__version__} · Compile, check and replay quantum circuits

Usage
  llvqm -E INPUT... [-I DIR] [--root DIR]
  llvqm -fsyntax-only INPUT... [-I DIR] [--root DIR] [--entry EXPR]
  llvqm -M INPUT.llq... [-I DIR] [-MF FILE] [-MT TARGET]
  llvqm -c -MD INPUT.llq [-o FILE.oq] [-I DIR] [-MF FILE]
  llvqm -c INPUT... [-I DIR] [--root DIR]
  llvqm -c INPUT.llq -o FILE.oq [-I DIR] [--root DIR]
  llvqm -S INPUT... [--stage NAME] [--entry EXPR] [-o FILE] [-I DIR] [--root DIR]
  llvqm [-v] [-###] [-save-temps[=obj|cwd]] INPUT... [-o PROGRAM]
  llvqm INPUT.llqir [-o PROGRAM] [--bind NAME=ANGLE] [--max-qubits N]
  llvqm --check-abi INPUT.oq... [-I DIR] [--root DIR]
  llvqm --abi-profile
  llvqm INPUT... [-o PROGRAM] [-O0|-O1|-O2|-O3|-Og|-Os|-Oz] [--entry EXPR] [-I DIR] [-L DIR] [-lNAME]
  qar rcs [--bundle-deps] LIBRARY.aq INPUT.oq...
  llvqm COMMAND INPUT [options]
  llvqm COMMAND --help
  llvqm --version

Device files
  build         Check, optimize and write files for kingston, forte, h2 or all
  verify-build  Read back the selected files from a build manifest
  report        Explore a saved build and measurement paths in offline HTML
  check-isa     Check a physical circuit against an instruction set

Debugging
  -fdiagnostics-color=auto|always|never
  -fdiagnostics-format=text|sarif-stderr|sarif-file
  -g, -g0       Save source positions in .oq or OUTPUT.debug.json, or disable them
  debug         Step through a sampled path or compare optimization and JIT
  reduce        Shrink a reproducible difference in a separate directory
  reproduce     Check the saved symptom against the reduced circuit

Circuit tools
  -E            Print syntax expansion of LLC and LLQ modules without running them
  -fsyntax-only Check declarations and entry types with no execution or build outputs
  -M, -MM       Print Make rules for the named sources without compiling them
  -MD, -MMD     Build as usual and write .d files (-MF FILE, -MT TARGET, -MQ TARGET, -MP)
  -c            Compile .llq, .llc and .lean to NAME.oq in dependency order, deferring entries
  -march=NAME   Output generic (a.out), kingston (a.qasm), forte (a.json) or h2 (a.bc)
  -mtune=NAME   Select the cost model independently (default: -march)
  -S            Save portable .llqir or .llcir, selecting a saved entry or --entry
  -S --stage    Select checked, bound, llqir, lowered, qir, llvm, bitcode, asm, device or all
  -v            Print toolchain, compilation steps and executed commands to stderr
  -###          Preview commands on stderr without compiling or writing outputs
  -save-temps   Keep intermediates in OUTPUT.temps beside the output (=obj) or in this directory (=cwd)
  -Wall         Warn about unused measurement results, qubits and angle parameters
  -Wextra       Warn about inverse pairs, zero Rz angles and repeated resets or measurements
  -Werror       Treat enabled circuit warnings as errors (-Wno-error=NAME for exceptions)
  -W[no-]NAME   Enable or disable one check. Use -Werror=NAME to enable it as an error
  -O0           Leave quantum circuits unoptimized (default)
  -O1, -O       Cancel adjacent inverse gates
  -O2           Also merge compatible Rz rotations and remove exact zero rotations
  -O3           Try independent gate groupings, minimizing worst-path multi-qubit gates then depth
  -Og           Preserve checked IR stops and execution order
  -Os, -Oz      Reduce static instructions, also try independent grouping at -Oz
  -fPASS, -fno-PASS   Override a logical pass, e.g. -fno-x, -fmerge-rz or -fgroup-wires
  -fopt-info, -fopt-info-missed   Report applied or missed transformations
  -flto         Optimize quantum IR across coherent --stage boundaries
  -fhost-lto    Optimize host code with LLVM at executable link time
  profile       Count visits and outcomes, or replay an offline placement comparison
  --inputs JSON       Bind version 2 device inputs
  --calibration FILE --noise-model FILE --profile-use FILE    Estimate placement costs
  --prefer-estimated  Prefer the lowest estimate among validated placements
  @FILE         Read UTF-8 arguments in place, including quotes and nested @FILE
  --passes LIST       Select an exact pipeline instead of a level or individual flags
  -arch CPU           Select arm64 or x86_64 on macOS, --lean-sdk DIR supplies a target Lean SDK
  --linker=rust       Use the experimental native Rust linker (default: python)
  -L DIR -lNAME Resolve imports from DIR/libNAME.aq during compilation, scanning or linking
  qar           Add or replace .oq members (rcs) or list a library (t)
  qnm, qobjdump, qsize  Inspect symbols, contents and sizes offline
  qstrip        Write a copy without optional debug information
  qlink         Link sources, objects or one .llqir or .llcir into an executable (default: a.out)
  compile       Write a .oq module or portable llvqm.ir/1 or llvqm.ir/2
  verify        Validate a circuit or check constraints with --target
  inspect       Show circuit metrics or version 2 control and host information
  opt           Optimize a circuit and optionally save a trace
  replay        Reapply a saved optimization trace
  run           Run a controller or circuit with Lean or LLVM ORC
  qjit          Run control inputs or a typed .llq family through LLVM ORC
  export        Write Lean source, QIR, OpenQASM, QPY, IR or CUDA-Q C++

Try from the source root
  bin/llvqm examples/bell.llq -o bell
  ./bell --samples .25,.25
  bin/llvqm examples/qlink/Prepare.llq examples/qlink/Bell.llq -o app
  bin/llvqm -c examples/qlink/Prepare.llq examples/qlink/Read.llq
  bin/qar rcs libpair.aq Prepare.oq Read.oq
  bin/llvqm examples/qlink/Bell.llq -L . -lpair -o app
  bin/llvqm -M examples/qlink/Bell.llq examples/qlink/Prepare.llq
  make -C examples/qlink -j2
  bin/llvqm -S examples/qlink/Bell.llq examples/qlink/Prepare.llq
  bin/llvqm -S -O3 --stage checked --stage llqir --stage qir examples/levels.llq
  bin/llvqm -g -O3 examples/levels.llq -o levels
  bin/llvqm debug levels --line 14 --samples .25
  bin/llvqm -march=kingston -mtune=h2 -O3 examples/bell.llq -o bell.qasm
  bin/llvqm Bell.llqir -o app
  bin/llvqm -c examples/bell.llq
  bin/llvqm bell.oq -o linked-bell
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
    if sys.argv[1:2] == ["qlink"]:
        return driver_command(sys.argv[2:], link_only=True)
    if sys.argv[1:2] == ["qar"]:
        return qar(sys.argv[2:])
    if len(sys.argv) > 1 and sys.argv[1] in ("qnm", "qobjdump", "qsize", "qstrip"):
        from llvqm.binutils import command
        return command(sys.argv[1], sys.argv[2:])
    if sys.argv[1:2] == ["profile"]:
        from llvqm.profile_cost import command
        return command(sys.argv[2:])
    tools = ("compile", "verify", "inspect", "opt", "run", "export", "replay", "check-isa")
    if len(sys.argv) > 1 and sys.argv[1] not in tools and sys.argv[1] != "--version":
        return driver_command(sys.argv[1:])
    p = argparse.ArgumentParser(prog="llvqm", allow_abbrev=False, description="Compile, check and execute Lean quantum circuits.")
    p.add_argument("--version", action="version", version="llvqm " + __version__)
    commands = p.add_subparsers(dest="command", required=True)
    inputs = {name: ("llc", "llcir", "qasm-ir2", "qir-ir2", "qpy-ir2") for name in tools if name != "check-isa"}
    for name in tools:
        sub = commands.add_parser(name, allow_abbrev=False)
        formats = FORMATS + inputs.get(name, ()) + (("oq",) if name in inputs else ())
        _source(sub, formats=formats)
        if name in ("compile", "verify", "run", "opt", "inspect", "export"):
            warning_options(sub)
        if name in ("compile", "run", "opt", "inspect", "export"):
            _optimization(sub, allow_pipeline=name != "run")
            machine.add_tune(sub)
        if name in ("compile", "opt", "export"):
            _debug_options(sub)
        if name in inputs:
            sub.add_argument("--root", type=Path, help="base directory for the .oq module name (default: its parent)")
        if name in ("verify", "check-isa"):
            target = sub.add_mutually_exclusive_group(required=name == "check-isa")
            target.add_argument("--isa", type=Path)
            target.add_argument("--target", choices=["ibm-kingston-composer-v1"])
        if name in ("opt", "replay"):
            sub.add_argument("--trace", type=Path, required=name == "replay")
        if name in ("compile", "export"):
            sub.add_argument("--inputs", help="bind version 2 input ports with a JSON object")
            sub.add_argument("--input-bits", type=_natural, help="width of unbound Nat inputs (1 to 64)")
        if name in ("compile", "opt", "replay", "export"):
            formats = FORMATS + {"export": ("cudaq", "llcir"), "compile": ("llcir", "oq")}.get(name, ("llcir",))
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
            draws.add_argument("--samples-file", type=Path, help="version 1 ORC header and one draw row per shot")
            draws.add_argument("--seed", type=_natural)
            sub.add_argument("--shots", type=int)
            sub.add_argument("--jit", action="store_true", help="execute with LLVM ORC")
            sub.add_argument("--json", action="store_true")
            sub.add_argument("--counts", action="store_true", help="group results by bitstring")
            sub.add_argument("--max-qubits", type=_natural, help="simulation width limit (default 20)")
            sub.add_argument("--inputs", help="version 2 classical inputs as a JSON object")
            sub.add_argument("--trace-limit", type=_natural, default=0,
                             help="include the first N events of each shot in JSON")
            sub.add_argument("--save-checkpoint", type=Path, help="save a live shot after --max-steps")
            sub.add_argument("--restore-checkpoint", type=Path, help="continue a saved interpreter shot")
            control = sub.add_mutually_exclusive_group()
            control.add_argument("--max-steps", type=_natural, help="limit each shot to N steps")
            control.add_argument("--session", action="store_true",
                                 help="advance one live shot by a step count per line, emitting JSON")
    a = p.parse_args()
    _configure_optimization(a, p)
    source = input_format(a.input, a.fmt)
    if source == "oq" and a.input != "-" and a.command in inputs:
        from llvqm.objects import dialect
        if dialect(a.input).startswith("llc"):
            source = "llc"
    if source in ("llc", "llcir"):
        if a.command not in inputs or getattr(a, "target", None) or getattr(a, "isa", None):
            p.error("LLC requires a classical command without a quantum target")
        if getattr(a, "bind", None):
            p.error("LLC does not take angle bindings")
        if a.command == "run" and (a.samples is not None or a.samples_file or a.seed is not None
                                   or a.shots is not None or a.counts or a.max_qubits is not None):
            p.error("LLC has no sampling or quantum JIT options")
    a.warnings = Warnings(getattr(a, "warning_flags", ()))
    with library_paths(a) as a.include:
        return _run_tool(a, p, source)


def _check_tool_debug(a, p):
    if not a.output or a.output == "-":
        p.error("-g needs a named output")
    fmt = _output_format(a)
    if a.command == "compile" and fmt == "oq":
        return
    if fmt not in ("llqir", "llcir", "json", "ir", "ll", "qir"):
        p.error("-g requires .oq, LLVQM IR or QIR output")
    path = Path(a.output)
    dest = sidecar(path)
    if dest.is_dir() or path.is_dir():
        p.error("-g requires file destinations")
    protected = {Path(a.input).resolve(), sidecar(a.input).resolve()}
    if getattr(a, "trace", None):
        if conflicts(a.trace, protected):
            p.error("trace conflicts with input or debug information")
        protected.add(a.trace.resolve())
    if conflicts(path, protected) or conflicts(dest, protected):
        p.error("-g output conflicts with input or trace")
    check_companion(path)


def _optimize_tool(a, ir, info):
    if a.command != "opt" and getattr(a, "level", None) is None and not a.optimization.requested:
        return ir, info
    bindings = getattr(a, "bind", ())
    if a.command == "run":
        if ir["format"] == "llvqm.ir/1":
            kernel(ir, "lower", bindings=bindings)
        else:
            from llvqm.standalone import validate
            validate(ir, bindings, a.max_qubits if a.max_qubits is not None else 20)
    ir, log = optimization.run(ir, a.level, bindings=bindings, info=info,
                               tune=a.mtune, options=a.optimization)
    a.bind = []
    if a.command == "opt" and a.trace:
        a.trace.write_text(json.dumps(log.trace, indent=2) + "\n")
    return ir, log.info


def _run_tool(a, p, source):
    diagnostic_input(a.input)
    if a.command == "run":
        if a.save_checkpoint or a.restore_checkpoint:
            if a.jit or a.shots is not None or a.counts or a.session or a.samples_file:
                p.error("checkpoints require one interpreter shot without --jit or --session")
            if a.restore_checkpoint and (a.inputs is not None or a.seed is not None or
                                         a.samples is not None or a.bind):
                p.error("checkpoint already supplies inputs, bindings and draws")
            if a.save_checkpoint:
                if a.max_steps is None or a.output:
                    p.error("--save-checkpoint requires --max-steps and reports the cursor on stdout")
                if a.input != "-" and same_file(a.input, a.save_checkpoint):
                    p.error("checkpoint must not overwrite the program")
            if a.restore_checkpoint and a.output and same_file(a.restore_checkpoint, a.output):
                p.error("output must not overwrite a checkpoint")
        if a.samples_file and a.shots is not None:
            p.error("--samples-file cannot be combined with --shots")
        if a.shots is not None and a.shots < 1:
            p.error("--shots must be positive")
        if a.shots is not None and a.shots > 1 and a.samples is not None:
            p.error("--samples requires a single shot, use --seed with --shots instead")
    if a.command in ("compile", "opt", "replay", "export"):
        suffix = Path(a.output or "").suffix[1:].lower()
        fmt = _output_format(a)
        if suffix == "llcir" and fmt != "llcir":
            p.error("an .llcir output requires LLCIR validation")
        if fmt == "cudaq" and a.dst is None:
            p.error("select CUDA-Q explicitly with export --to cudaq")
        if fmt not in (*FORMATS, "llcir", "cudaq") and not (fmt == "oq" and a.command == "compile"):
            p.error(f"unknown output format {fmt!r} (from {a.output}), use --to or one of "
                    + ", ".join("." + name for name in FORMATS))
    if a.command == "check-isa" or (a.command == "verify" and (a.isa or a.target)):
        if a.warnings:
            p.error("circuit warnings require logical verification without --target or --isa")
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
    debug = getattr(a, "debug_info", False)
    if debug:
        _check_tool_debug(a, p)
    track = debug or a.optimization.reporting or a.optimization.requested
    locations = {} if a.warnings or track else None
    from llvqm.control import ControlSource
    from llvqm.core import read_program
    if a.command == "compile":
        ir = _compile_input(a, p, locations)
        if ir is None:
            return 0
    else:
        ir = read_program(a.input, a.entry, a.fmt, a.include, verify_only=True,
                          locations=locations, debug=debug, root=a.root)
    summary = None
    if isinstance(ir, ControlSource):
        if a.warnings:
            p.error("circuit warnings require version 1")
        if a.command == "run" and not (a.jit or a.save_checkpoint or a.restore_checkpoint):
            def transform(details, program):
                info = SourceMap.start(program, ir.locations(details)) if track else None
                return _optimize_tool(a, program, info)[0]
            optimize = a.level is not None or a.optimization.requested
            return _control_run(a, ir, p, transform=transform if optimize else None)
        details = ir.inspect(build=a.command != "verify")
        if a.command == "verify":
            print(f"valid: {details['mode']}, {details['qubits']} qubits, {details['blocks']} blocks")
            return 0
        if track or a.command in ("export", "run"):
            locations = ir.locations(details)
        summary = {k: v for k, v in details.items()
                   if k not in ("sites", "ir", "layout", "arguments", "hostOutputs")}
        ir = details["layout"] if details["hosts"] and a.command == "inspect" else ir.portable(details)
    control = ir["format"] != "llvqm.ir/1"
    if control:
        if a.warnings:
            p.error("circuit warnings require version 1")
    else:
        if a.command in ("compile", "export") and source in ("llc", "llcir"):
            if source == "llcir" or a.command != "compile" or fmt not in ("llcir", "llqir", "json", "ir"):
                p.error("use verify for LLCIR 1 or compile LLC 1 to classical IR")
        if a.warnings:
            a.warnings.scan(ir, a.input, locations)
            a.warnings.finish()
    if a.command == "verify":
        q, n = ir["qubits"], len(ir["blocks"])
        print(f"valid: {q} qubit{'s' if q != 1 else ''}, {n} block{'s' if n != 1 else ''}")
        return 0
    if a.command == "replay" and a.bind:
        # Validate the original sites before replay can remove them.
        optimize_level(ir, 0, a.bind)
    info = None
    if track or control and (a.command == "export" or a.command == "run" and a.jit):
        src = a.fmt or Path(a.input).suffix[1:]
        if a.input != "-" and src in ("llqir", "llcir", "ir", "json"):
            info = saved_map(a.input, ir)
        else:
            info = SourceMap.start(ir, locations or {})
    if a.command == "run" and (a.save_checkpoint or a.restore_checkpoint):
        if ir["format"] != "llvqm.ir/2":
            p.error("checkpoints require portable IR version 2")
        # A restore supplies the optimizer's bindings before validation.
        return _control_run(a, ir, p, checkpoint_info=info)
    ir, info = _optimize_tool(a, ir, info)
    if a.command == "run":
        if ir["format"] == "llvqm.ir/2":
            with control_diagnostics(ir, info):
                return _control_run(a, ir, p)
        if a.jit and source in ("llc", "llcir"):
            p.error("LLC 1 has no quantum JIT options")
        if a.inputs is not None:
            p.error("--inputs requires version 2 control")
        if a.max_steps is not None or a.session or a.trace_limit:
            return _control_run(a, ir, p)
        if source == "llcir":
            p.error("LLCIR 1 stores an evaluated result. Use verify or run the .llc source")
        if a.shots is None:
            a.shots = 1
        if a.max_qubits is None:
            a.max_qubits = 20
        options = dict(bindings=a.bind, seed=a.seed, jit=a.jit, max_qubits=a.max_qubits)
        if source == "llc":
            # LLC 1 keeps its historical bits-only presentation.
            results = [dict(bits=run(ir, [])["bits"])]
        elif a.samples_file:
            results = run_samples(ir, _sample_rows(a.samples_file, ir), bindings=a.bind,
                                  jit=a.jit, max_qubits=a.max_qubits)
        elif a.shots == 1:
            results = [run(ir, a.samples, **options)]
        else:
            results = run_shots(ir, a.shots, **options)
        data = _results(results, a)
    elif a.command == "inspect":
        if not control:
            from llvqm.metrics import metrics
            from llvqm.qir import slots
            summary = dict(metrics(ir), result_slots=slots(ir))
        else:
            from llvqm.control_opt import metrics
            if summary is None:
                summary = dict(mode="portable", hosts=[], inputs=ir["inputs"], qubits=ir["qubits"],
                               blocks=len(ir["blocks"]), width=sum(r["width"] for r in ir["registers"]))
            summary.update(metrics(ir))
        summary["staticInstructions"] = optimization.static_size(ir)
        data = (json.dumps(summary, indent=2, ensure_ascii=False) + "\n").encode()
    else:
        if a.command == "replay":
            ir = replay(ir, json.loads(a.trace.read_text()))
        values = None
        if getattr(a, "inputs", None) is not None:
            from llvqm.artifacts import strict_json
            values = strict_json(a.inputs.encode())
            if not isinstance(values, dict):
                p.error("--inputs requires a JSON object")
        with control_diagnostics(ir, info if control else None):
            data = export(ir, fmt, a.bind, target=a.target, version=a.qasm_version, consumer=a.consumer,
                          global_phase=getattr(a, "global_phase", "exact"), inputs=values,
                          input_bits=getattr(a, "input_bits", None))
    if a.output and a.output != "-":
        if debug:
            if fmt in ("ll", "qir"):
                graph = ir if control else kernel(ir, "lower", bindings=a.bind)
            else:
                graph = json.loads(data)
            debug_data = info.encode(graph, data, fmt, a.level)
        path = Path(a.output)
        if debug or (a.command in ("compile", "opt", "export", "replay") and sidecar(path).is_file()):
            with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
                staged = Path(tmp)/"output"
                staged.write_bytes(data)
                if debug:
                    sidecar(staged).write_bytes(debug_data)
                publish(staged, path, sidecar(staged) if debug else None)
        else:
            path.write_bytes(data)
    else:
        sys.stdout.buffer.write(data)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(dispatch(main))
    except (ValueError, ImportError, OSError, LookupError, RuntimeError, TypeError) as e:
        print(f"llvqm: {e}", file=sys.stderr)
        sys.exit(1)
