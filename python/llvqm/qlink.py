"""Specialize trusted LLVQM modules and link verified QIR into a host executable."""
from functools import cached_property
from itertools import islice
from pathlib import Path
import tempfile

from . import executable, logical_link, machine, optimization, qir, rust_link, standalone
from . import host_lto as host_lto_module
from .abi import Session
from .control import ControlSource
from .debug_info import SourceMap, check_companion, publish, saved_map, sidecar
from .driver import report, snapshots
from .core import (ROOT, Error, compile_link_objects, conflicts, export, kernel, load,
                   object_inputs, optimize_level)


STAGE_SUFFIXES = {
    "checked": ".checked.llqir", "bound": ".bound.llqir", "llqir": ".llqir",
    "lowered": ".lowered.llqir", "qir": ".qir", "llvm": ".ll", "bitcode": ".bc", "asm": ".s",
}
HOST_STAGES = {"llvm", "bitcode", "asm"}
SAVED = (".llqir", ".llcir")


def emission_stages(names, arch=None):
    """Resolve -S selectors only. The linker accepts arbitrary Lean expressions."""
    if not names:
        return ["llqir"]
    if "all" in names:
        if len(names) != 1:
            raise Error("--stage all cannot be combined with another --stage")
        return [*STAGE_SUFFIXES, "device"] if arch else list(STAGE_SUFFIXES)
    aliases = {"frontend": "checked", "raw": "checked", "optimized": "llqir", "ir": "llqir",
               "numeric": "lowered", "bc": "bitcode", "assembly": "asm"}
    selected = []
    for name in names:
        stage = aliases.get(name, name)
        if stage == "device" and not arch:
            raise Error("--stage device requires -march=kingston, forte or h2")
        if stage not in STAGE_SUFFIXES and stage != "device":
            raise Error(f"unknown -S --stage {name!r}, choose from {', '.join(STAGE_SUFFIXES)}, all")
        if stage in selected:
            raise Error(f"duplicate -S --stage {stage}")
        selected.append(stage)
    return selected


def _circuit_bindings(programs, bindings):
    for name, _ in bindings:
        if not any(name in ir["params"] for ir in programs):
            raise Error(f"unknown parameter '{name}'")
    return [[b for b in bindings if b[0] in ir["params"]] for ir in programs]


class _Circuit:
    """Share the same transformations between saved stages and executable builds."""

    def __init__(self, ir, bindings, level, info=None, tune="generic", options=optimization.Options()):
        self.checked = ir
        self.bindings = bindings
        self.level = level
        self.info = info
        self.tune = tune
        self.options = options

    @cached_property
    def bound(self):
        return optimize_level(self.checked, 0, self.bindings)

    @cached_property
    def optimized(self):
        return optimization.run(self.bound, self.level, info=self.info, options=self.options, tune=self.tune)

    @property
    def llqir(self):
        return self.optimized[0]

    def debug_stage(self, stage):
        # Binding and numeric lowering preserve all instruction positions.
        if stage in ("checked", "bound"):
            return getattr(self, stage), self.info
        return (self.llqir if stage in ("llqir", "device") else self.lowered,
                self.optimized[1].info)

    def check_device(self, arch, inputs=None):
        # Check the original binding and model before cancellation can hide
        # invalid angles. Keep exact expressions until device serialization.
        if self.checked["format"] == "llvqm.ir/1":
            if inputs is not None:
                raise Error("--inputs requires a version 2 device program")
            kernel(self.checked, "expand", bindings=self.bindings)
        else:
            from .control_device import validate
            validate(self.checked, self.bindings, inputs, self.info, arch=arch)

    def device_input(self, arch, inputs=None):
        self.check_device(arch, inputs)
        return self.llqir

    @cached_property
    def numeric(self):
        # Enforce the original numerical contract even when optimization
        # eliminates a parameter. Round the selected exact circuit only at the end.
        return kernel(self.checked, "lower", bindings=self.bindings)

    @cached_property
    def lowered(self):
        numeric = self.numeric
        return kernel(self.llqir, "lower") if self.level or self.options.requested else numeric


def _lower(programs, bindings, max_qubits, level=0, *, keep=None, maps=None, arch=None, tune="generic",
           options=optimization.Options(), lto=False, details=None, device_inputs=None, root=None):
    """Check each input under its own contract. Only then form an exact LTO unit."""
    legacy = programs[-1]["format"] == "llvqm.ir/1"
    multiple = len(programs) > 1
    logical_link.require_stages(programs, maps, exact=lto or not legacy or bool(arch))
    programs = logical_link.control_stages(programs)
    if legacy and not arch:
        qir.check_capacity(programs[-1], max_qubits, "qlink")

    parts = []
    for i, (ir, args) in enumerate(zip(programs, _circuit_bindings(programs, bindings), strict=True)):
        report("qlink", f"part{i}", options.label(level), "lower", arch or ("qir" if legacy else "control/2"))
        circuit = _Circuit(ir, args, level, maps[i] if maps else None, tune, options)
        if arch:
            if legacy or i == len(programs)-1:
                circuit.check_device(arch, device_inputs)
            else:
                # A prefix has no outputs or ports. Validate its gates before
                # optimization, independently of the target's readout policy.
                from .control_opt import gate_kernel
                gate_kernel(ir, "expand", bindings=args)
        elif legacy:
            _ = circuit.numeric
        else:
            standalone.validate(ir, args, max_qubits)
        parts.append(circuit)

    if lto:
        report("logical-lto", len(parts), "parts", "check", "bind", "compose", options.label(level))
    if multiple and (lto or not legacy):
        bound = [c.bound for c in parts]
        before, info = logical_link.join(bound, maps)
        if details and details.get("hosts"):
            # Preserve the closures. At startup Lean constructs the same body
            # with this gate-only prefix before checking any gate edits.
            details["prelude"] = [op for p in bound[:-1] for op in p["blocks"][0]["ops"]]
            details["layout"] = logical_link.join([*bound[:-1], programs[-1]], None)[0]
        if lto:
            if keep is not None:
                for i, part in enumerate(parts):
                    keep.update({f"part{i}." + k: v for k, v in snapshots(part, "bound").items()})
            parts = [_Circuit(before, (), level, info, tune, options)]

    result, selected_maps = [], []
    for i, circuit in enumerate(parts):
        result.append(circuit.lowered if legacy and not arch else circuit.llqir)
        if maps is not None:
            selected_maps.append(circuit.optimized[1].info)
        if keep is not None:
            prefix = "" if len(parts) == 1 else f"part{i}."
            stop = "lowered" if legacy and not arch else "llqir"
            keep.update({prefix+k: v for k, v in snapshots(circuit, stop, root=root).items()})
    if not legacy:
        selected, info = logical_link.join(result, selected_maps)
        if not arch and selected != programs[-1]:
            standalone.validate(selected, (), max_qubits)
        result, selected_maps = [selected], [info]
    if maps is not None:
        maps[:] = selected_maps
    return result


def _driver(circuits):
    # Only generated integers enter C. Source names and Lean terms never do.
    entries = [f"llvqm_part_{i}" for i in range(len(circuits))]
    lines = ["#define LLVQM_AOT 1", qir.runtime_source(circuits), (ROOT/"native/qlink.c").read_text()]
    lines.extend(f"extern int64_t {entry}(void);" for entry in entries)
    lines.append("static int64_t shot(void) {")
    lines.extend(f"    if ({entry}()) return 1;" for entry in entries[:-1])
    lines.extend([f"    return {entries[-1]}();", "}", "int main(int argc, char **argv) {",
                  f'    return run_program(argc, argv, shot, {circuits[-1]["qubits"]}, {qir.slots(circuits[-1])});',
                  "}"])
    return "\n".join(lines) + "\n"


def _host_commands(work, count, stages, executable, tool, target=None, *, host_lto=False):
    """Share the LLVM argument vectors between execution and -###."""
    if host_lto:
        yield from host_lto_module.qir_commands(work, count, stages, tool, target)
        return
    clang, linker, opt = map(tool, ("clang", "llvm-link", "opt"))
    cc = [clang, *(target.clang_flags if target else ())]
    host = work/"host.bc"
    yield [*cc, "-std=c11", "-O2", "-emit-llvm", "-c", "-x", "c", "-", "-o", host], "host.c"
    modules = []
    for i in range(count):
        part = work/f"part{i}.bc"
        yield [*cc, "-x", "ir", "-emit-llvm", "-c", "-", "-o", part], f"part{i}.qir"
        modules.append(part)
    linked = work/"linked.bc"
    yield [linker, host, *modules, "-o", linked], None
    flags = ["-S", "-o", work/"linked.ll"] if "llvm" in stages else ["-disable-output"]
    yield [opt, "-passes=verify", *flags, linked], None
    if "asm" in stages:
        yield [*cc, "-O2", "-S", linked, "-o", work/"program.s"], None
    if executable:
        yield [*cc, "-O2", linked, "-lm", "-o", work/"program"], None


def _host_sources(circuits, index):
    sources = {"host.c": _driver(circuits)}
    if index:
        sources["host.c"] += executable.declaration(index)
    for i, ir in enumerate(circuits):
        sources[f"part{i}.qir"] = qir.render_part(ir, i, len(circuits))
    return sources


def _host(circuits, work, stages, *, index=None, keep=None, target=None, host_lto=False):
    sources = _host_sources(circuits, index)
    try:
        commands = _host_commands(work, len(circuits), stages, bool(index), qir.llvm, target,
                                  host_lto=host_lto)
        # The C host and QIR parts are independent. Wait for every bitcode
        # module before linking or verifying the aggregate.
        qir.llvm_compile((args, sources[source]) for args, source in islice(commands, len(sources)))
        for args, _ in commands:
            qir.llvm_run(args)
    except (Error, OSError) as exc:
        if host_lto:
            raise host_lto_module.failure(exc, target) from exc
        raise
    if host_lto:
        host_lto_module.finish_qir(work, len(circuits), target, keep)
    data = {}
    if "llvm" in stages:
        # opt's ModuleID comment embeds the random temporary directory.
        text = (work/"linked.ll").read_bytes()
        data["llvm"] = text.partition(b"\n")[2] if text.startswith(b"; ModuleID = ") else text
    if "bitcode" in stages:
        data["bitcode"] = (work/"linked.bc").read_bytes()
    if "asm" in stages:
        data["asm"] = (work/"program.s").read_bytes()
    if keep is not None:
        keep.update({name: text.encode() for name, text in sources.items()})
        keep.update({p.name: p.read_bytes() for p in work.glob("*.bc")})
        if "llvm" in data:
            keep["linked.ll"] = data["llvm"]
        if "asm" in data:
            keep["program.s"] = data["asm"]
    return data


def _build(circuits, output, temps=None, files=None, *, maps=None, level=0, arch=None, tune="generic",
           debug=False, target=None, entry=None, control=None, options=optimization.Options(),
           lto=False, host_lto=False, inputs=None, cost=None, root=None, helper=None):
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        work = Path(tmp).resolve()
        ir, info = logical_link.join(circuits, maps)
        if control:
            program, details, bindings, limit = control
        if arch:
            (work/"program").write_bytes(machine.emit(ir, arch, tune, level, files, info=info,
                                                       policy=options.label(level), inputs=inputs, cost=cost))
        else:
            hosts = standalone.references(details) if control else []
            index = executable.index(target, ir, entry, level, tune, hosts, options=options,
                                     lto=lto, host_lto=host_lto)
            if control:
                standalone.build(work, program, details, ir, limit, bindings, target, index, files,
                                 host_lto=host_lto, helper=helper)
            elif helper:
                rust_link.build_qir(helper, work, _host_sources(circuits, index), index, files)
            else:
                _host(circuits, work, HOST_STAGES if temps else (), index=index, keep=files, target=target,
                      host_lto=host_lto)
            executable.verify(work/"program", index)
            if temps:
                files["index.json"] = executable.encode(index) + b"\n"
        if debug:
            stage = "device" if arch else "executable"
            artifact = (work/"program").read_bytes()
            (work/"debug.json").write_bytes(info.encode(ir, artifact, stage, level, root=root))
        if temps:
            temps.queue(output, files)
            temps.publish()
        publish(work/"program", output, work/"debug.json" if debug else None)


def _lean_inputs(files, entry):
    sources = [p for p in files if p.suffix in (".llq", ".llc", ".lean")]
    objects = [p for p in files if p.suffix == ".oq"]
    if not files or len(sources) + len(objects) != len(files):
        raise Error("expected .llq or .oq inputs, .llc or .lean")
    if entry is not None and not entry.strip():
        raise Error("--entry requires a nonempty Lean expression")
    return sources, objects


def _specialize(sources, objects, entry, stages, paths, root, session, warnings):
    """Select the final circuit and any native stages before numerical lowering."""
    if root is not None and not objects and len(sources) < 2:
        raise Error("--root requires .oq inputs or multiple .llq files")
    modules = object_inputs(objects, root)
    with tempfile.TemporaryDirectory() as tmp:
        if sources:
            generated, _ = compile_link_objects(sources, modules, paths, root, Path(tmp), session=session,
                                                staged_link=bool(stages))
            modules.extend(generated)
        from .entries import selections
        parts = selections(modules, stages, entry, paths, session, warnings)
        programs, maps, stage_sites = [], [], []
        for _ in stages:
            ir, sites = next(parts)
            if isinstance(ir, ControlSource):
                details = ir.inspect(build=True)
                sites = ir.locations(details) if session.track else None
                ir = details.get("ir", details.get("layout"))
            programs.append(ir)
            stage_sites.append(sites)
            if session.track:
                maps.append(SourceMap.start(ir, sites))
        program, locations = next(parts)
        if isinstance(program, ControlSource):
            if warnings:
                raise Error("circuit warnings require version 1")
            return [*programs, program], [*maps, None] if session.track else None
        programs.append(program)
        if session.track:
            maps.append(SourceMap.start(programs[-1], locations))
        if warnings:
            logical_link.require_stages(programs, maps, exact=False)
            origin = ", ".join(map(str, [*sources, *objects]))
            labels = [f"{origin} (--stage {stage!r})" for stage in stages]
            labels.append(f"{origin} (--entry {entry!r})" if entry else origin)
            warnings.scan_link(programs, labels, [*stage_sites, locations])
    return programs, maps if session.track else None


def check_saved_input(files, entry, paths, root, *, stages=(), allow_legacy=False):
    suffix = next(p.suffix for p in files if p.suffix in SAVED)
    if len(files) != 1:
        raise Error(f"a {suffix} must be the only input")
    if stages and not logical_link.saved_stages(files, stages):
        raise Error("--stage prefixes require .llqir inputs or source modules")
    if entry is not None or paths or root is not None or allow_legacy:
        raise Error(f"{suffix} input does not accept --entry, -I, --root or --allow-legacy")


def _saved_ir(files, *args, warnings=None, **kwargs):
    check_saved_input(files, *args, **kwargs)
    sites = {} if warnings else None
    try:
        ir = load(files[0], locations=sites, verify_only=True)
    except ValueError as exc:
        raise Error(f"{files[0]}: {exc}") from exc
    if warnings:
        if ir["format"] != "llvqm.ir/1":
            raise Error("circuit warnings require version 1")
        warnings.scan(ir, files[0], sites)
    return ir


def _ir_inputs(files, entry, paths, root, dependencies, temps, warnings, debug, track):
    """Select the circuits once, even when several stages are requested."""
    if any(p.suffix in SAVED for p in files):
        ir = _saved_ir(files, entry, paths, root, warnings=warnings)
        return [Path(files[0].name)], [ir], [saved_map(files[0], ir)] if debug or track else None
    sources, objects = _lean_inputs(files, entry)
    session = Session(dependencies=dependencies, temps=temps, debug=debug, track=track)
    seen = {}
    for name, path in object_inputs(files, root):
        if name in seen:
            raise Error(f"duplicate input module {name}: {seen[name]} and {path}")
        seen[name] = path

    if entry is None and len(sources) > 1 and not objects:
        with tempfile.TemporaryDirectory() as tmp:
            _, circuits = compile_link_objects(sources, object_inputs(objects, root), paths, root,
                                               Path(tmp), session=session, collect_ir=True, warnings=warnings)
        if not circuits:
            filenames = ", ".join(map(str, sources))
            raise Error(f"{filenames}: missing #run or #circuit, select a circuit with --entry")
        names = [Path(src.name) for src, _, _ in circuits]
        if dependencies is not None:
            dependencies.owners = [src for src, _, _ in circuits]
        programs = [ir for _, ir, _ in circuits]
        maps = [None if isinstance(ir, ControlSource) else SourceMap.start(ir, sites)
                for _, ir, sites in circuits] if session.track else None
    else:
        programs, maps = _specialize(sources, objects, entry, (), paths, root, session, warnings)
        names = [Path(session.owner.name)]
    return names, programs, maps


def _emit_circuit(circuit, stages, max_qubits, keep=None, *, arch=None, inputs=None, cost=None):
    data = {}
    host = HOST_STAGES.intersection(stages)
    if host:
        qir.check_capacity(circuit.checked, max_qubits, "qlink")
    for name in stages:
        if name in HOST_STAGES:
            continue
        if name == "device":
            data[name] = machine.emit(circuit.device_input(arch, inputs), arch, circuit.tune, circuit.level,
                                      keep["device"] if keep else None, info=circuit.debug_stage("device")[1],
                                      policy=circuit.options.label(circuit.level), inputs=inputs,
                                      cost=cost.bind(circuit.checked, circuit.bindings) if cost else None)
        elif name == "qir":
            text = qir.render(circuit.lowered)
            qir.verify_generated(circuit.lowered, text)
            data[name] = text.encode()
        else:
            data[name] = export(getattr(circuit, name), "llqir")
    if not host:
        return data
    with tempfile.TemporaryDirectory() as tmp:
        data.update(_host([circuit.lowered], Path(tmp), host, keep=keep["host"] if keep else None))
    return data


def ir_path(name, stage, arch=None):
    if stage in ("llqir", "checked", "bound") and name.suffix in (".llc", ".llcir"):
        if stage == "llqir":
            return name.with_suffix(".llcir" if name.suffix == ".llc" else ".optimized.llcir")
        return name.with_suffix("." + stage + ".llcir")
    if stage == "device":
        return name.with_suffix(".device" + machine.CODECS[arch].suffix)
    if stage == "llqir" and name.suffix == ".llqir":
        return name.with_suffix(".optimized.llqir")
    return name.with_suffix(STAGE_SUFFIXES[stage])


def compile_ir(inputs, *, entry=None, paths=(), root=None, bindings=(), dependencies=None,
               level=0, stages=("llqir",), max_qubits=20, temps=None, warnings=None, debug_outputs=None,
               arch=None, tune="generic", options=optimization.Options(), device_inputs=None, cost=None):
    """Return (default filename, bytes) pairs for every requested circuit and stage."""
    files = [Path(p) for p in inputs]
    names, programs, maps = _ir_inputs(files, entry, paths, root, dependencies, temps, warnings,
                                       debug_outputs is not None or "device" in stages,
                                       options.reporting or options.requested or bool(temps))
    if warnings:
        warnings.finish()
    # Resolve source controls once. A host layout cannot be written as IR.
    for i, program in enumerate(programs):
        if isinstance(program, ControlSource):
            details = program.inspect(build=True)
            if details["hosts"]:
                if "device" in stages:
                    from .control_device import validate
                    validate(details["layout"], bindings, device_inputs,
                             SourceMap.start(details["layout"], program.locations(details)), arch=arch)
                raise Error("host-only control has no portable output: " + ", ".join(details["hosts"]))
            programs[i] = details["ir"]
            if maps is not None:
                maps[i] = SourceMap.start(programs[i], program.locations(details))
        if programs[i]["format"] == "llvqm.ir/2":
            if any(stage not in ("llqir", "checked", "bound", "device") for stage in stages):
                raise Error("version 2 accepts -S --stage checked, bound, llqir or device")
    args = _circuit_bindings(programs, bindings)
    if dependencies is not None and dependencies.owners is not None:
        dependencies.owners = [owner for owner in dependencies.owners for _ in stages]
    outputs = []
    for i, (name, ir, params) in enumerate(zip(names, programs, args, strict=True)):
        report("emit", name, options.label(level), *stages)
        circuit = _Circuit(ir, params, level, maps[i] if maps is not None else None, tune, options)
        keep = {"host": {}, "device": {}} if temps else None
        data = _emit_circuit(circuit, stages, max_qubits, keep, arch=arch, inputs=device_inputs, cost=cost)
        for stage in stages:
            path = ir_path(name, stage, arch)
            outputs.append((path, data[stage]))
            if debug_outputs is not None:
                graph, info = circuit.debug_stage(stage)
                debug_outputs.append(info.encode(graph, data[stage], stage, level, root=root))
            if temps:
                files = snapshots(circuit, "llqir" if stage == "device" else stage, root=root)
                if stage in HOST_STAGES:
                    files.update(keep["host"])
                if stage == "device":
                    files.update(keep["device"])
                if stage == "qir":
                    files["circuit.qir"] = data[stage]
                temps.queue(temps.output or path, files)
    return outputs


def check_link_output(files, output):
    if conflicts(output, files):
        raise Error("cannot overwrite a linker input")
    if str(output) == "-" or output.suffix.lower() in (".llq", ".llc", ".lean", ".oq", ".aq", ".olean", ".llqir", ".llcir"):
        raise Error("expected an executable output path, use 'llvqm -c' for .oq or 'llvqm -S' "
                    "or 'llvqm compile' for IR")


def link(inputs, output, *, entry=None, stages=(), paths=(), root=None, bindings=(), max_qubits=20,
         allow_legacy=False, dependencies=None, level=0, temps=None, warnings=None, debug=False,
         arch=None, tune="generic", target=None, options=optimization.Options(), lto=False, host_lto=False,
         device_inputs=None, cost=None, linker="python"):
    from .deps import staged_dependencies
    files = [Path(p) for p in inputs]
    output = Path(output)
    stage_files = logical_link.saved_stages(files, stages)
    protected = [*files, *stage_files, *(cost.paths if cost else ())]
    protected.extend(sidecar(p) for p in [*files, *stage_files] if p.suffix in SAVED and sidecar(p).exists())
    if debug and conflicts(sidecar(output), protected):
        raise Error("debug output conflicts with a linker input")
    if arch:
        if host_lto:
            raise Error("-fhost-lto requires a host executable link. Omit it for a device file.")
        machine.check_output(protected, output)
    else:
        check_link_output(protected, output)
    if debug and sidecar(output).is_dir():
        raise Error(f"output is a directory: {sidecar(output)}")
    if debug:
        check_companion(output)
    if not arch and target is None:
        target = executable.Target.select()
    helper = rust_link.select(linker, None if arch else target)
    track = debug or arch or options.reporting or options.requested or bool(temps) or bool(stages)
    if target and target.sdk and output.resolve().is_relative_to(target.sdk.resolve()):
        raise Error(f"refusing to overwrite target SDK: {output}")
    if any(p.suffix in SAVED for p in files):
        main = _saved_ir(files, entry, paths, root, stages=stages, allow_legacy=allow_legacy,
                         warnings=None if stage_files else warnings)
        programs = [_saved_ir([path], None, (), None) for path in stage_files] + [main]
        maps = ([saved_map(p, ir) for p, ir in zip([*stage_files, *files], programs, strict=True)]
                if track else None)
        if warnings and stage_files:
            from .debug_info import _locations_after
            logical_link.require_stages(programs, maps, exact=False)
            warnings.scan_link(programs, [*stage_files, *files],
                               [_locations_after(info.origins, include_origins=True) for info in maps])
        name = "block" + str(main.get("entry", len(main["blocks"])-1))
    else:
        sources, objects = _lean_inputs(files, entry)
        session = Session(allow_legacy=allow_legacy, dependencies=dependencies, temps=temps,
                          debug=debug or bool(arch), track=track)
        programs, maps = _specialize(sources, objects, entry, stages, paths, root, session, warnings)
        name = executable.selected_name(session.selection, entry)
    if warnings:
        warnings.finish()
    keep = {} if temps else None
    details = {}
    program = programs[-1]
    if isinstance(program, ControlSource):
        details = program.inspect(build=True)
        programs[-1] = details.get("ir", details.get("layout"))
        name = details["entry"]
        if maps:
            maps[-1] = SourceMap.start(programs[-1], program.locations(details))
    control = None
    if programs[-1]["format"] != "llvqm.ir/1":
        host_bindings = _circuit_bindings(programs, bindings)[-1] if details.get("hosts") else ()
        control = program, details, host_bindings, max_qubits
    elif target and target.sdk:
        raise Error("--lean-sdk requires a version 2 executable")
    circuits = _lower(programs, bindings, max_qubits, level, keep=keep, maps=maps, arch=arch, tune=tune,
                      options=options, lto=lto, details=details, device_inputs=device_inputs, root=root)
    if cost:
        if len(programs) == 1:
            cost = cost.bind(programs[0], bindings)
        else:
            bound = [optimize_level(ir, 0, args) for ir, args in
                     zip(programs, _circuit_bindings(programs, bindings), strict=True)]
            cost = cost.bind(logical_link.join(logical_link.control_stages(bound), None)[0], ())
    with staged_dependencies(dependencies, [output]):
        _build(circuits, output, temps, keep, maps=maps, level=level, arch=arch, tune=tune, debug=debug,
               entry=name, target=target, control=control, options=options, lto=lto, host_lto=host_lto,
               inputs=device_inputs, cost=cost, root=root, helper=helper)
