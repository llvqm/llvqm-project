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
from graphlib import CycleError, TopologicalSorter
from itertools import groupby
from pathlib import Path
from time import perf_counter_ns

ROOT = Path(os.getenv("LLVQM_ROOT", Path(__file__).resolve().parents[2])).resolve()
VERSION = tomllib.loads((ROOT / "lakefile.toml").read_text())["version"]
BUILD = ROOT / ".lake/build"
DRIVER = BUILD / "bin/llvqm"
CHECKER = BUILD / "bin/llvqm-checker"
# A verdict or an output file relies on these results without another check.
# The driver simulates and previews proposals, and refuses these operations.
CHECKED = frozenset(("check", "checkClassical", "structure", "native", "pipeline", "projectivePipeline",
                     "route", "targetIR", "place", "opt", "group-wires", "kingston", "bind", "reducePeriods", "lower"))
CANCELLATIONS = ("x", "cx", "ccx", "h", "y", "z", "cy", "cz", "ch", "swap", "cswap", "s", "t")
CONTROL_PASSES = ("control-const", "control-dead", "control-hoist")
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


def same_file(left, right):
    """Include hard links and aliases on case-insensitive volumes.

    A future output need not exist, so also compare resolved paths.
    """
    left, right = Path(left), Path(right)
    if left.resolve() == right.resolve():
        return True
    try:
        return left.samefile(right)
    except (FileNotFoundError, NotADirectoryError):
        return False


def conflicts(output, protected):
    return any(same_file(output, p) for p in protected)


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
    from .driver import report
    report(*args)
    return _run(args, text, env)


def invoke_parallel(commands, env=None):
    """Run independent compiler jobs. Preserve command and error order."""
    from concurrent.futures import ThreadPoolExecutor
    from .driver import report
    jobs = list(commands)
    if len(jobs) < 2:
        return [invoke(args, text, env) for args, text in jobs]
    with ThreadPoolExecutor(max_workers=4) as pool:
        futures = []
        for args, text in jobs:
            report(*args)
            futures.append(pool.submit(_run, args, text, env))
        return [future.result() for future in futures]


def _run(args, text, env):
    p = subprocess.run(args, input=text, text=True, capture_output=True, env=env)
    if p.returncode:
        raise Error((p.stderr + p.stdout).strip() or f"{args[0]} failed ({p.returncode})")
    return p.stdout


def _check_text(text, *flags):
    try:
        return json.loads(invoke([CHECKER, *flags], text))
    except FileNotFoundError as exc:
        raise Error(f"missing checker {CHECKER}, run lake build") from exc


def check(request, *flags):
    """Send data to the separate checker executable. It never reads Lean source."""
    return _check_text(json.dumps(request, allow_nan=False), *flags)


def kernel(flow, action="check", **options):
    from .driver import report
    report("kernel", action)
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


def _source_sites(ir, original, sites):
    """Resolve Lean ranges without opening imported files or guessing branch origins."""
    lines = original.text.split("\n")
    filename = str(original.path)
    entry_line = original.body.count("\n") + 2

    def resolve(point, op):
        file, line, column = point["file"], point["line"], point["column"]
        if not file or line < 1 or column < 1:
            return None
        # Both the current source and unmarked imported .oq files can have
        # stdin coordinates. A matching line cannot establish ownership.
        if original.shared_stdin and file in ("<stdin>", "stdin"):
            return None
        source = None
        if file.startswith("llvqm-object-"):
            if file not in original.object_files:
                return None
            point["file"] = original.object_files[file]
            source = original.object_lines.get(file)
        elif file in ("<stdin>", "stdin", filename):
            if original.entry is not None and line >= entry_line:
                return original.point(**point)
            point["file"] = filename
            source = lines
        if source:
            if line > len(source) or column > len(source[line-1]):
                return None
            text = source[line-1]
            point["text"] = text
            # A display hint only. Wire identity comes from validated IR.
            name = re.match(r"(?:measure|reset)\s+([^\W\d]\w*'*)(?=[\s),;]|$)", text[column-1:])
            if op["name"] in ("measure", "reset") and name:
                point["wireName"] = name[1]
        return point

    result = {}
    for i, (block, rows) in enumerate(zip(ir["blocks"], sites, strict=True)):
        for j, (op, spans) in enumerate(zip(block["ops"], rows, strict=True)):
            points = [p for span in spans if (p := resolve(span, op))]
            if points and len(spans) > 1:
                choices = [dict(p, candidate=True) for p in points]
                result[i, j] = dict(choices[0], origins=choices)
            elif points:
                result[i, j] = points[0]
        if block["test"] >= 0 and (i, len(rows)-1) in result:
            # A DSL feedback edge is created by the final measurement.
            result[i, len(rows)] = dict(result[i, len(rows)-1], origin="measurement")
    return result


def _module_path(path, root):
    base = Path(root).resolve() if root is not None else path.parent.resolve()
    try:
        return (path.parent.resolve() / path.name).relative_to(base)
    except ValueError as exc:
        raise Error(f"{path} is outside --root {base}") from exc


def _object_name(path, root):
    """Quote each path component as one Lean identifier, including names like phase-family."""
    parts = _module_path(path, root).with_suffix("").parts
    if not parts or any(not part.isprintable() or "»" in part or "«" in part for part in parts):
        raise Error(f"invalid module path: {path}")
    return ".".join(f"«{part}»" for part in parts)


def compile_object(path, output, paths=(), root=None, *, session=None):
    """Write a Lean module only after the entire source has passed elaboration."""
    compile_objects([Path(path)], [Path(output)], paths, root, session=session)


def load_object(path, entry=None, paths=(), root=None, *, locations=None):
    """Elaborate the caller's selection in a fresh module importing this exact object."""
    from .control import ControlSource
    program = link_objects(object_inputs([path], root), entry, paths, locations=locations)
    return program.compile() if isinstance(program, ControlSource) else program


def object_inputs(objects, root):
    return [(_object_name(Path(path), root), str(path)) for path in objects]


def _source_order(sources, deps):
    try:
        return list(TopologicalSorter(dict(enumerate(deps))).static_order())
    except CycleError as exc:
        raise Error("cyclic import: " + " → ".join(str(sources[i]) for i in exc.args[1])) from exc


def _source_headers(sources, modules, texts):
    from .inspection import Source
    return json.dumps([(name, (str(path), Source.parse(path, text).body))
                       for (name, _), path, text in zip(modules, sources, texts, strict=True)])


def _ordered_sources(sources, modules, *, inputs=(), paths=()):
    """Plan the entire batch before writing anything, using the exact texts Lean will compile."""
    texts = [path.read_text(encoding="utf-8") for path in sources]
    headers = _source_headers(sources, modules, texts)
    required = set()
    if inputs or (paths and len(sources) > 1):
        # Follow a source dependency through a previously built module, too.
        # For example Client.llq → libhelpers.aq!Middle.oq → Base.llq.
        roots = list(map(str, paths))
        options = json.dumps(dict(roots=roots, inputs=inputs))
        rows = _import_plan([DRIVER, "--link-deps", options], headers, _lean_env(roots), paths)
        # Explicit objects are implicit imports only for root sources. An
        # upstream source must build exactly as it did under -c. Otherwise
        # injecting its consumer creates a cycle or changes its link identity.
        required = {i for row in rows for i in row["required"]}
        external = rows.pop()["required"] if inputs else []
        deps = [row["required"] + ([] if i in required else external) for i, row in enumerate(rows)]
    else:
        deps = json.loads(invoke([DRIVER, "--source-deps"], headers))
    for i in _source_order(sources, deps):
        yield i, texts[i], () if i in required else inputs


def compile_objects(sources, outputs, paths=(), root=None, *, session=None):
    """Elaborate the whole batch against staged objects before replacing any output."""
    import sys
    from .abi import Session
    from .deps import staged_dependencies
    from .driver import report
    session = session or Session()
    modules = object_inputs(outputs, root)
    if len(sources) == 1:
        source = sources[0]
        text = sys.stdin.read() if str(source) == "-" else source.read_text(encoding="utf-8")
        order = [(0, text, ())]
    else:
        order = _ordered_sources(sources, modules, paths=paths)
    # Multiple -c inputs always target the working directory. Only a single
    # input can choose a different parent with -o.
    parent = outputs[0].parent
    parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=parent) as tmp:
        staged = [Path(tmp)/output.name for output in outputs]
        available = []
        for (name, _), path, output in zip(modules, staged, outputs, strict=True):
            if output.is_dir():
                raise Error(f"output is a directory: {output}")
            available.append((name, str(path)))
        ready = []
        for i, text, _ in order:
            output = outputs[i]
            _compile_lean(text, None, sources[i], paths, output=(modules[i][0], staged[i]),
                          available=available, session=session, module=Path(output.name), root=root)
            if session.dependencies:
                # A consumer's Make rule must depend on the persistent object.
                session.dependencies.aliases[staged[i].resolve()] = output
            if session.temps:
                session.temps.queue(output, {})
                session.temps.sources.clear()
            ready.append((staged[i], output))
        with staged_dependencies(session.dependencies, outputs):
            if session.temps:
                session.temps.publish(outputs)
            for path, output in ready:
                path.replace(output)
                report("write", output)


def compile_link_objects(sources, inputs, paths, root, work, *, session,
                         collect_ir=False, warnings=None, staged_link=False):
    """Build temporary modules and optionally collect each source's own circuit."""
    outputs = [work / _module_path(path, root).with_suffix(".oq") for path in sources]
    modules = object_inputs(outputs, work)
    explicit = dict(inputs)
    for (name, _), path in zip(modules, sources, strict=True):
        if name in explicit:
            raise Error(f"duplicate input module {name}: {explicit[name]} and {path}")

    if staged_link and inputs:
        from .inspection import Source
        from .objects import dialect
        modes = {path: dialect(path) for _, path in inputs}
    candidates = []
    for i, text, implicit in _ordered_sources(sources, modules, inputs=inputs, paths=paths):
        name, _ = modules[i]
        output = outputs[i]
        if output.exists():
            raise Error(f"duplicate input module {name}")
        output.parent.mkdir(parents=True, exist_ok=True)
        relative = output.relative_to(work)
        if staged_link and implicit:
            # Explicit imports still go through the complete ABI checks.
            # A coherent stage in another language is a link input only.
            mode = Source.parse(sources[i], text).mode
            if mode in ("llq1", "llq2"):
                other = "llq1" if mode == "llq2" else "llq2"
                implicit = [pair for pair in implicit if modes[pair[1]] != other]
        _compile_lean(text, None, sources[i], paths, output=(name, output), module=relative,
                      inputs=implicit, available=[*modules, *inputs], session=session, root=root)
        if session.temps:
            session.temps.sources[Path("objects")/relative] = output.read_bytes()
        if collect_ir:
            from .objects import Object
            if Object.read(output).index["entries"]:
                candidates.append(i)
    # -S can emit an independent result for each source. Compile the whole
    # batch before running any entry, and keep its imports out of the count.
    circuits = []
    for i in candidates:
        from .control import ControlSource
        locations = {} if warnings or session.track else None
        ir = _compile_lean("llq 1\n", None, sources[i], paths, inputs=[modules[i]],
                           available=modules, select_objects=True, session=session, locations=locations)
        if isinstance(ir, ControlSource):
            if warnings:
                raise Error("circuit warnings require version 1")
        elif warnings:
            warnings.scan(ir, sources[i], locations)
        circuits.append((sources[i], ir, locations))
    return modules, circuits


def link_objects(inputs, entry, paths=(), *, session=None, locations=None, family=None, together=()):
    """Bring the selected modules into one Lean environment before specialization."""
    return _compile_lean("llq 1\n", entry, inputs[0][1], paths,
                         inputs=inputs, session=session, locations=locations,
                         select_objects=True, family=family, together=together)


def check_abi(objects, paths=(), root=None, *, inventory=False):
    """Inspect the resolved objects without loading them into a consumer environment."""
    return _compile_lean("llq 1\n", None, "qlink", paths, inputs=object_inputs(objects, root),
                         inspect_only=True, inventory=inventory)


def _lean_body(source, filename, *, classical=False, control=False):
    first, _, rest = source.partition("\n")
    language = "llc" if classical else "llq"
    version = 2 if control else 1
    if first.strip() != f"{language} {version}":
        hint = f" (for IR on stdin use --from {language}ir)" if str(filename) == "-" else ""
        raise Error(f"{filename}:1: expected '{language} {version}' (Lean DSL){hint}")
    if not shutil.which("lean"):
        toolchain = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
        raise ToolUnavailable(f".{language} input requires Lean {toolchain} on PATH, .{language}ir needs no Lean installation")
    # Keep source line numbers intact. Use Lean's parser for imports and terms.
    module = "LLVQM.ClassicalFrontend" if classical else "LLVQM"
    if control:
        module = "LLVQM.Control.Frontend"
    return f"import {module}\n" + rest


def lean_source(source, filename, paths, *, classical=False, control=False):
    body = _lean_body(source, filename, classical=classical, control=control)
    return body, _lean_env(list(map(str, paths)))


def _lean_env(roots):
    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = (ROOT / "lean-toolchain").read_text().strip()
    search = [str(BUILD / "lib/lean"), *roots]
    if env.get("LEAN_PATH"):
        search.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = os.pathsep.join(search)
    for key in ("LLVQM_OVERRIDE", "LLVQM_SOURCE_MAP", "LLVQM_OBJECT", "LLVQM_OUTPUT",
                "LLVQM_DEBUG_SOURCE", "LLVQM_CONTROL_RUN", "LLVQM_FAMILY_INFO", "LLVQM_EXPANSION",
                "LLVQM_EMIT_OBJECT", "LLVQM_CONTROL_BUILD"):
        env.pop(key, None)
    return env


def _control_source(source, filename, paths, classical, entry):
    from .control import ControlSource
    if not paths and entry is None:
        return ControlSource(source, filename, paths, classical)
    # A source consumer can depend on an archive or .oq in exactly the same
    # way as a separately compiled unit. Never re-resolve those imports in a
    # different environment when a host shot starts.
    from .abi import Session
    from .inspection import Source
    # The Python API can supply an in-memory LLC program with the default
    # diagnostic filename "input.llq". Its validated header fixes the mode.
    body = _lean_body(source, filename, classical=classical, control=True)
    original = Source(Path(filename), source, "llc2" if classical else "llq2", body)
    session = Session()
    with tempfile.TemporaryDirectory() as directory:
        name = "Input" if str(filename) == "-" else Path(filename).stem
        obj = Path(directory)/(name + ".oq")
        module = _object_name(obj, None)
        _compile_lean(source, None, filename, paths, output=(module, obj), session=session, original=original)
        return link_objects([(module, str(obj))], entry, paths, session=session)


def compile_source(source, entry=None, filename="input.llq", paths=(), *, locations=None, family=None,
                   classical=None, debug=False):
    header = source.partition("\n")[0].strip()
    if classical is None:
        classical = Path(filename).suffix == ".llc" or header in ("llc 1", "llc 2")
    if header in ("llc 2", "llq 2"):
        if locations is not None:
            locations.clear()
        if family is not None:
            family.clear()
        return _control_source(source, filename, paths, classical, entry).compile(locations=locations)
    if classical and entry is not None:
        raise Error("LLC 1 uses the file's #run, --entry is unsupported")
    from .abi import Session
    return _compile_lean(source, entry, filename, paths, locations=locations, family=family,
                         classical=classical, session=Session(debug=debug))


def _import_plan(command, text, env, paths):
    from .archive import LibraryPaths
    if isinstance(paths, LibraryPaths):
        return paths.resolve(command, text, env)
    return json.loads(invoke(command, text, env))


def scan_dependencies(sources, paths=(), root=None):
    """Yield object rules in build order without elaborating any source."""
    roots = list(map(str, paths))
    modules = object_inputs(sources, root)
    outputs = [_module_path(path, root).with_suffix(".oq") for path in sources]
    texts = (path.read_text(encoding="utf-8") for path in sources)
    headers = _source_headers(sources, modules, texts)
    try:
        rows = _import_plan([DRIVER, "--make-deps", json.dumps(roots)], headers, _lean_env(roots), paths)
    except Error as exc:
        if "unresolved module:" in str(exc):
            raise Error(f"{exc}\nPass the imported .llq explicitly, use -I DIR for .oq or .olean modules "
                        "or -L DIR -lNAME for a library.") from exc
        raise
    for i in _source_order(sources, [row["required"] for row in rows]):
        yield outputs[i], sources[i], [outputs[j] for j in rows[i]["required"]], rows[i]["modules"]


def _compile_lean(source, entry, filename, paths, *, locations=None, output=None, inputs=(),
                  available=(), select_objects=False, session=None, inspect_only=False,
                  inventory=False, module=None, classical=False, family=None, original=None, root=None, together=()):
    from .abi import Session
    from .diagnostics import LocatedError
    from .driver import report
    from .inspection import Source, run_lean
    from .objects import build as build_object, source_id
    report("check-abi" if inspect_only else "compile" if output else "specialize", filename)
    if output:
        original = original or Source.parse(Path(filename), source)
        classical = original.mode.startswith("llc")
        body = original.body
    else:
        body = _lean_body(source, filename, classical=classical)
        original = Source(Path(filename), source, "llc1" if classical else "llq1", body, entry)
    session = session or Session()
    roots = list(map(str, paths))
    env = _lean_env(roots)
    if (Path(filename).suffix == ".llq" and ((session and session.debug) or not output)
            or entry is not None and not output):
        env["LLVQM_DEBUG_SOURCE"] = str(filename)
    options = {"roots": roots, "inputs": inputs}
    if available:
        options["available"] = available
    if output:
        options["output"] = output[0]
        env["LLVQM_OBJECT"] = "1"
    if entry is not None:
        env["LLVQM_OVERRIDE"] = "1"
        body = original.input()
    with tempfile.TemporaryDirectory() as d:
        target = Path(d) / "circuit.json"
        if not output:
            env["LLVQM_OUTPUT"] = str(target)
        family_path = Path(d) / "family.json"
        if family is not None:
            family.clear()
            env["LLVQM_FAMILY_INFO"] = str(family_path)
        map_path = Path(d) / "sites.json"
        if locations is not None:
            env["LLVQM_SOURCE_MAP"] = str(map_path)
        try:
            options["snapshot"] = str(Path(d)/"imports")
            check = [DRIVER, "--abi-imports", str(filename), json.dumps(options)]
            plan = _import_plan(check, body, env, paths)
            original.shared_stdin = any(row["kind"] == "oq" for row in plan["graph"]["modules"])
            graph = plan["graph"]
            abi = session.check(graph, emit=bool(output), inventory=inventory,
                                dialect=None if inspect_only or select_objects else original.mode)
            original.object_files = session.debug_files
            original.object_lines = session.source_lines
            if session and session.dependencies is not None:
                session.dependencies.record(filename, plan["graph"]["modules"], output)
            if inspect_only:
                return abi
            if select_objects:
                from .objects import choose
                selection = choose(inputs, entry, abi, session)
                session.owner = selection.output_name
                session.selection = selection
                classical = selection.dialect.startswith("llc")
                if selection.dialect.endswith("2"):
                    from .control import LinkedControl
                    return LinkedControl(selection, entry, plan, abi, env, session)
                if selection.entry:
                    original.selected = dict(file=selection.file, **selection.entry["range"])
                    body += f'#eval _root_.{selection.entry["symbol"]} ()\n'
                elif classical:
                    # Check explicit selections with the same declaration
                    # restrictions as an LLC 1 #run, including transitive uses.
                    original = Source(Path("--entry"), "", "llc1", "", entry, entry_prefix="#run ")
                    body = graph["header"] + "\n#llc_file " + json.dumps(original.input(), ensure_ascii=False)
            setup = Path(d) / "setup.json"
            setup.write_text(json.dumps(plan["setup"]), encoding="utf-8")
            cmd = ["lean", "--stdin", f"--setup={setup}"]
            if select_objects and together and selection.dialect == "llq1":
                from .entries import NamedEntries, eligible
                if eligible(together, graph, abi):
                    return NamedEntries(original, together, target).run(cmd, env, session)
            if output:
                env["LLVQM_EMIT_OBJECT"] = original.mode
                env["LLVQM_DEBUG_SOURCE"] = source_id(graph["module"])
                if classical or original.mode.endswith("2"):
                    body = graph["header"] + "\n" + original.command(False)
                cmd.extend(["-DElab.async=false", "-c", str(Path(d)/"module.c")])
            elif classical and not select_objects:
                body = graph["header"] + "\n#llc_file " + json.dumps(body, ensure_ascii=False) + "\n"
                cmd.append("-DElab.async=false")
            if output:
                payload = json.dumps(abi, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
                literal = json.dumps(payload, ensure_ascii=False)
                body += f"\ndef _root_.LLVQM.ABI.Manifest.{output[0]} : _root_.String := {literal}\n"
                body += "#llvqm_object_index\n"
                cmd.extend(["-o", str(output[1])])
            if session and session.temps:
                session.temps.lean(body, module, payload if output else None)
            run_lean(cmd, body, env, original)
            if output:
                saved = json.loads(invoke([DRIVER, "--read-abi", output[1], output[0]], env=env))
                if saved["manifest"] != payload or saved["imports"] != plan["graph"]["imports"]:
                    raise Error(f"{filename}: ABI manifest or imports changed during compilation")
                c = (Path(d)/"module.c").read_bytes()
                data = build_object(output, c, saved, filename, Path(d), debug=session.debug, root=root)
                output[1].write_bytes(data)
                session.sources[tuple(graph["module"])] = str(filename)
                session.source_lines[source_id(graph["module"])] = source.split("\n")
                if session.temps:
                    session.temps.sources[Path("sources")/module.with_suffix(".c")] = c
        except LocatedError:
            raise
        except Error as e:
            raise Error(re.sub(r"(?:<stdin>|stdin)(?=:)", lambda _: str(filename), str(e))) from e
        if output:
            return
        if not target.is_file():
            raise Error(f"{filename}: missing #run or #circuit, select a circuit with --entry")
        ir = kernel(json.loads(target.read_text()), "checkClassical" if classical else "check")
        if family is not None and family_path.is_file():
            family.update(json.loads(family_path.read_text()))
        if locations is not None:
            locations.clear()
            if map_path.is_file():
                locations.update(_source_sites(ir, original, json.loads(map_path.read_text())))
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


def default_passes(ir, *, omit=(), check_original=False):
    """Use the declared model. An older receipt omits the passes added after it."""
    available = PASSES
    if ir.get("coefficients", {}).get("name") is not None:
        from .control_opt import gate_kernel
        action = "availablePasses" if check_original else "passes"
        available = (kernel if ir["format"] == "llvqm.ir/1" else gate_kernel)(ir, action)
    return [name for name in available if name not in omit]


def optimize(ir, passes=None):
    passes = None if passes is None else list(passes)
    if passes and any(p in CONTROL_PASSES for p in passes):
        for _, ir, _ in _run_stages(ir, passes, None):
            pass
        return ir
    if ir["format"] != "llvqm.ir/1":
        from .control_opt import gate_kernel, restore
        return restore(ir, gate_kernel(ir, "opt", passes=passes))
    return kernel(ir, "opt", passes=passes)


def _stages(pipeline):
    # Mirror Checked.optimize. Adjacent cancellations share one stack.
    for single, names in groupby(pipeline, lambda name: name in (*FOLD_PASSES, *CONTROL_PASSES, "merge-rz")):
        if single:
            for name in names:
                yield [name]
        else:
            yield list(names)


def _run_stages(ir, pipeline, timings):
    def run(source, stage):
        if timings is not None:
            start = perf_counter_ns()
        if stage[0] in CONTROL_PASSES:
            from .control_opt import rewrite
            result = rewrite(source, stage[0])
        else:
            result = optimize(source, stage), None
        if timings is not None:
            timings.append(dict(passes=list(stage), elapsedNs=perf_counter_ns()-start))
        return result

    pending = []
    for stage in _stages(default_passes(ir) if pipeline is None else pipeline):
        ir, origins = run(ir, stage)
        yield stage, ir, origins
        if stage != ["merge-rz"]:
            pending = [] if stage[0] in (*FOLD_PASSES, *CONTROL_PASSES) else stage
            continue
        # Each newly exposed pair triggers a productive retry of the group.
        while pending and any(
            a.get("op", "gate") == b.get("op", "gate") == "gate" and
            inverse_rule(a["name"], a["wires"], b["name"], b["wires"]) in pending
            for block in ir["blocks"] for a, b in zip(block["ops"], block["ops"][1:])
        ):
            ir, _ = run(ir, pending)
            yield pending, ir, None
            ir, _ = run(ir, stage)
            yield stage, ir, None
        pending = []


def trace_steps(ir, pipeline, *, timings=None):
    """Yield each kernel result together with its reproducible rewrite record."""
    for stage, result, origins in _run_stages(ir, pipeline, timings):
        changes = []
        if origins is not None:
            updated = {b["id"]: b for b in result["blocks"]}
            for block in ir["blocks"]:
                new = updated.get(block["id"])
                if new != block:
                    changes.append(dict(block=block["id"], start=0, original=block["ops"],
                                        replacement=new["ops"] if new else [],
                                        terminator=new["term"] if new else None,
                                        params=new["params"] if new else None))
            yield result, {"pass": stage[0], "before": digest(ir), "after": digest(result),
                           "changes": changes, "origins": origins}
            ir = result
            continue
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
            changes.append(dict(block=before.get("id", index), start=start, original=a[start:len(a)-end],
                                replacement=b[start:len(b)-end]))
        yield result, {"pass": stage[0] if len(stage) == 1 else stage,
                       "before": digest(ir), "after": digest(result), "changes": changes}
        ir = result


def trace(ir, pipeline=None, *, timings=None):
    records = []
    for ir, record in trace_steps(ir, pipeline, timings=timings):
        records.append(record)
    return ir, records


def _bind_step(ir, bindings, *, record=True):
    bindings = [list(pair) for pair in bindings]
    if ir["format"] != "llvqm.ir/1":
        from .control_opt import gate_kernel, restore
        if ir["format"] not in ("llvqm.ir/2", "llvqm.host-layout/1"):
            raise Error("unsupported control format for angle binding")
        result = restore(ir, gate_kernel(ir, "bind", bindings=bindings))
    else:
        result = kernel(ir, "bind", bindings=bindings)
    if not record:
        return result, None
    return result, {"pass": "bind", "bindings": bindings, "before": digest(ir), "after": digest(result)}


def _group_step(ir, *, record=True):
    if ir["format"] != "llvqm.ir/1":
        from .control_opt import gate_kernel, restore
        grouped = gate_kernel(ir, "group-wires")
        result = restore(ir, grouped["flow"])
    else:
        grouped = kernel(ir, "group-wires")
        result = grouped["flow"]
    if not record:
        return result, None
    return result, {"pass": "group-wires", "order": grouped["order"],
                    "before": digest(ir), "after": digest(result)}


def _score(ir, tune):
    from .metrics import TUNINGS, candidate_metrics
    if ir["format"] != "llvqm.ir/1":
        from .control_opt import metrics
        counts = metrics(ir)
        if counts["path_depth_bound"] is None:
            # Use only static counts when there is no finite path bound.
            return (counts["multi_qubit"], counts["non_rz_gates" if tune == "kingston" else "gates"])
    else:
        counts = candidate_metrics(ir, tune)
    fields = ("path_multi_qubit_max", "path_depth_bound") if tune == "generic" else TUNINGS[tune]
    return tuple(counts[key] for key in fields)


def level_steps(ir, level, bindings=(), *, record=True, tune="generic", options=None):
    """Yield only the selected transformations, in replay order."""
    from .optimization import Options, steps
    yield from steps(ir, level, bindings, record=record, tune=tune, options=options or Options())


def optimize_level(ir, level, bindings=(), *, history=None, tune="generic", options=None):
    """Specialize either checked IR using the policy shared with the debugger."""
    if options is not None and options.reporting:
        from .optimization import run
        ir, log = run(ir, level, bindings=bindings, tune=tune, options=options)
        if history is not None:
            history.extend(log.trace)
        return ir
    for ir, event in level_steps(ir, level, bindings, record=history is not None, tune=tune, options=options):
        if history is not None:
            history.append(event)
    return ir


def replay(ir, records):
    for row in records:
        if digest(ir) != row["before"]:
            raise Error("rewrite input mismatch")
        stage = row["pass"]
        if stage == "group-wires":
            ir, event = _group_step(ir)
            expected = [event]
        elif stage == "bind":
            ir, event = _bind_step(ir, row["bindings"])
            expected = [event]
        else:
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


def _live(ir):
    return not isinstance(ir, dict) or ir.get("format") == "llvqm.ir/2"


def _live_session(ir, *, jit=False, **options):
    from .control import ControlSession
    return ControlSession(ir, jit=jit, **options)


def run(ir, samples=None, *, bindings=(), seed=None, jit=False, max_qubits=20, inputs=None,
        max_steps=None, trace_limit=0):
    """Run a flow or a live controller. A finite budget may return a running observation."""
    if _live(ir) or max_steps is not None or trace_limit or inputs is not None:
        with _live_session(ir, inputs=inputs, samples=samples, seed=seed, bindings=bindings,
                           max_qubits=max_qubits, trace_limit=trace_limit, jit=jit) as session:
            return session.run() if max_steps is None else session.advance(max_steps)
    draws = samples_for(ir, samples, seed)
    if jit:
        from .qir import execute
        return execute(kernel(ir, "lower", bindings=bindings), draws, max_qubits)
    return kernel(ir, "run", samples=draws, bindings=bindings, maxQubits=max_qubits)


def _complete(session):
    result = session.run()
    if result["status"] != "returned":
        raise Error(result["message"])
    return result


def run_samples(ir, rows, *, bindings=(), jit=False, max_qubits=20, inputs=None):
    """Execute explicit sample rows in bounded batches with one lowering."""
    from itertools import islice
    rows = iter(rows)
    if _live(ir) or inputs is not None:
        try:
            first = next(rows)
        except StopIteration:
            return
        if first is None:
            raise Error("expected an explicit sample row")
        with _live_session(ir, inputs=inputs, samples=first, bindings=bindings,
                           jit=jit, max_qubits=max_qubits) as session:
            yield _complete(session)
            for row in rows:
                session.restart(samples=row)
                yield _complete(session)
        return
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


def run_shots(ir, shots, *, bindings=(), seed=None, jit=False, max_qubits=20, inputs=None):
    """Bound transport memory even for circuits with many possible paths."""
    if shots < 1:
        raise Error("shots must be positive")
    if _live(ir) or inputs is not None:
        with _live_session(ir, inputs=inputs, seed=seed, bindings=bindings,
                           jit=jit, max_qubits=max_qubits) as session:
            for i in range(shots):
                if i:
                    session.restart()
                yield _complete(session)
        return
    count = _draw_count(ir)
    rng = random.Random(seed)

    def samples():
        for _ in range(shots):
            yield [rng.random() for _ in range(count)]

    yield from run_samples(ir, samples(), bindings=bindings, jit=jit, max_qubits=max_qubits)


def input_format(path, fmt=None):
    suffix = "llq" if str(path) == "-" else Path(path).suffix[1:]
    if suffix == "llc" and fmt not in (None, "llc"):
        raise Error("an .llc file requires LLC source checks")
    if suffix in ("llcir", "llqir") and fmt in ("llc", "llq"):
        raise Error("IR files cannot be used as Lean source")
    return fmt or suffix


def load(path, entry=None, fmt=None, paths=(), *, locations=None, family=None, verify_only=False,
         debug=False, root=None):
    """Load a version 1 flow, or checked data of either version with verify_only."""
    from .control import ControlSource
    program = read_program(path, entry, fmt, paths, locations=locations, family=family,
                           verify_only=verify_only, debug=debug, root=root)
    if isinstance(program, ControlSource):
        ir = program.compile(locations=locations)
        if not verify_only:
            raise Error("version 2 control requires verify_only=True or ControlSession")
        return ir
    return program


def read_program(path, entry=None, fmt=None, paths=(), *, locations=None, family=None, verify_only=False,
                 debug=False, root=None):
    """Keep trusted control source separate until the caller selects a mode."""
    import sys
    if family is not None:
        family.clear()
    if locations is not None:
        locations.clear()
    fmt = input_format(path, fmt)
    if fmt == "oq":
        if str(path) == "-":
            raise Error("object input requires a file path")
        return link_objects(object_inputs([path], root), entry, paths, locations=locations, family=family)
    if root is not None:
        raise Error("--root requires .oq input or output")
    data = sys.stdin.buffer.read() if str(path) == "-" else Path(path).read_bytes()
    if fmt in ("llq", "llc"):
        source = data.decode()
        if source.partition("\n")[0].strip() in ("llc 2", "llq 2"):
            return _control_source(source, path, paths, fmt == "llc", entry)
        return compile_source(source, entry, path, paths, locations=locations, family=family,
                              classical=fmt == "llc", debug=debug)
    if entry is not None:
        raise Error("--entry requires Lean DSL input")
    if fmt in ("llcir", "llqir", "json", "ir"):
        # A repeated format key must not select another version for verification.
        if verify_only:
            from .artifacts import strict_json
            ir = strict_json(data)
        else:
            ir = json.loads(data)
        if isinstance(ir, dict) and ir.get("format") == "llvqm.ir/2":
            if not verify_only:
                raise Error("use verify_only=True for llvqm.ir/2 data or ControlSession for execution")
            # Lean checks the original document, including the byte limit.
            classical = fmt == "llcir" or Path(path).suffix == ".llcir"
            return _check_text(data.decode("utf-8"), "--llcir2" if classical else "--llqir2")
        ir = kernel(ir, "checkClassical" if fmt == "llcir" else "check")
        if locations is not None and str(path) != "-" and fmt != "llcir":
            # Use only a companion validated against these exact artifact bytes.
            from .debug_info import read_info
            if info := read_info(path, expected=ir):
                locations.update({(p["block"], p["instruction"]): p for p in info["locations"]})
        return ir
    if fmt in ("qasm-ir2", "qir-ir2", "qpy-ir2"):
        from .control_import import import_control
        return import_control(data, fmt.removesuffix("-ir2"), filename=str(path))
    if fmt in ("ll", "qir"):
        from .qir import parse
        return kernel(parse(data.decode(), locations=locations, filename=str(path)))
    if fmt in ("qasm", "qpy"):
        from .qiskit_io import read
        return kernel(read(data, fmt))
    raise Error(f"unknown input format {fmt!r}")


EXPORT_PHASE_HINT = ("reusable exports require exact global phase. "
                     "Use llvqm build --global-phase projective for a standalone device file")


def _ir_text(ir):
    """Keep the bytes of saved boundaries identical to the selected data output."""
    style = dict(separators=(",", ":")) if ir["format"] == "llvqm.ir/2" else dict(indent=2)
    return json.dumps(ir, ensure_ascii=False, allow_nan=False, **style) + "\n"


def export(ir, fmt, bindings=(), *, target=None, version="3.0", consumer=None, global_phase="exact",
           inputs=None, input_bits=None):
    if global_phase != "exact":
        raise Error(EXPORT_PHASE_HINT)
    if fmt != "qasm" and (target or consumer or version != "3.0"):
        raise Error("target, consumer and version require OpenQASM output (use --to qasm)")
    v2 = isinstance(ir, dict) and ir.get("format") == "llvqm.ir/2"
    if v2 and (target or consumer not in (None, "standard")):
        raise Error("version 2 control requires a general consumer without a device target")
    if v2 and fmt in ("qasm", "qpy", "ll", "qir", "cudaq"):
        from .control_export import render as emit_control
        return emit_control(ir, fmt, bindings, inputs, input_bits, version)
    if inputs is not None or input_bits is not None:
        raise Error("--inputs and --input-bits require version 2 OpenQASM, QIR, QPY or CUDA-Q output")
    if v2:
        if fmt not in ("llcir", "llqir", "ir", "json"):
            raise Error(f"unsupported version 2 export to {fmt!r}")
        if bindings:
            ir, _ = _bind_step(ir, bindings.items() if isinstance(bindings, dict) else bindings, record=False)
        flags = "--llcir2" if fmt == "llcir" else "--llqir2"
        text = _ir_text(ir)
        _check_text(text, flags)
        return text.encode()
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
        return _ir_text(ir).encode()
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
