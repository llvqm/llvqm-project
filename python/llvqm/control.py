"""Resumable shots for legacy circuits, control graphs and trusted Lean hosts."""
from __future__ import annotations

from collections import defaultdict, deque
from copy import copy, deepcopy
import json
import math
from pathlib import Path
import random
import re
import subprocess
import tempfile

from .core import DRIVER, Error, digest, _check_text, _draw_count, invoke, kernel, lean_source, read_program, same_file
from .control_runtime import runtime_options

_MARKER = "llvqm.control/2 "


def _compact(ir):
    return json.dumps(ir, ensure_ascii=False, separators=(",", ":"), allow_nan=False)


def _reply(child, filename, driver, source=None, diagnostic=None):
    messages = []
    for line in child.stdout:
        if line.startswith(_MARKER):
            return json.loads(line[len(_MARKER):])
        messages.append(line.replace(str(driver), str(filename)))
    if source is not None or diagnostic is not None:
        from .inspection import Source, check_messages
        check_messages(messages, diagnostic or Source(Path(filename), source, "control", source))
    error = "".join(messages).strip()
    if not error:
        raise Error(f"{filename}: control frontend stopped without a reply")
    # Elaboration errors already have positions. Runtime lowering reports
    # nested statement locations from the outermost to the failing site.
    error = error.removeprefix("uncaught exception: ")
    site = re.match(r"(?:\d+:\d+:\d+:\d+: )*(\d+):(\d+):(\d+):(\d+): (.*)", error, re.S)
    if site:
        from .diagnostics import Diagnostic, LocatedError, position
        from .inspection import explain
        point = position(filename, *map(int, site.group(1, 2, 3, 4)), source=source)
        message, hint = explain(site[5])
        raise LocatedError(Diagnostic(message, "llvqm.control", points=[point], hint=hint))
    raise Error(error if str(filename) + ":" in error else f"{filename}: {error}")


class ControlSource:
    """A trusted source snapshot, never constructed from a data document."""

    diagnostic = None
    _transform = None
    _host_bindings = ()

    def __init__(self, source, filename, paths, classical):
        if not classical and Path(filename).suffix == ".llc":
            raise Error("an .llc file requires LLC 2 source checks")
        self.filename = filename
        self.source = source
        self.classical = classical
        body, self.env = lean_source(source, filename, paths, classical=classical, control=True)
        mode = "llc" if classical else "llq"
        self.body = invoke([DRIVER, "--prepare-control", mode, filename], body, self.env)

    def _options(self, directory):
        return []

    def _check_selection(self, info):
        pass

    def _finish(self, info):
        if not info["hosts"]:
            text = _compact(info["ir"])
            info["ir"] = _check_text(text, "--llcir2" if self.classical else "--llqir2")
            if self._transform:
                info["ir"] = self._transform(info, info["ir"])
        return info, None

    def start(self, driver, *, execute=False, build=False):
        driver.write_text(self.body, encoding="utf-8")
        env = self.env.copy()
        build = build or self._transform is not None
        if execute:
            env["LLVQM_CONTROL_RUN"] = "1"
        if build:
            env["LLVQM_CONTROL_BUILD"] = "1"
        runtime = runtime_options() if execute else []
        child = subprocess.Popen(["lean", "--json", "-DElab.async=false", *runtime, *self._options(driver.parent),
                                  "--run", driver], env=env,
                                 stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 text=True, encoding="utf-8")
        try:
            info = _reply(child, self.filename, driver, self.source, self.diagnostic)
            self._check_selection(info)
            if execute and info["hosts"]:
                if build:
                    layout = info["layout"]
                    selected = self._transform(info, layout) if self._transform else layout
                    child.stdin.write(self.gate_changes(layout, selected) + "\n")
                    child.stdin.flush()
                return info, child
            rest = child.communicate()[0]
            if child.returncode:
                raise Error(rest.replace(str(driver), str(self.filename)) or "control frontend failed")
            return self._finish(info)
        except BaseException:
            if child.poll() is None:
                child.kill()
            child.communicate()
            raise

    def inspect(self, *, build=False):
        with tempfile.TemporaryDirectory() as d:
            info, _ = self.start(Path(d)/"Control.lean", build=build)
        info["mode"] = "host-only" if info["hosts"] else "portable"
        return info

    def compile(self, *, locations=None):
        details = self.inspect(build=locations is not None)
        if locations is not None:
            locations.update(self.locations(details))
        return self.portable(details)

    @staticmethod
    def portable(info):
        if info["hosts"]:
            raise Error("host-only control has no portable output: " + ", ".join(info["hosts"]))
        return info["ir"]

    @staticmethod
    def gate_changes(original, selected):
        from .control_opt import gate_edits
        edits = gate_edits(original, selected)
        return _compact(edits) if edits else ""

    def optimized(self, transform, *, host_bindings=()):
        """Run the optimizer in the same lowering request that owns the callbacks."""
        result = copy(self)
        result._transform = transform
        # The Lean process validates the original symbolic definition before
        # accepting the optimizer's replacements for individual gate runs.
        result._host_bindings = tuple(host_bindings)
        return result

    def locations(self, info):
        locations = {}
        source = self.source.splitlines() if self.source is not None else None
        for block, (i, (name, site)) in info["sites"]:
            if not site:
                continue
            line, column, end, stop = map(int, site.split(":"))
            filename = self.files[name] if self.source is None else self.filename
            point = dict(file=str(filename), line=line, column=column, endLine=end, endColumn=stop)
            lines = self.lines[name] if source is None else source
            if 1 <= line <= len(lines):
                point["text"] = lines[line-1]
            locations[block, i] = point
        return locations


class LinkedControl(ControlSource):
    """A selection with a frozen set of checked import artifacts. It can outlive
    the temporary archive extraction directory and open more than one shot."""

    def __init__(self, selection, expression, plan, report, env, session):
        from .objects import source_id
        from .inspection import Source
        self.filename = selection.file
        self.source = None
        self.classical = selection.dialect == "llc2"
        self.env = env
        self.diagnostic = Source(Path(self.filename), "", selection.dialect, plan["graph"]["header"],
                                 entry=expression, entry_prefix=f'#llvqm_control_entry "{selection.dialect[:3]}" ')
        self.target = None
        self._symbol = None
        self._expression = expression
        self.sysroot = plan["graph"]["sysroot"]
        self.native_symbols = {}
        if selection.entry:
            self.target = selection.entry["target"]
            self._symbol = selection.entry["symbol"]
            self.diagnostic.selected = dict(file=self.filename, **selection.entry["range"])
            self.body = self.diagnostic.body + f'\ndef main : IO Unit := _root_.{selection.entry["symbol"]} ()\n'
        else:
            self.body = self.diagnostic.input()
        self._setup = plan["setup"]
        self._artifacts = {}
        self.modules = {}
        for row in plan["graph"]["modules"]:
            self.modules[tuple(row["module"])] = row
            if row["kind"] != "sdk":
                for group in row["artifacts"]:
                    for path in group:
                        self._artifacts[path] = Path(path).read_bytes()
        self._controls = {}
        self.files = {}
        self.lines = {}
        for item in report["objects"]:
            if "index" not in item:
                continue
            index = item["index"]
            key = tuple(index["module"])
            for control in index["controls"]:
                name = control["name"]
                self._controls[name] = dict(control, module=key)
                self.files[name] = session.sources.get(key, session.debug_files.get(source_id(key), index["source"]))
                self.lines[name] = session.source_lines.get(source_id(key), [])

    def _object_entry(self, directory):
        """Try a compiled #run or a simple application without evaluating user terms."""
        from .driver import report
        from .entries import plain_objects
        objects = plain_objects(self.modules.values(), control=True)
        if not objects:
            return None
        # The archive may have gone away. Reuse the exact bytes frozen by
        # preflight, even when a path has since been replaced.
        files = []
        for i, row in enumerate(objects):
            file = directory / f"entry{i}.oq"
            file.write_bytes(self._artifacts[row["artifacts"][0][0]])
            files.append(str(file))
        request = dict(symbol=self._symbol, expression=self._expression, classical=self.classical, files=files)
        reply = invoke([DRIVER, "--select-control"], _compact(request), dict(self.env, LLVQM_CONTROL_BUILD="1"))
        if reply.strip() == "fallback":
            report("qlink", "using Lean frontend for", self._symbol or self._expression)
            return None
        line, _, symbols = reply.partition("\n")
        if not line.startswith(_MARKER):
            raise Error("invalid compiled control selection reply")
        info = json.loads(line[len(_MARKER):])
        if info["hosts"]:
            self.native_symbols = dict(json.loads(symbols))
        report("qlink", "selected compiled entry", self._symbol or info["entry"])
        return info

    def start(self, driver, *, execute=False, build=False):
        if build and not execute:
            info = self._object_entry(driver.parent)
            if info is not None:
                self._check_selection(info)
                return self._finish(info)
        return super().start(driver, execute=execute, build=build)

    def _options(self, directory, *, native=None):
        setup = deepcopy(self._setup)
        if native is not None:
            # The standalone driver imports only the selected translation unit
            # and its transitive initializers, never the entire command line.
            setup["name"] = "LLVQMHostMain"
            setup["imports"] = [i for i in setup["imports"] if i["module"] == "Init"]
            for name in ["LLVQM.Control.Standalone", *native]:
                setup["imports"].append(dict(module=name, importAll=False, isExported=True, isMeta=False))
        for i, groups in enumerate(setup["importArts"].values()):
            for group in groups:
                for j, path in enumerate(group):
                    if path in self._artifacts:
                        dest = directory/str(i)/Path(path).name
                        dest.parent.mkdir(exist_ok=True)
                        dest.write_bytes(self._artifacts[path])
                        group[j] = str(dest)
        file = directory/"setup.json"
        file.write_text(_compact(setup), encoding="utf-8")
        return [f"--setup={file}"]

    def native_object(self, key):
        """Use the same frozen Lean and C bytes as the authenticated selection."""
        from .objects import Object
        path = self.modules[key]["artifacts"][0][0]
        return Object.parse(self._artifacts[path])

    def definitions(self, entry):
        todo, selected = [entry], {}
        while todo:
            name = todo.pop()
            if name not in selected:
                selected[name] = self._controls[name]
                todo.extend(reversed(selected[name]["calls"]))
        return list(selected.values())

    def _check_selection(self, info):
        entry = info.get("entry")
        if not entry or self.target and self.target != entry:
            raise Error("control entry disagrees with the checked .oq index")
        # Cross-check what Lean actually lowered with the object call graph.
        # Even a syntactically present host in an untaken arm forbids export.
        references = defaultdict(deque)
        pending = [(entry,)]
        while pending:
            chain = pending.pop()
            name = chain[-1]
            if name in chain[:-1] or name not in self._controls:
                raise Error(f"invalid control reference in .oq: {' → '.join(chain)}")
            control = self._controls[name]
            for host in control["hosts"]:
                path = " → ".join((*chain, host["label"]))
                references[path].append(dict(host, path=path))
            # The definition closure includes empty static loops for checking.
            # Host accounting follows the number of inlined calls.
            calls = control.get("expandedCalls", control["calls"])
            pending.extend((*chain, callee) for callee in reversed(calls))
        # Retain repeated calls and the order of the lowered sites, including
        # direct hosts interleaved with calls to other control definitions.
        ordered = []
        for path in info["hosts"]:
            if not references[path]:
                raise Error(f"missing indexed host reference for {path}")
            ordered.append(references[path].popleft())
        if any(references.values()):
            raise Error("control host references disagree with the checked .oq index")
        info["hostReferences"] = ordered


def _natural(value, name):
    if type(value) is not int or value < 0:
        raise Error(f"{name} must be a nonnegative integer")
    return value


class ControlSession:
    """One prepared program and one live shot at a time, in a context manager.

    Use advance(n) for additional steps and snapshot() for a read-only
    amplitude window. restart() begins a fresh shot after termination.
    A version 2 seed is keyed by shot index. Legacy draws retain their
    original random.Random row order. Use jit=True with portable version
    2 programs for LLVM ORC execution with checked unsigned arithmetic.
    """

    _classical_only = False

    def __init__(self, program, inputs=None, *, paths=(), samples=None, seed=None, shot=0,
                 bindings=(), max_qubits=20, trace_limit=0, jit=False, profile=False):
        if profile and jit:
            raise Error("execution profiles require the reference interpreter")
        self._resume = None
        self._specialization = []
        self._identity = None
        self._profile = profile
        self._jit = jit
        self._worker = None
        self._runtimes = None
        self._program = program
        self._paths = paths
        self._directory = None
        self._host = None
        self._inputs = {} if inputs is None else inputs
        self._samples = samples
        self._seed = seed
        self._first_shot = _natural(shot, "shot")
        self._bindings = list(bindings.items() if isinstance(bindings, dict) else bindings)
        self._max_qubits = _natural(max_qubits, "max_qubits")
        self._trace_limit = _natural(trace_limit, "trace_limit")
        self._child = None
        self._status = None

    def _row(self, shot, samples):
        if samples is not None:
            try:
                samples = list(samples)
            except TypeError as exc:
                raise Error("expected an iterable of samples") from exc
            if any(type(x) not in (int, float) or (isinstance(x, float) and not math.isfinite(x))
                   for x in samples):
                raise Error("expected finite numeric samples")
        elif self._legacy:
            samples = [self._rng.random() for _ in range(self._draws)]
        return dict(shot=shot, seed=self._key, samples=samples)

    def _open(self):
        program = self._program
        if isinstance(program, dict):
            if program.get("format") == "llvqm.ir/2":
                program = _check_text(_compact(program), "--llcir2" if self._classical_only else "--llqir2")
            else:
                program = kernel(program)
        elif not isinstance(program, ControlSource):
            program = read_program(program, paths=self._paths, verify_only=True)
        if (self._jit or self._resume is not None) and isinstance(program, ControlSource):
            program = program.compile()
        if isinstance(program, ControlSource):
            self._directory = tempfile.TemporaryDirectory()
            driver = Path(self._directory.name)/"Control.lean"
            info, self._child = program.start(driver, execute=True)
            if self._child is not None:
                if program._host_bindings:
                    self._bindings = list(program._host_bindings)
                self._host = (program.filename, driver)
                self._legacy = False
                return ""
            program = info["ir"]
            self.close()
        self._legacy = program["format"] == "llvqm.ir/1"
        self._identity = digest(program)
        if self._resume is not None:
            if self._legacy or self._resume[0]["program"] != self._identity:
                raise Error("checkpoint program mismatch")
        if self._jit:
            if self._legacy:
                raise Error("live qJIT sessions require version 2")
            from .control_jit import Worker
            self._directory = tempfile.TemporaryDirectory()
            self._worker = Worker(self._directory.name, program, self._inputs, self._bindings,
                                  self._max_qubits, self._trace_limit, self._classical_only,
                                  self._runtimes)
            self._child = self._worker.child
            return self._worker.header
        if self._legacy:
            if self._classical_only:
                raise Error("a classical session requires version 2 IR data")
            if self._first_shot:
                raise Error("start legacy shots at index zero to preserve the original seed sequence")
            self._draws = _draw_count(program)
            self._rng = random.Random(self._seed)
        self._child = subprocess.Popen(
            [DRIVER, "--shot-session", "1" if self._legacy else "2"],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            text=True, encoding="utf-8")
        return _compact(program) + "\n"

    def __enter__(self):
        if self._child is not None:
            raise Error("control session is already open")
        if not isinstance(self._inputs, dict) or any(type(k) is not str for k in self._inputs):
            raise Error("inputs must be an object with string keys")
        if self._seed is not None:
            _natural(self._seed, "seed")
            if self._samples is not None:
                raise Error("choose samples or a seed")
        try:
            prefix = self._open()
            self._key = self._seed or 0
            if self._resume is not None:
                self._key = self._resume[0]["row"]["seed"]
            elif self._seed is None and self._samples is None and not (self._legacy or self._classical_only):
                self._key = random.SystemRandom().getrandbits(64)
            self._shot = self._first_shot
            cfg = dict(inputs=self._inputs, bindings=self._bindings, maxQubits=self._max_qubits,
                       traceLimit=self._trace_limit, classicalOnly=self._classical_only,
                       row=self._row(self._shot, self._samples), profile=self._profile)
            self._cfg = deepcopy(cfg)
            if self._resume is not None:
                from .checkpoint import chunks
                saved, raw = self._resume
                cfg["resume"] = saved["cursor"]
                self._exchange(prefix + "\n".join([_compact(cfg), *chunks(raw)]))
            else:
                self._exchange(prefix + (self._worker.row(cfg["row"]) if self._worker else _compact(cfg)))
            return self
        except BaseException:
            self.close()
            raise

    def _exchange(self, text, *, snapshot=False):
        child = self._child
        if child is None:
            raise Error("control session is closed")
        try:
            child.stdin.write(text + "\n")
            child.stdin.flush()
            if self._worker:
                reply = self._worker.read()
            elif self._host is not None:
                reply = _reply(child, *self._host)
            else:
                line = child.stdout.readline()
                if not line:
                    raise Error("control interpreter stopped without a reply")
                try:
                    reply = json.loads(line)
                except ValueError as exc:
                    raise Error(line.strip()) from exc
            if snapshot and isinstance(reply, dict) and reply.keys() & {"amplitudes", "error", "cursor", "words"}:
                return reply
            if (snapshot or not isinstance(reply, dict)
                    or reply.get("status") not in ("running", "returned", "failed")):
                raise Error("invalid reply from control interpreter")
            self._status = reply
        except BaseException:
            # A partial exchange cannot be resumed at a known instruction.
            if child.poll() is None:
                child.kill()
            self.close()
            raise

    @classmethod
    def restore(cls, program, path, *, paths=(), max_qubits=20, trace_limit=0, jit=False):
        """Create a session that resumes the saved instruction when opened."""
        if jit:
            raise Error("qJIT cannot restore portable checkpoints")
        from .checkpoint import MAX_QUBITS, load
        data, raw = load(path, _natural(max_qubits, "max_qubits"))
        session = cls(program, data["inputs"], paths=paths)
        session._bindings = data["bindings"]
        session._specialization = data.get("specialization", [])
        session._samples = data["row"]["samples"]
        session._first_shot = data["row"]["shot"]
        session._max_qubits = min(max_qubits, MAX_QUBITS)
        session._trace_limit = _natural(trace_limit, "trace_limit")
        session._resume = data, raw
        return session

    def _specialize_checkpoint(self, transform):
        """Rebuild the selected graph before checking its saved identity.
        Bind angles once, retaining the recipe across subsequent saves."""
        bindings = self._specialization or self._bindings
        self._program = transform(self._program, bindings)
        self._specialization = bindings
        self._bindings = []

    def save_checkpoint(self, path):
        """Atomically save a running portable shot at its next instruction."""
        from .checkpoint import save
        if self._child is None:
            raise Error("control session is closed")
        if self._jit or self._legacy or self._profile or self._host is not None:
            raise Error("checkpoint requires portable IR 2 without qJIT, profiling or host callbacks")
        if self._status["status"] != "running":
            raise Error("checkpoint requires a running shot")
        if isinstance(self._program, (str, Path)) and same_file(self._program, path):
            raise Error("checkpoint must not overwrite the program")

        def get(command):
            result = self._exchange(command, snapshot=True)
            if "error" in result:
                raise Error(result["error"])
            return result

        save(path, self._identity, self._cfg, get, specialization=self._specialization)

    def snapshot(self, offset=0, limit=256):
        """Read amplitudes at the current cursor without consuming a step or draw."""
        _natural(offset, "offset")
        _natural(limit, "limit")
        cmd = self._worker.window(offset, limit) if self._worker else f"snapshot {offset} {limit}"
        result = self._exchange(cmd, snapshot=True)
        if "error" in result:
            raise Error(result["error"])
        return result

    def advance(self, steps):
        """Run up to steps more instructions. Zero just observes the cursor."""
        if self._child is None:
            raise Error("control session is closed")
        _natural(steps, "steps")
        if steps and self._status["status"] == "running":
            if self._worker:
                while steps and self._status["status"] == "running":
                    n = min(steps, 1 << 24)
                    self._exchange(f"a {n}")
                    steps -= n
            else:
                self._exchange(str(steps))
        return deepcopy(self._status)

    def restart(self, *, samples=None):
        """Start the next shot at the entry with fresh wires and identical inputs."""
        if self._child is None:
            raise Error("control session is closed")
        if self._status["status"] == "running":
            raise Error("cannot replace a running shot")
        if (samples is None) != (self._samples is None):
            raise Error("keep the session's sample mode for the next shot")
        row = self._row(self._shot + 1, samples)
        self._exchange(self._worker.row(row) if self._worker else _compact(row))
        self._cfg["row"] = row
        self._shot += 1
        return self.advance(0)

    def run(self):
        """Continue until a return or failure, allowing unbounded iteration."""
        while True:
            result = self.advance(65536)
            if result["status"] != "running":
                return result

    def close(self):
        if self._child is not None:
            child, self._child = self._child, None
            # EOF releases a paused machine. Reap the driver on every exit.
            try:
                child.communicate(timeout=5)
            except subprocess.TimeoutExpired:
                child.kill()
                child.communicate()

        if self._directory is not None:
            self._worker = None
            self._directory.cleanup()
            self._directory = None
            self._host = None

    def __exit__(self, *_):
        self.close()


class ClassicalSession(ControlSession):
    """A version 2 session that refuses all quantum instructions and wires."""

    _classical_only = True

    def __init__(self, program, inputs=None, *, paths=(), jit=False):
        super().__init__(program, inputs, paths=paths, jit=jit)
