"""Per-invocation driver diagnostics and retained compiler intermediates."""
from contextlib import contextmanager
from contextvars import ContextVar
import hashlib
import json
import os
from pathlib import Path
import shlex
import sys
import tempfile

from .core import Error, ROOT, VERSION, _ir_text, conflicts


_verbose = ContextVar("llvqm_verbose", default=False)


def verbose():
    return _verbose.get()


def report(*args):
    if verbose():
        print(" " + shlex.join(map(str, args)), file=sys.stderr, flush=True)


@contextmanager
def diagnostics(options, program, argv):
    token = _verbose.set(options.verbose or options.dry_run)
    try:
        if verbose():
            toolchain = (ROOT/"lean-toolchain").read_text().strip()
            mode = " (dry run)" if options.dry_run else ""
            print(f"{program} {VERSION}  {toolchain}{mode}", file=sys.stderr)
            report(*program.split(), *argv)
        yield
    finally:
        _verbose.reset(token)


def temp_path(output, mode):
    output = Path(output)
    parent = Path(".") if mode == "cwd" else output.parent
    return parent/(output.name + ".temps")


def _digest(data):
    return hashlib.sha256(data).hexdigest()


class Temps:
    """Collect the actual inputs to each tool. Publish only complete snapshots."""

    def __init__(self, options, deps):
        self.mode = options.save_temps
        self.output = options.output if str(options.output) != "-" else None
        self.deps = deps
        from .debug_info import sidecar
        parts = [*options.inputs, *options.stage_files]
        self.inputs = {p.resolve() for p in parts}
        self.inputs.update(sidecar(p).resolve() for p in parts
                           if p.suffix in (".llqir", ".llcir") and sidecar(p).exists())
        if options.cost:
            self.inputs.update(p.resolve() for p in options.cost.paths)
        self.inputs.update(p.resolve() for p in getattr(options.include, "archives", ()))
        self.sources = {}
        self.entries = 0
        self.pending = []

    def lean(self, body, module=None, manifest=None):
        if module is None:
            path = Path(f"entry{self.entries}.lean")
            self.entries += 1
        else:
            path = Path("sources")/module.with_suffix(".lean")
            self.sources[path.with_suffix(".abi.json")] = (manifest + "\n").encode()
        self.sources[path] = body.encode()

    def queue(self, output, files):
        dest = temp_path(output, self.mode)
        if output.is_dir():
            raise Error(f"output is a directory: {output}")
        protected = self.inputs.copy()
        if self.deps:
            protected.update(p.resolve() for p in self.deps.destinations([output]))
        root = dest.resolve()
        if any(p.is_relative_to(root) or conflicts(root, p.parents) for p in protected):
            raise Error(f"-save-temps conflicts with an input or dependency file in {dest}")
        self.pending.append((dest, {**self.sources, **files}))

    @staticmethod
    def _check(dest):
        # A stale build can be refreshed, but never remove a user's files.
        if dest.is_symlink() or (dest.exists() and not dest.is_dir()):
            raise Error(f"invalid -save-temps directory: {dest}")
        if not dest.exists() or not any(dest.iterdir()):
            return
        error = Error(f"-save-temps refuses to replace an unrelated or modified directory: {dest}")
        manifest = dest/"manifest.json"
        if manifest.is_symlink() or not manifest.is_file():
            raise error
        try:
            saved = json.loads(manifest.read_bytes())
        except ValueError as exc:
            raise error from exc
        files = {}
        dirs = set()
        for path in dest.rglob("*"):
            if path.is_symlink():
                raise error
            if path.is_dir():
                dirs.add(path)
            elif not path.is_file():
                raise error
            elif path != manifest:
                files[str(path.relative_to(dest))] = _digest(path.read_bytes())
        parents = {p for name in files for p in (dest/name).parents if p != dest and p.is_relative_to(dest)}
        if dirs != parents or saved != {"schema": "llvqm.temps/1", "files": files}:
            raise error

    def publish(self, protected=()):
        paths = self.inputs | {Path(p).resolve() for p in protected}
        for dest, _ in self.pending:
            if any(p.is_relative_to(dest.resolve()) or conflicts(dest, p.parents) for p in paths):
                raise Error(f"output conflicts with -save-temps directory: {dest}")
            self._check(dest)
        for dest, files in self.pending:
            dest.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
                new, old = Path(tmp)/"new", Path(tmp)/"old"
                new.mkdir()
                hashes = {}
                for name, data in files.items():
                    path = new/name
                    path.parent.mkdir(parents=True, exist_ok=True)
                    with path.open("xb") as f:
                        f.write(data)
                    hashes[str(name)] = _digest(data)
                (new/"manifest.json").write_text(json.dumps(
                    {"schema": "llvqm.temps/1", "files": hashes}, indent=2, sort_keys=True) + "\n")
                if dest.exists():
                    dest.replace(old)
                try:
                    new.replace(dest)
                except OSError:
                    if old.exists():
                        old.replace(dest)
                    raise
            report("save-temps", dest)
        self.pending.clear()


def snapshots(circuit, stop, *, root=None):
    """Serialize only the front-end boundaries reached by this compilation."""
    result = {}
    for stage in ("checked", "bound", "llqir", "lowered"):
        name = "optimized" if stage == "llqir" else stage
        ir = getattr(circuit, stage)
        ext = ".host.json" if ir["format"] == "llvqm.host-layout/1" else ".llqir"
        result[name + ext] = _ir_text(ir).encode()
        if stage == "llqir":
            result.update(circuit.optimized[1].files(root=root))
        if stage == stop:
            break
    return result


def _control_input(path):
    """Only inspect headers or data. A dry run must never evaluate an entry."""
    if not path.is_file():
        return False
    if path.suffix == ".oq":
        from .objects import _indexed_object
        obj = _indexed_object(path)
        return bool(obj and obj.index["dialect"].endswith("2"))
    if path.suffix in (".llq", ".llc"):
        with path.open("rb") as stream:
            return stream.readline().strip() in (b"llq 2", b"llc 2")
    if path.suffix in (".llqir", ".llcir"):
        ir = json.loads(path.read_bytes())
        return isinstance(ir, dict) and ir.get("format") == "llvqm.ir/2"
    return False


def preview(a, deps, *, objects=None):
    """Read headers and direct object indices. Never elaborate or open an archive."""
    from . import machine, qlink, rust_link
    from .core import _module_path, _ordered_sources, object_inputs
    from .debug_info import sidecar
    from .objects import preview_owners

    def outputs(paths, *, stdout_name=None):
        for path in paths:
            report("write", path)
            if a.debug_info and objects is None:
                report("write", sidecar(path))
            if a.save_temps:
                report("save-temps", temp_path(stdout_name or path, a.save_temps))
        if deps:
            for path in deps.destinations(paths):
                report("dependencies", path)

    helper = rust_link.select(a.linker or "python", a.target)
    work = Path("<tmp>")
    stages = a.stage if a.emit_ir else []
    if objects is not None:
        sources = a.inputs
    elif any(p.suffix in qlink.SAVED for p in a.inputs):
        qlink.check_saved_input(a.inputs, a.entry, a.include, a.root,
                                stages=() if a.emit_ir else a.stage, allow_legacy=a.allow_legacy)
        for path in [*a.stage_files, a.inputs[0]]:
            report("kernel", "check", path)
        sources = []
    else:
        sources, imported = qlink._lean_inputs(a.inputs, a.entry)
        if a.root is not None and not imported and len(sources) < 2:
            raise Error("--root requires .oq inputs or multiple .llq files")
        if imported:
            report("check-abi", *imported)

    if sources:
        targets = objects or [work/_module_path(src, a.root).with_suffix(".oq") for src in sources]
        modules = object_inputs(targets, a.root if objects else work)
        # The built-in parser reads imports only. It never loads the modules.
        order = _ordered_sources(sources, modules) if len(sources) > 1 else [(0, None, ())]
        for i, _, _ in order:
            report("compile", sources[i])
            report("lean", "--stdin", f"--setup={work}/setup.json", "-DElab.async=false",
                   "-c", work/"module.c", "-o", targets[i])
            report("llvqm", "--pack-object", targets[i], modules[i][0], work/"object.bin", work/"packed.olean")
            if objects:
                outputs([targets[i]])
        if objects:
            return

    control = any(map(_control_input, a.inputs))
    conditional = a.emit_ir and len(sources) == len(a.inputs) > 1 and a.entry is None
    if not conditional and a.inputs[0].suffix not in qlink.SAVED:
        if not control and not a.emit_ir and a.stage and a.entry:
            report("qlink", "shared Lean import if eligible", *a.stage, a.entry)
        for entry in ([] if a.emit_ir else a.stage) + [a.entry]:
            report("specialize", entry or "<default entry>")
            if control:
                report("llvqm", "--select-control", "or", "lean", "--run", work/"Control.lean")
            else:
                report("lean", "--stdin", f"--setup={work}/setup.json")
    if not a.emit_ir:
        owners = [a.output or machine.default_output(a.march)]
    elif a.inputs[0].suffix not in qlink.SAVED:
        owners = preview_owners(a.inputs, a.entry)
    else:
        owners = a.inputs
    policy = a.optimization.label(a.level)
    for owner in owners:
        if conditional or len(owners) > 1:
            report("if", "entry", "in", owner)
        if a.emit_ir:
            report("emit", owner, policy, *stages)
            paths = [a.output or qlink.ir_path(Path(owner.name), s, a.march) for s in stages]
            host = qlink.HOST_STAGES.intersection(stages)
        else:
            report("qlink", policy, "lower", a.march or ("control/2" if control else "qir"))
            if a.lto:
                report("logical-lto", len(a.stage) + 1, "parts", "check", "bind", "compose", policy)
            paths = [owner]
            host = qlink.HOST_STAGES if a.save_temps and not a.march else set()
        if not stages or any(s != "checked" for s in stages):
            if a.bind:
                report("kernel", "bind", *(f"{name}={value}" for name, value in a.bind))
            if (a.level or a.optimization.requested) and (not stages or any(s not in ("checked", "bound") for s in stages)):
                report("kernel", "opt", policy)
        if a.march and (not stages or "device" in stages):
            machine.report_selection(a.march, a.mtune, a.level, policy, a.device_inputs, a.cost)
            report("verify", machine.CODECS[a.march].device, "readback", "isa")
        if control and not stages and not a.march:
            from . import host_aot, host_lto, standalone
            units = host_lto.preview_units(a.inputs, a.entry)
            if standalone.PORTABLE.is_file() and units in ([], None):
                report("qlink", "embed", standalone.PORTABLE)
            if units != [] and standalone.HOST.is_file():
                report("qlink", "embed", standalone.HOST, "if selected host symbols match")
            if units != [] or not standalone.PORTABLE.is_file():
                report("lean", "--stdin", "-DElab.async=false", "-c", work/"main.c")
            if not units:
                report("qlink", "portable initializer if available", host_aot.MINIMAL_INIT)
            if a.target.sdk:
                report("xcrun", "clang", *a.target.clang_flags, "-I", a.target.sdk/"include")
                report("qlink", "runtime", a.target.cpu,
                       "rebuild" if os.environ.get("LLVQM_MACOS_CACHE") == "0" else "check cache")
            if helper:
                rust_link.preview_control(helper, a.target, units, bool(a.save_temps), a.host_lto)
            elif a.host_lto:
                host_lto.preview_control(work, a.target, units)
            else:
                report("leanc" if not a.target.sdk else "clang", "-O2", "<selected units>",
                       "libllvqm_LLVQM.a", "-o", work/"program")
            report("verify", "executable index", a.target.os, a.target.cpu)
            outputs(paths)
            continue
        if (not stages and not a.march) or any(s in {"lowered", "qir", *qlink.HOST_STAGES} for s in stages):
            report("kernel", "lower")
        if host or (not a.emit_ir and not a.march):
            tool = Path(os.getenv("LLVM_BIN", ""))
            count = 1 if a.emit_ir or a.lto else len(a.stage)+1
            target = a.target if not a.emit_ir else None
            if helper:
                rust_link.preview_qir(helper, target, count, tool, bool(a.save_temps), a.host_lto)
            else:
                for args, source in qlink._host_commands(work, count, host, not a.emit_ir, lambda t: tool/t, target,
                                                         host_lto=a.host_lto):
                    if source:
                        report("generate", source)
                    report(*args)
            if target:
                report("verify", "executable index", target.os, target.cpu)
        stdout_name = qlink.ir_path(Path(owner.name), stages[0], a.march) if str(a.output) == "-" else None
        outputs(paths, stdout_name=stdout_name)
