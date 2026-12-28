"""Make rules from Lean's parsed imports and the actual ABI preflight graph."""
from contextlib import ExitStack, contextmanager, nullcontext
from pathlib import Path
import sys
import tempfile

from .core import ROOT, Error, conflicts, scan_dependencies


def staged_dependencies(dependencies, outputs):
    """Validate and stage rules before publishing build products. Install them last."""
    return dependencies.stage(outputs) if dependencies else nullcontext()


def quote(path, *, target=False):
    """Quote one literal Make word. Backslashes before whitespace also need quoting."""
    text = str(path)
    if not text or any(c in text for c in "\r\n\0=;|"):
        raise Error(f"invalid Make path: {text!r}")
    result = []
    slashes = 0
    for char in text:
        if char in " \t#:" or (target and char == "%"):
            result.append("\\" * (slashes + 1))
        if char == "$":
            result.append("$")
        result.append(char)
        slashes = slashes + 1 if char == "\\" else 0
    return "".join(result)


class Dependencies:
    """Keep source names and original module paths, never temporary ABI snapshots."""

    def __init__(self, options):
        from .debug_info import sidecar
        self.inputs = list(options.inputs)
        self.extra = list(map(Path, getattr(options, "stage_files", ()) or ()))
        # A staged link reads the maps of every input even without -g.
        if (self.extra or options.debug_info or options.save_temps or options.march
                or options.optimization.reporting or options.optimization.requested):
            files = self.inputs + self.extra
            self.extra.extend(sidecar(p) for p in files if p.suffix in (".llqir", ".llcir")
                              and sidecar(p).is_file())
        if (options.march and not options.compile_only and options.depmode in ("-MD", "-MMD")
                and (not options.emit_ir or "device" in options.stage)):
            self.extra.append(ROOT/"profiles"/(options.march + ".json"))
        cost = getattr(options, "cost", None)
        if cost:
            self.extra.extend(map(Path, cost.paths))
        self.includes = [(Path(d), Path(d).resolve()) for d in options.include]
        self.local = options.depmode in ("-MM", "-MMD")
        self.phony = options.MP
        self.dest = options.MF
        if (not self.dest and not options.compile_only and not options.emit_ir
                and not options.output and len(options.inputs) == 1):
            self.dest = Path(self.inputs[0].name).with_suffix(".d")
        self.targets = options.targets
        self.multi_stage = options.emit_ir and len(options.stage) > 1
        self.owners = None
        self.imports = {}
        self.aliases = {p.resolve(): p for p in self.inputs if p.suffix == ".oq"}

    def _files(self, modules):
        for row in modules:
            if row["kind"] == "sdk":
                continue
            if "archives" in row:
                yield from map(Path, row["archives"])
                continue
            file = Path(row["file"])
            resolved = file.resolve()
            if resolved in self.aliases:
                yield self.aliases[resolved]
                continue
            # Lean resolves .oq files to absolute paths. Preserve the spelling
            # of -I (including ../build) so Make can match a producer rule.
            for directory, root in self.includes:
                if resolved.is_relative_to(root):
                    file = directory / resolved.relative_to(root)
                    break
            else:
                if self.local and row["kind"] == "olean":
                    continue
            yield file
            if row["kind"] == "olean":
                data, ir = row["artifacts"]
                if len(data) > 1:
                    yield file.with_suffix(".olean.server")
                    yield file.with_suffix(".olean.private")
                if ir:
                    yield file.with_suffix(".ir.sig")
                    yield file.with_suffix(".ir")

    def record(self, filename, modules, output):
        # The final specialization may itself be an import of temporary objects.
        if output:
            self.aliases[Path(output[1]).resolve()] = Path(filename)
        self.imports[Path(filename)] = list(self._files(modules))

    def scan(self, paths, root):
        rules = [(target, [source, *required, *self._files(modules)])
                 for target, source, required, modules in scan_dependencies(self.inputs, paths, root)]
        with self._stage(rules, self.dest or Path("-")):
            pass  # A dependency-only scan has no other outputs.

    def _depfile(self, path):
        # Different stages of one circuit can share a stem (e.g. bell.ll and bell.bc).
        return path.with_name(path.name + ".d") if self.multi_stage else path.with_suffix(".d")

    def destinations(self, outputs):
        return [self.dest] if self.dest else [self._depfile(path) for path in outputs]

    @staticmethod
    def _check_files(files, protected):
        # An output file cannot also be a directory for another product,
        # even when neither path exists yet.
        parents = {parent for path in protected for parent in path.parents}
        for file in files:
            if str(file) == "-":
                continue
            path = file.resolve()
            if (path in protected or path in parents or file.is_dir() or conflicts(file, protected)
                    or any(parent in protected for parent in path.parents)):
                raise Error(f"dependency file would overwrite an input or output: {file}")
            if file.parent.exists() and not file.parent.is_dir():
                raise Error(f"dependency output directory is a file: {file.parent}")

    def check_outputs(self, outputs, *, debug=False):
        if self.targets and len(outputs) != 1:
            raise Error("-MT and -MQ require a single dependency rule")
        protected = {path.resolve() for path in [*self.inputs, *self.extra, *outputs]}
        if debug:
            from .debug_info import sidecar
            protected.update(sidecar(path).resolve() for path in outputs)
        self._check_files(self.destinations(outputs), protected)

    def stage(self, outputs):
        if self.owners is None:
            # A single circuit can produce multiple snapshots of the same inputs.
            files = [*self.inputs, *(p for deps in self.imports.values() for p in deps)]
            rules = [(target, files) for target in outputs]
        else:
            rules = [(target, [src, *self.imports[src]])
                     for target, src in zip(outputs, self.owners, strict=True)]
        return self._stage(rules, self.dest)

    @contextmanager
    def _stage(self, rules, dest):
        from .driver import report
        if self.targets and len(rules) != 1:
            raise Error("-MT and -MQ require a single dependency rule")
        groups = {}
        protected = {path.resolve() for path in self.inputs}
        for target, paths in rules:
            if str(target) == "-":
                raise Error("dependency generation needs a named output")
            protected.add(target.resolve())
            paths = list(dict.fromkeys([*paths, *self.extra]))
            protected.update(p.resolve() for p in paths)
            file = dest or self._depfile(target)
            if not dest and file in groups:
                raise Error(f"duplicate dependency output {file}")
            groups.setdefault(file, []).append((target, paths))
        # Validate and render every rule before replacing any existing depfile.
        self._check_files(groups, protected)
        rendered = {}
        for file, group in groups.items():
            lines = []
            dummy = {}
            for target, paths in group:
                lhs = " ".join(self.targets) if self.targets else quote(target, target=True)
                lines.append(f"{lhs}: {' '.join(quote(p) for p in paths)}\n")
                if self.phony:
                    dummy.update(dict.fromkeys(paths[1:]))
            for target, _ in group:
                dummy.pop(target, None)
            lines.extend(f"{quote(path, target=True)}:\n" for path in dummy)
            rendered[file] = "".join(lines)
        with ExitStack() as stack:
            staged = {}
            for file, data in rendered.items():
                if str(file) != "-":
                    file.parent.mkdir(parents=True, exist_ok=True)
                    tmp = stack.enter_context(tempfile.TemporaryDirectory(dir=file.parent))
                    staged[file] = Path(tmp)/"deps"
                    staged[file].write_text(data, encoding="utf-8")
            yield
            for file, data in rendered.items():
                report("dependencies", file)
                if str(file) == "-":
                    sys.stdout.write(data)
                else:
                    staged[file].replace(file)
