"""Inspection of trusted source modules, with no entry or host evaluation."""
from dataclasses import dataclass, field
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from . import core
from .abi import Session
from .diagnostics import Diagnostic, LocatedError, emit, operation_site, position
from .driver import report

_ENTRY = "#llvqm_entry "


def explain(message):
    # Do not leak generated thunks and wrapper commands into editor diagnostics.
    if "llcTerm" in message and "type mismatch" in message:
        actual = re.search(r"has type\s+(.*?)\nbut", message, re.S)
        suffix = f", got {actual[1]}" if actual else ""
        return "type mismatch: expected a Circuit for #run" + suffix, "Return a Circuit with a Readout instance."
    message = re.sub(r"(?:LLVQM\.)?emitEntry|#llvqm_entry", "#run", message)
    if "SourceEntry" in message or "Readout" in message:
        return message.split("\n\nHint:")[0], "Select a Circuit with a Readout instance or a measured or coherent entry."
    if ". For a FamilyV1 use " in message:
        return ("expected a Circuit or EntryV1, got a FamilyV1",
                "Select family.measured request or family.coherent request.")
    if message == "multiple entry points":
        return message, "select one with --entry"
    if "argument type or count mismatch" in message:
        return message, "Match the number and types of the arguments to the function declaration."
    if "maximum number of heartbeats" in message or "maximum recursion depth" in message:
        return message.split("\n\n")[0], "Split large definitions into smaller helpers."
    if "LLVQM.Control.Source.Scalar" in message:
        return message.split("\n\nHint:")[0], "Use Bool or Nat for a control parameter or argument."
    if "LLVQM.Control.Source.Callable" in message:
        return message.split("\n\nHint:")[0], "Use a pure host function on Bool or Nat values."
    if "is not a field of structure `LLVQM.Config`" in message:
        return message, "Check the configuration fields or use #run to select the defaults."
    if "#circuit needs" in message:
        cause, _, hint = message.partition(". Use ")
        if hint:
            return cause, "Use " + hint
    if re.search(r"unknown (?:identifier|constant)", message, re.I):
        return message, "Check the spelling, namespace and imports of this name."
    if "type mismatch" in message.lower():
        return message, "Check the argument and return types at this expression."
    return message, ""


@dataclass
class Source:
    path: Path
    text: str
    mode: str
    body: str
    entry: str | None = None
    shared_stdin: bool = False
    object_files: dict = field(default_factory=dict)
    object_lines: dict = field(default_factory=dict)
    selected: dict | None = None
    entry_prefix: str = _ENTRY

    @classmethod
    def read(cls, path):
        if path.suffix == ".oq":
            raise core.Error(f"{path}: supply source modules, use -I for compiled imports or --check-abi for objects")
        text = sys.stdin.read() if str(path) == "-" else path.read_text(encoding="utf-8")
        return cls.parse(path, text, inspection=True)

    @classmethod
    def parse(cls, path, text, *, inspection=False):
        if path.suffix == ".lean":
            sdk = "LLVQM.ClassicalFrontend" if inspection else "LLVQM"
            return cls(path, text, "lean", f"import {sdk}\n" + text)
        header = text.partition("\n")[0]
        first = header.strip()
        if first not in ("llq 1", "llq 2", "llc 1", "llc 2") or (
                path.suffix in (".llq", ".llc") and first[:3] != path.suffix[1:]):
            raise LocatedError(Diagnostic("expected a matching llc 1, llq 1, llc 2 or llq 2 header",
                               "llvqm.header", points=[position(path, 1, 1, 1, len(header)+1, source=text)]))
        mode = first.replace(" ", "")
        body = core._lean_body(text, path, classical=mode.startswith("llc"), control=mode.endswith("2"))
        if mode == "llq1" and inspection:
            body = body.replace("import LLVQM\n", "import LLVQM.ClassicalFrontend\n", 1)
        return cls(path, text, mode, body)

    def input(self):
        if self.entry is None:
            return self.body
        return self.body + "\n" + self.entry_prefix + self.entry + "\n"

    def command(self, expand):
        if expand:
            cmd = f'#llvqm_expand "{self.mode}"'
        elif self.mode.endswith("2"):
            cmd = f'#control_check "{self.mode[:3]}"'
        else:
            cmd = "#llc_check" if self.mode == "llc1" else "#llq_check"
        return cmd + " " + json.dumps(self.input(), ensure_ascii=False) + "\n"

    def point(self, line, column, endLine=None, endColumn=None, **_):
        start = self.body.count("\n") + 2
        if self.entry is not None and line >= start:
            def offset(row, col):
                if row-start > self.entry.count("\n"):
                    return self.entry.count("\n")+1, len(self.entry.rpartition("\n")[2])+1
                return row-start+1, max(1, col-(len(self.entry_prefix) if row == start else 0))
            return position("--entry", *offset(line, column), *offset(endLine or line, endColumn or column),
                            source=self.entry)
        if self.mode == "lean":
            line = max(1, line-1)
            endLine = max(1, endLine-1) if endLine else None
        return position(self.path, line, column, endLine, endColumn, source=self.text)

    def issue(self, data, *, header=False):
        start = data["pos"]
        stop = data.get("endPos") or start
        point = self.selected or self.point(start["line"], start["column"]+1, stop["line"], stop["column"]+1)
        message = data["data"]
        if header:
            return Diagnostic("invalid import header, " + message, "llvqm.import", data["severity"], [point],
                              "Use import followed by a module name before the first declaration.")
        # An operation rejected by the verifier is more specific than the
        # enclosing entry whose evaluation produced the error.
        if site := operation_site(message):
            file, span, message = site
            if (self.shared_stdin and file in ("<stdin>", "stdin")
                    or file.startswith("llvqm-object-") and file not in self.object_files):
                return Diagnostic(message, "llvqm.source", data["severity"],
                                  hint="Rebuild the imported object with -g to retain its source path.")
            lines = self.object_lines.get(file)
            file = self.object_files.get(file, file)
            if file in ("<stdin>", "stdin"):
                file = str(self.path)
            point = self.point(*span) if file == str(self.path) else position(file, *span)
            if lines and 1 <= span[0] <= len(lines):
                point["text"] = lines[span[0]-1]
        message, hint = explain(message)
        code = "llvqm.entry" if point["file"] == "--entry" else "llvqm.source"
        return Diagnostic(message, code, data["severity"], [point], hint)


def check_messages(lines, source, *, warnings=False):
    """Decode Lean messages independently of the command's own output protocol."""
    errors = []
    for row in lines:
        try:
            data = json.loads(row)
        except ValueError:
            continue
        if not isinstance(data, dict) or "pos" not in data or "data" not in data:
            continue
        if data.get("severity") == "error":
            if errors and data["data"].startswith("Aborting evaluation since "):
                continue
            errors.append(source.issue(data))
        elif warnings and data.get("severity") == "warning" and not data.get("isSilent"):
            emit(source.issue(data))
    if errors:
        raise LocatedError(*errors)


def run_lean(args, body, env, source, *, warnings=False):
    """The elaborator and normal compiler use identical JSON positions."""
    args = [*args, "--json"]
    report(*args)
    proc = subprocess.run(args, input=body, text=True, encoding="utf-8", capture_output=True, env=env)
    check_messages(proc.stdout.splitlines(), source, warnings=warnings)
    if proc.returncode:
        raise core.Error((proc.stderr + proc.stdout).strip() or f"{source.path}: Lean inspection failed")


def _imports(sources, modules):
    data = [(name, (str(s.path), s.body)) for name, s in zip(modules, sources, strict=True)]
    try:
        plan = json.loads(core.invoke([core.DRIVER, "--inspection-plan"], json.dumps(data)))
        order = core._source_order([s.path for s in sources], [x["deps"] for x in plan])
    except core.Error as exc:
        if str(exc).startswith("cyclic import:"):
            cycle = exc.__cause__.args[1]
            points = []
            for i, j in zip(cycle, cycle[1:]):
                # TopologicalSorter reports edges from dependency to importer.
                for span in plan[j]["ranges"]:
                    if span["input"] == i:
                        points.append(sources[j].point(**span))
            raise LocatedError(Diagnostic(str(exc), "llvqm.import", points=points,
                               hint="Remove an import from the cycle.")) from exc
        raise
    return plan, order


def _inspect(source, module, header, paths, local, work, session, expand, output, override):
    roots = list(map(str, paths))
    env = core._lean_env(roots)
    env["LLVQM_OBJECT"] = "1"
    if override:
        env["LLVQM_OVERRIDE"] = "1"
    options = dict(roots=roots, inputs=[], output=module, localSources=local, snapshot=str(work/"imports"))
    try:
        plan = core._import_plan([core.DRIVER, "--abi-imports", str(source.path), json.dumps(options)],
                                 source.body, env, paths)
        session.check(plan["graph"], dialect=source.mode)
    except core.Error as exc:
        chain = str(exc).partition(" → ")[2].split(" → ")[0].splitlines()
        points = [source.point(**r) for r in header["ranges"]
                  if chain and chain[0].split(": ", 1)[0] == r["module"]]
        raise LocatedError(Diagnostic(str(exc), "llvqm.import", points=points[:1],
                           hint="Check the module name and supply its source, -I directory or library.")) from exc
    setup = work / "setup.json"
    setup.write_text(json.dumps(plan["setup"]), encoding="utf-8")
    args = ["lean", "--stdin", "-DElab.async=false", f"--setup={setup}"]
    if output:
        args.extend(["-o", str(output)])
    if expand:
        env["LLVQM_EXPANSION"] = str(work/"expanded")
    run_lean(args, header["header"] + "\n" + source.command(expand), env, source, warnings=True)
    if expand:
        text = (work/"expanded").read_text(encoding="utf-8")
        if source.mode == "llq1":
            text = text.replace("import LLVQM.ClassicalFrontend\n", "import LLVQM\n", 1)
        elif source.mode == "lean":
            text = text.partition("\n")[2]
        return f"-- {source.path}\n{text.rstrip()}\n"


def inspect(inputs, paths=(), root=None, *, expand=False, entry=None):
    """Publish no partial expansions. Only dependencies need temporary .oleans."""
    if sum(str(p) == "-" for p in inputs) > 1:
        raise core.Error("stdin can supply only one source")
    modules = [core._object_name(p, root) for p in inputs]
    sources, failed, errors = [], set(), []
    for i, path in enumerate(inputs):
        try:
            sources.append(Source.read(path))
            continue
        except LocatedError as exc:
            errors.extend(exc.issues)
        except (OSError, UnicodeError) as exc:
            errors.append(Diagnostic(str(exc), "llvqm.input", points=[{"file": str(path)}]))
        # Reserve this module in the import graph. Consumers must not fall
        # back to a stale object while unrelated inputs are still checked.
        failed.add(i)
        sources.append(Source(path, "", "invalid", ""))
    if entry is not None:
        if expand or (not failed and not any(s.mode == "llq1" for s in sources)):
            raise core.Error("--entry requires -fsyntax-only with LLQ 1 input")
        if len(sources) == 1:
            sources[0].entry = entry
        else:
            body = "import LLVQM.ClassicalFrontend\n" + "".join(f"import {m}\n" for m in modules)
            sources.append(Source(Path("--entry"), "", "llq1", body, entry))
            modules.append("_llvqmInspectionEntry")
    plan, order = _imports(sources, modules)
    imported = {i for row in plan for i in row["deps"]}
    session = Session(cache_write=False)
    local, sections = [], []
    with tempfile.TemporaryDirectory(prefix="llvqm-inspect-") as tmp:
        for i in order:
            if i in failed:
                continue
            if problems := plan[i].get("errors"):
                errors.extend(sources[i].issue(problem, header=True) for problem in problems)
                failed.add(i)
                continue
            if failed.intersection(plan[i]["deps"]):
                failed.add(i)
                continue
            work = Path(tmp) / str(i)
            work.mkdir()
            output = work/"source.olean" if i in imported else None
            try:
                section = _inspect(sources[i], modules[i], plan[i], paths, local, work, session, expand, output,
                                   entry is not None)
            except LocatedError as exc:
                failed.add(i)
                errors.extend(exc.issues)
                continue
            if output:
                local.append((modules[i], str(output)))
            if expand:
                sections.append(section)
    if errors:
        raise LocatedError(*errors)
    return "\n".join(sections)
