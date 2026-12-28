"""One-based source ranges and a shared terminal/SARIF diagnostic stream."""
from contextlib import contextmanager, nullcontext, redirect_stderr
from contextvars import ContextVar
from dataclasses import dataclass, field
import io
import json
import os
from pathlib import Path
import re
import sys
import tempfile
import unicodedata
from urllib.parse import quote

from .core import Error, same_file


class InvalidOption(Error):
    """An invalid command-line argument interpreted outside argparse."""


def operation_site(message):
    """Decode Compiler.atSite before a Lean diagnostic crosses the Python API."""
    site = re.match(r"^(.+?):(\d+):(\d+):(\d+):(\d+): (.*)$", message, re.S)
    if site:
        return site[1], tuple(int(x) for x in site.group(2, 3, 4, 5)), site[6]


def position(file, line, column, end_line=None, end_column=None, *, source=None):
    """Use Unicode code points, with an exclusive end. Lean may omit the end."""
    if (end_line or line, end_column or column) <= (line, column):
        end_line, end_column = line, column + 1
    point = dict(file=str(file), line=line, column=column,
                 endLine=end_line or line, endColumn=end_column)
    if source is not None:
        lines = source.split("\n")
        if 1 <= line <= len(lines):
            point["text"] = lines[line-1]
    return point


def _width(text):
    """Terminal cells differ from source columns for tabs, kana and combining marks."""
    width = 0
    for c in text:
        if c == "\t":
            width += 8 - width % 8
        elif not unicodedata.combining(c):
            width += 2 if unicodedata.east_asian_width(c) in ("W", "F") else 1
    return width


def _location(point, role):
    path = point["file"]
    if path == "--entry":
        uri = "llvqm:argument/--entry"
    elif path == "-":
        uri = "llvqm:stdin"
    else:
        uri = Path(path).as_uri() if Path(path).is_absolute() else quote(path)
    loc = {"artifactLocation": {"uri": uri}}
    if "line" in point:
        loc["region"] = dict(startLine=point["line"], startColumn=point["column"],
                             endLine=point.get("endLine", point["line"]),
                             endColumn=point.get("endColumn", point["column"]+1))
    return dict(physicalLocation=loc, properties={"role": role})


def _location_text(point):
    name = point["file"]
    if "line" in point and name != "--entry":
        name += f":{point['line']}:{point['column']}"
    return name


def _excerpt(point, paint):
    if "line" not in point:
        return []
    start, col = point["line"], point["column"]
    end, stop = point.get("endLine", start), point.get("endColumn", col+1)
    result = [f"  range [{start}:{col}, {end}:{stop})"]
    if text := point.get("text"):
        before = _width(text[:col-1])
        last = _width(text[:stop-1] if start == end else text)
        # An unindented source line preserves the terminal's tab stops.
        result += [text, " " * before + paint("^" + "~" * max(0, last-before-1), "32")]
    return result


@dataclass
class Diagnostic:
    message: str
    code: str = "llvqm"
    level: str = "error"
    points: list = field(default_factory=list)
    hint: str = ""
    context: dict = field(default_factory=dict)

    def _locations(self):
        seen = set()
        for p in sorted(self.points, key=lambda p: bool(p.get("candidate"))):
            key = tuple(p.get(k) for k in ("file", "line", "column", "endLine", "endColumn", "candidate"))
            if key in seen:
                continue
            seen.add(key)
            yield p, ("candidate" if p.get("candidate") else
                      "primary" if len(seen) == 1 else "contributor")

    def text(self, color=False):
        def paint(s, code):
            return f"\033[1;{code}m{s}\033[0m" if color else s
        if self.code == "llvqm.driver" and self.level == "error" and not self.points:
            # Keep the established "llvqm: ..." prefix for plain driver errors.
            return f"{paint('llvqm', '31')}: {self.message}"
        places = list(self._locations())
        primary = places.pop(0)[0] if places and places[0][1] == "primary" else None
        name = _location_text(primary) if primary else self.context.get("input", "llvqm")
        indices = [f"{k} {self.context[k]}" for k in ("stage", "block", "instruction") if k in self.context]
        if indices and not (primary and "line" in primary):
            name += ": " + ", ".join(indices)
        label = paint(self.level, {"warning": "35", "error": "31"}.get(self.level, "36"))
        out = [f"{paint(name, '37')}: {label}: {self.message}"]
        if primary:
            out.extend(_excerpt(primary, paint))
        for point, role in places:
            out.append(f"{_location_text(point)}: {role}")
            out.extend(_excerpt(point, paint))
        if self.hint:
            out.append(f"  {paint('help', '36')}: {self.hint}")
        return "\n".join(out)

    def sarif(self):
        message = self.message + (f"\nHelp: {self.hint}" if self.hint else "")
        result = dict(ruleId=self.code, level=self.level, message={"text": message})
        result["properties"] = dict(self.context)
        if self.hint:
            result["properties"]["suggestion"] = self.hint
        for index, (point, role) in enumerate(self._locations(), 1):
            loc = _location(point, role)
            if role == "primary":
                result["locations"] = [loc]
            else:
                loc.update(id=index, message={"text": role})
                result.setdefault("relatedLocations", []).append(loc)
        return result


class LocatedError(Error):
    """Keep diagnostics attached to a normal llvqm.Error for library callers."""

    def __init__(self, *issues, show_level=True):
        self.issues = issues
        # Library callers receive a compact description. The CLI uses the
        # structured records, including excerpts and secondary locations.
        lines = []
        for issue in issues:
            primary = next((p for p in issue.points if not p.get("candidate")), None)
            title = f"{_location_text(primary)}: " if primary else ""
            if primary and show_level:
                title += f"{issue.level}: "
            lines.append(title + issue.message + (" " + issue.hint if issue.hint else ""))
        super().__init__("\n".join(lines))


def control_position(ir, message):
    match = re.match(r"block (\d+), (?:instruction (\d+)|edge to \d+|terminator)", message)
    if match:
        label = int(match[1])
        index = int(match[2]) if match[2] else next(
            (len(b["ops"]) for b in ir["blocks"] if b["id"] == label), None)
        if index is not None:
            return label, index


@contextmanager
def control_diagnostics(ir, info):
    """Retain the checked instruction address across export and ORC preparation."""
    try:
        yield
    except Error as exc:
        if not info or isinstance(exc, LocatedError):
            raise
        pos = control_position(ir, str(exc))
        if pos is None:
            raise
        points = [point for point in info.origins.get(pos, ()) if "line" in point]
        if not points:
            raise
        hint = ""
        if "cannot prove Nat fits" in str(exc):
            hint = "Bound the counter before incrementing it, or count down from a bounded value."
        raise LocatedError(Diagnostic(str(exc), "llvqm.control", points=points, hint=hint,
                                      context=dict(block=pos[0], instruction=pos[1]))) from exc


def from_device(issue, device=None):
    """Present the same verified locations as the device search and build manifest."""
    device = device or issue.get("device")
    context = dict(issue.get("transformed", {}))
    if "block" in issue and "instruction" in issue:
        context.update(stage="input", block=issue["block"], instruction=issue["instruction"])
    message = issue["message"]
    if context:
        message = re.sub(r"^(?:line \d+|(?:expanded )?block \d+, instruction \d+): ", "", message)
    if device:
        message = f"{device}: {message}"
        context["device"] = device
    return Diagnostic(message, issue["code"], "warning" if issue["severity"] == "unverified" else "error",
                      issue.get("locations", []), issue.get("suggestion", ""), context)


_stream = ContextVar("llvqm_diagnostic_stream", default=None)


def diagnostic_input(path):
    """Choose the SARIF basename from the parsed input, ignoring -o and --entry."""
    stream = _stream.get()
    if stream and stream.format == "sarif-file":
        stream.input = Path(path)


def emit(issue):
    stream = _stream.get()
    if stream and stream.results is not None:
        stream.results.append(issue.sarif())
    else:
        print(issue.text(stream and stream.color), file=sys.stderr)


def _legacy(message):
    match = re.match(r"^(.*?):(\d+):(\d+): (?:error(?:\([^)]+\))?: )?(.*)$", message, re.S)
    if match:
        return Diagnostic(match[4], points=[position(match[1], int(match[2]), int(match[3]))])
    if message.startswith("--entry: error: "):
        return Diagnostic(message[16:], "llvqm.entry", points=[{"file": "--entry"}])
    return Diagnostic(message, "llvqm.driver")


def record_request_error(exc):
    """qJIT always returns errors in its JSON lines. Only mirror them to SARIF."""
    stream = _stream.get()
    if stream and stream.results is not None:
        issues = exc.issues if isinstance(exc, LocatedError) else [_legacy(str(exc))]
        for issue in issues:
            emit(issue)


def _diagnostic_conflict(path, argument):
    # Arguments can include expressions much longer than a filename.
    try:
        return same_file(path, argument)
    except (OSError, ValueError):
        return False


class _Stream:
    def __init__(self, argv):
        self.format = "text"
        self.input = None
        color = "auto"
        self.args = []
        for i, arg in enumerate(argv):
            if arg == "--":
                self.args.extend(argv[i:])
                break
            if arg in ("-fdiagnostics-color", "-fno-diagnostics-color"):
                color = "always" if arg == "-fdiagnostics-color" else "never"
            elif arg.startswith("-fdiagnostics-color="):
                color = arg.partition("=")[2]
            elif arg.startswith("-fdiagnostics-format="):
                self.format = arg.partition("=")[2]
            else:
                self.args.append(arg)
        if self.format not in ("text", "sarif", "sarif-stderr", "sarif-file"):
            raise InvalidOption("expected -fdiagnostics-format=text, sarif-stderr or sarif-file")
        if color not in ("auto", "always", "never"):
            raise InvalidOption("expected -fdiagnostics-color=auto, always or never")
        self.color = color == "always" or (color == "auto" and sys.stderr.isatty()
                                             and not os.getenv("NO_COLOR") and os.getenv("TERM") != "dumb")
        self.results = None if self.format == "text" else []
        self.other = io.StringIO()

    def finish(self, status):
        if self.results is None:
            return status
        # argparse and toolchain messages must never corrupt a JSON stream.
        other = self.other.getvalue().strip()
        if other and (not status or not any(r["level"] == "error" for r in self.results)):
            self.results.append(Diagnostic(other, "llvqm.driver", "error" if status else "note").sarif())
        rules = [{"id": k} for k in dict.fromkeys(r["ruleId"] for r in self.results)]
        run = {"tool": {"driver": {"name": "llvqm", "rules": rules}},
               "columnKind": "unicodeCodePoints", "results": self.results}
        document = json.dumps({"version": "2.1.0", "runs": [run]}, ensure_ascii=False) + "\n"
        if self.format == "sarif-file" and "-###" not in self.args:
            first = self.input.name if self.input and str(self.input) != "-" else "llvqm"
            path = Path(first + ".sarif")
            if path.is_symlink() or any(_diagnostic_conflict(path, x) for x in self.args):
                raise Error(f"refusing to overwrite another input or output with diagnostics: {path}")
            with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
                staged = Path(tmp)/"report.sarif"
                staged.write_text(document, encoding="utf-8")
                staged.replace(path)
        else:
            sys.stderr.write(document)
        return status


def dispatch(main):
    # Expand once before interpreting global switches, subcommands or -###.
    # An unreadable file still honors an explicit diagnostic format on argv.
    argv = sys.argv[1:]
    failure = None
    if any(arg.startswith("@") for arg in argv):
        from .response import expand
        try:
            argv = expand(argv)
        except Error as exc:
            failure = exc
    try:
        stream = _Stream(argv)
    except InvalidOption as exc:
        print(f"llvqm: {exc}", file=sys.stderr)
        return 2
    original, sys.argv = sys.argv, sys.argv[:1] + stream.args
    token = _stream.set(stream)
    try:
        with redirect_stderr(stream.other) if stream.results is not None else nullcontext():
            try:
                if failure is not None:
                    raise failure
                status = main() or 0
            except SystemExit as exc:
                status = exc.code or 0
            except InvalidOption as exc:
                emit(_legacy(str(exc)))
                status = 2
            except LocatedError as exc:
                for issue in exc.issues:
                    emit(issue)
                status = 1
            except (ValueError, ImportError, OSError, LookupError, RuntimeError, TypeError) as exc:
                emit(_legacy(str(exc)))
                status = 1
        return stream.finish(status)
    finally:
        sys.argv = original
        _stream.reset(token)
