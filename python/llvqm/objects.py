"""A Lean module with a versioned, target-independent distribution payload.

The Lean serializer owns the layout. A persistent extension contains a single
ByteArray. Only that byte array has a LLVQM-specific representation. A fixed
path slot lets us recover exactly the ordinary build when removing -g data.
"""
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import struct

from .artifacts import strict_json
from .core import DRIVER, Error, ROOT, invoke

SCHEMA = "llvqm.oq/1"
_MAGIC = b"\x00\xffLLVQM.oq/1\r\n\x1a\n"
_HEADER = struct.Struct("<16sQQ")
_CHECK_SIZE = 32
_PATH_SIZE = 4096
_INITIALIZER = re.compile(rb"^LEAN_EXPORT lean_object\* (initialize_[a-zA-Z0-9_]+)\(uint8_t builtin\) \{", re.M)
_DIALECTS = ("llq1", "llc1", "llq2", "llc2", "lean")


def digest(data):
    return "sha256:" + hashlib.sha256(data).hexdigest()


def _json(doc):
    return json.dumps(doc, ensure_ascii=False, sort_keys=True, separators=(",", ":"),
                      allow_nan=False).encode("utf-8")


def source_id(module):
    # The same key is used with and without -g, even for stdin or renamed files.
    return "llvqm-object-" + hashlib.sha256(_json(module)).hexdigest()


def source_path(path):
    """Resolve directory aliases even if the source itself is no longer present."""
    return Path(os.path.realpath(path.parent))/path.name


def source_reference(path, root=None):
    """Return the stored source path and whether it is relative to the SDK."""
    if not path.is_absolute():
        return path, False
    path = Path(os.path.normpath(path))
    # A separate build directory can import A/Gates and B/Gates from the
    # same external source tree. Keep these distinguishable after moving it.
    base = Path(os.path.abspath(root)) if root is not None else None
    cwd = Path.cwd()
    if base is not None and path.is_relative_to(base):
        return path.relative_to(base), False
    # getcwd() may spell the same directory /private/var instead of /var.
    if not path.is_relative_to(cwd) and not path.is_relative_to(ROOT):
        path = source_path(path)
        if base is not None:
            base = Path(os.path.realpath(base))
            if path.is_relative_to(base):
                return path.relative_to(base), False
    if path.is_relative_to(cwd):
        return path.relative_to(cwd), False
    if path.is_relative_to(ROOT):
        return path.relative_to(ROOT), True
    return Path(path.name), False


def _debug_path(path, root=None):
    path, sdk = source_reference(path, root)
    raw = (b"S" if sdk else b"R") + str(path).encode("utf-8")
    if len(raw) > _PATH_SIZE:
        raise Error("debug source path exceeds the .oq path slot")
    return raw.ljust(_PATH_SIZE, b"\0")


def _initializer(c):
    symbols = _INITIALIZER.findall(c)
    if len(symbols) != 1:
        raise Error("expected one Lean module initializer in generated C")
    return symbols[0].decode("ascii")


def _literal(row, key):
    if not isinstance(row.get(key), str):
        raise Error(f"missing .oq {key} literal")
    doc = strict_json(row[key].encode("utf-8"))
    if not isinstance(doc, dict):
        raise Error(f"invalid .oq {key} literal")
    return doc


def _symbols(index):
    """Validate the data-only view before using positions or traversing calls."""
    def text(value):
        return isinstance(value, str) and bool(value)

    def module(value):
        return isinstance(value, list) and bool(value) and all(map(text, value))

    def fields(item, *keys):
        return isinstance(item, dict) and all(text(item.get(k)) for k in keys)

    def located(item):
        r = item.get("range")
        return (isinstance(r, dict) and all(type(r.get(k)) is int and r[k] > 0
                                           for k in ("line", "column", "endLine", "endColumn"))
                and (r["line"], r["column"]) <= (r["endLine"], r["endColumn"]))

    if (not isinstance(index.get("abi"), dict) or index.get("module") != index["abi"].get("module")
            or not module(index.get("module")) or not text(index.get("source"))
            or not all(isinstance(index.get(k), list) for k in ("imports", "declarations", "controls", "entries"))
            or not all(map(module, index["imports"]))):
        raise Error("invalid .oq module index")
    for d in index["declarations"]:
        if (not fields(d, "name", "type") or not located(d) or not isinstance(d.get("references"), list)
                or not all(fields(r, "name") and module(r.get("module")) for r in d["references"])):
            raise Error("invalid .oq declaration")
    control = index["dialect"].endswith("2")
    for f in index["controls"]:
        if (not control or not fields(f, "name", "type", "symbol") or not located(f)
                or not isinstance(f.get("calls"), list) or not all(map(text, f["calls"]))
                or not isinstance(f.get("hosts"), list)):
            raise Error("invalid .oq control definition")
        if "expandedCalls" in f:
            calls = f["expandedCalls"]
            if not isinstance(calls, list) or not all(map(text, calls)) or not set(calls).issubset(f["calls"]):
                raise Error("invalid .oq expanded control calls")
        for h in f["hosts"]:
            if not (fields(h, "name", "type", "label") and module(h.get("module")) and located(h)):
                raise Error("invalid .oq host reference")
    for e in index["entries"]:
        if (not fields(e, "symbol") or not e["symbol"].startswith("LLVQM.ABI.Entries.")
                or not located(e) or e.get("kind") not in ("#run", "#circuit")
                or control and (e["kind"] != "#run" or not fields(e, "target", "selection"))
                or not control and (e.get("target") is not None or e.get("selection") is not None)):
            raise Error("invalid .oq deferred entry")


def _checksum(data, pos):
    buf = memoryview(data)
    check = hashlib.sha256(buf[:pos])
    check.update(buf[pos + _CHECK_SIZE:])
    return check.digest()


def _seal(data, pos):
    return data[:pos] + _checksum(data, pos) + data[pos + _CHECK_SIZE:]


def build(output, c, row, filename, work, *, debug=False, root=None):
    """Ask Lean to serialize the payload after code generation. No user
    commands are elaborated a second time and the C cannot include itself."""
    index = dict(schema=SCHEMA, source=Path(filename).name, abi=_literal(row, "manifest"),
                 imports=row["imports"], c=dict(size=len(c), digest=digest(c)),
                 initializer=_initializer(c), **_literal(row, "index"))
    _symbols(index)
    doc = _json(index)
    slot = _debug_path(Path(filename), root) if debug else bytes(_PATH_SIZE)
    payload = _HEADER.pack(_MAGIC, len(doc), len(c)) + bytes(_CHECK_SIZE) + doc + c + slot
    body, packed = work/"object.bin", work/"packed.olean"
    body.write_bytes(payload)
    invoke([DRIVER, "--pack-object", output[1], output[0], body, packed])
    data = packed.read_bytes()
    start = data.rfind(_MAGIC)
    if start == -1 or data[start:start+len(payload)] != payload:
        raise Error("Lean did not preserve the .oq payload")
    return _seal(data, start + _HEADER.size)


@dataclass(frozen=True)
class Object:
    index: dict
    c: bytes
    debug_file: str | None
    core: bytes
    digest: str
    link_digest: str
    index_size: int
    debug_path_size: int

    def sizes(self):
        """Byte counts of the serialized fields, independent of specialization."""
        return dict(bytes=len(self.core), generatedCBytes=len(self.c), indexBytes=self.index_size,
                    debugSlotBytes=_PATH_SIZE, debugPathBytes=self.debug_path_size)

    @classmethod
    def read(cls, path):
        """Read an index and its generated C without a Lean installation."""
        try:
            return cls.parse(Path(path).read_bytes())
        except Error as exc:
            raise Error(f"{path}: {exc}") from exc

    @classmethod
    def parse(cls, data, row=None):
        start = data.rfind(_MAGIC)
        pos = start + _HEADER.size
        if start < 0 or pos + _CHECK_SIZE > len(data) or not data.startswith(b"olean"):
            raise Error("missing or unsupported .oq index, or truncated object")
        if _checksum(data, pos) != data[pos:pos+_CHECK_SIZE]:
            raise Error("SHA-256 mismatch in .oq data")
        _, size, code_size = _HEADER.unpack_from(data, start)
        first = pos + _CHECK_SIZE
        code = first + size
        path = code + code_size
        if not size or not code_size or path + _PATH_SIZE > len(data):
            raise Error("invalid .oq section lengths")
        index = strict_json(data[first:code])
        if (not isinstance(index, dict) or index.get("schema") != SCHEMA
                or index.get("dialect") not in _DIALECTS):
            raise Error("unsupported .oq schema or dialect")
        _symbols(index)
        if row is None:
            from .abi import validate_record
            validate_record(index["abi"], index["module"], index["imports"], index["dialect"])
        if row is not None:
            # The Lean reader verifies the module name and literal form without
            # evaluating any definition. Match the externally readable mirror.
            expected = _literal(row, "index")
            mirror = {k: index[k] for k in ("module", "dialect", "declarations", "controls", "entries")}
            if (_json(index["abi"]) != _json(_literal(row, "manifest")) or index["imports"] != row["imports"]
                    or _json(mirror) != _json(expected)):
                raise Error("inconsistent .oq index and Lean module")
        c = data[code:path]
        if index.get("c") != dict(size=code_size, digest=digest(c)) or index.get("initializer") != _initializer(c):
            raise Error("incorrect .oq code or module initializer")
        raw = data[path:path+_PATH_SIZE].rstrip(b"\0")
        debug_file = None
        core = data
        if raw:
            try:
                name = raw[1:].decode("utf-8")
            except UnicodeError as exc:
                raise Error("invalid .oq debug path") from exc
            if raw[:1] not in (b"R", b"S") or not name or "\0" in name or Path(name).is_absolute():
                raise Error("invalid .oq debug path")
            debug_file = str(ROOT/name) if raw[:1] == b"S" else name
            core = _seal(data[:path] + bytes(_PATH_SIZE) + data[path+_PATH_SIZE:], pos)
        identity = digest(core)
        return cls(index, c, debug_file, core, identity if not raw else digest(data), identity, size, len(raw))


def link_digest(data):
    """Also accept unextended ABI v1 members of existing archives."""
    return Object.parse(data).link_digest if _MAGIC in data else digest(data)


def _indexed_object(path):
    """Older ABI modules have no indexed defaults and retain their LLQ 1 interface."""
    data = Path(path).read_bytes()
    if _MAGIC not in data:
        return None
    try:
        return Object.parse(data)
    except Error as exc:
        raise Error(f"{path}: {exc}") from exc


def dialect(path):
    """Read the source language for front-end option checks."""
    obj = _indexed_object(path)
    return obj.index["dialect"] if obj else "llq1"


@dataclass(frozen=True)
class Selection:
    dialect: str
    file: str
    owner: Path
    entry: dict | None = None

    @property
    def output_name(self):
        """Preserve the input stem and its language when deriving stage paths."""
        return self.owner.with_suffix(".llc") if self.dialect.startswith("llc") else self.owner


def _select(direct, expression, imported=()):
    """Shared by the actual link and the data-only -### preview.
    Each pair gives the command-line input and its source index."""
    from .diagnostics import Diagnostic, LocatedError
    if expression is not None:
        if not expression.strip():
            raise Error("--entry requires a nonempty Lean expression")
        dialects = {index["dialect"] for _, index in direct} - {"lean"}
        if not dialects:
            # A plain Lean facade can re-export a compiled control library.
            dialects = {index["dialect"] for index in imported} - {"lean"}
        dialect = next((mode for mode in ("llq2", "llc2", "llq1", "llc1") if mode in dialects), "llq1")
        # An expression spanning several inputs belongs to no single module.
        owner = direct[0][0] if len(direct) == 1 else Path("a")
        return Selection(dialect, "--entry", owner)
    candidates = []
    for path, index in direct:
        for entry in index["entries"]:
            selected = Selection(index["dialect"], index["source"], path, entry)
            candidates.append((".".join(index["module"]), selected))
    if not candidates:
        names = ", ".join(".".join(index["module"]) for _, index in direct)
        raise Error(f"missing #run or #circuit in explicit inputs {names}. "
                    "An entryless .oq input requires --entry EXPR")
    if len(candidates) != 1:
        names = ", ".join(f"{mod} ({sel.entry['kind']})" for mod, sel in candidates)
        points = [dict(file=sel.file, **sel.entry["range"]) for _, sel in candidates]
        raise LocatedError(Diagnostic(f"multiple entry points in explicit inputs: {names}",
                                      "llvqm.entry", points=points,
                                      hint="Select one with --entry EXPR or supply dependencies via -I or -L/-l."))
    return candidates[0][1]


def choose(inputs, expression, report, session):
    """Only explicitly named translation units offer defaults. The resolved
    import graph can be much larger, particularly for bundled libraries."""
    from .abi import check_dialect
    objects = report["objects"]
    check_dialect(None, objects)
    indices = {".".join(f"«{part}»" for part in item["index"]["module"]): item["index"]
               for item in objects if "index" in item}
    direct = []
    for name, path in inputs:
        if name not in indices:
            direct.append((Path(path), dict(module=[name], dialect="llq1", entries=[])))
            continue
        index = indices[name]
        key = tuple(index["module"])
        owner = Path(session.sources.get(key, path))
        source = session.sources.get(key) or session.debug_files.get(source_id(key)) or index["source"]
        direct.append((owner, dict(index, source=source)))
    return _select(direct, expression, indices.values())


def preview_owners(files, expression):
    """Read only explicitly supplied object files. A source's defaults are
    unknown until elaboration, so show conditional outputs for those inputs."""
    direct, unknown = [], []
    for path in files:
        obj = _indexed_object(path) if path.suffix == ".oq" and path.is_file() else None
        if obj:
            direct.append((path, obj.index))
        else:
            unknown.append(path)
            mode = {".llc": "llc1", ".lean": "lean"}.get(path.suffix, "llq1")
            direct.append((path, dict(dialect=mode, entries=[])))
    if not expression and unknown and not any(index["entries"] for _, index in direct):
        return unknown
    return [_select(direct, expression).output_name]
