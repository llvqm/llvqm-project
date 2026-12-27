"""Small read-only index in the executable's loadable data, independent of symbols.

Never execute the file to inspect it. In particular the index is part of the
link, so creating it does not invalidate a Mach-O code signature.
"""
from dataclasses import dataclass
import hashlib
import json
import mmap
import os
from pathlib import Path
import platform
import re
import struct
import sys

from .artifacts import strict_json
from .core import Error, ROOT, VERSION
from .metrics import static_size

SCHEMA = "llvqm.executable/1"
_MAGIC = b"\0\xffLLVQM.exe/1\r\n\x1a\n"
_HEADER = struct.Struct("<I32s")


def _cpu():
    return {"aarch64": "arm64", "AMD64": "x86_64"}.get(platform.machine(), platform.machine())


@dataclass(frozen=True)
class Target:
    os: str
    cpu: str
    minimum: str | None
    sdk: Path | None = None

    @classmethod
    def select(cls, cpu=None, minimum=None, sdk=None):
        if sys.platform == "darwin":
            minimum = minimum or os.environ.get("MACOSX_DEPLOYMENT_TARGET") or ".".join(
                platform.mac_ver()[0].split(".")[:2])
            if not re.fullmatch(r"[1-9][0-9]?\.(?:0|[1-9][0-9]?)", minimum):
                raise Error("expected -mmacosx-version-min=MAJOR.MINOR")
            if cpu and cpu not in ("arm64", "x86_64"):
                raise Error("expected -arch arm64 or -arch x86_64")
            return cls("macos", cpu or _cpu(), minimum, sdk)
        if minimum or sdk or cpu and cpu != _cpu():
            raise Error("selecting a different CPU, macOS version or target Lean SDK requires macOS")
        return cls(sys.platform, _cpu(), None)

    @property
    def native(self):
        return self.cpu == _cpu()

    @property
    def clang_flags(self):
        if self.os == "macos":
            return ["-arch", self.cpu, f"-mmacosx-version-min={self.minimum}"]
        return []


def selected_name(selection, expression):
    if selection.entry:
        return selection.entry["target"] or selection.entry["symbol"]
    # A specialization can be arbitrary Lean code and even contain paths.
    # Retain just a simple callee name and identify the rest by digest.
    name = re.match(r"[\w'.]+(?=\s|$)", expression.strip())
    if name and name.end() == len(expression.strip()):
        return name[0]
    return (name[0] if name else "entry") + "@" + hashlib.sha256(expression.encode()).hexdigest()[:16]


def index(target, ir, entry, level, tune, hosts=(), *, options=None, lto=False, host_lto=False):
    from .abi import SCHEMA as ABI
    v1 = ir["format"] == "llvqm.ir/1"
    abi = dict(schema=ABI, llvqm=VERSION, runtime="qir/1" if v1 else "control/2")
    if not v1:
        abi["lean"] = (ROOT/"lean-toolchain").read_text().strip()
    settings = dict(level=f"-O{level}", tune=tune, lto=lto, hostLto=host_lto)
    if options and options.passes is not None:
        settings.update(level=None, passes=list(options.passes))
    if options and options.overrides:
        settings["overrides"] = dict(options.overrides)
    return dict(schema=SCHEMA, target=dict(os=target.os, cpu=target.cpu, minimum=target.minimum),
                abi=abi, entry=entry, hosts=list(hosts), optimization=settings,
                staticInstructions=static_size(ir))


def encode(doc):
    return json.dumps(doc, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()


def declaration(doc):
    data = encode(doc)
    header = _HEADER.pack(len(data), hashlib.sha256(data).digest())
    blob = _MAGIC + header + data
    # Integer initializers cannot introduce C tokens from a Lean name.
    rows = [",".join(map(str, blob[i:i+32])) for i in range(0, len(blob), 32)]
    return """\n#if defined(__APPLE__)
__attribute__((used, section("__TEXT,__llvqm")))
#else
__attribute__((used, retain, section(".llvqm")))
#endif
static const unsigned char llvqm_executable_index[] = {
""" + ",\n".join(rows) + "\n};\n"


def _macho(data):
    cpu, _, kind, n, size = struct.unpack_from("<5I", data, 4)
    if kind != 2 or size > len(data)-32:
        raise Error("invalid Mach-O executable")
    pos, version, sections = 32, None, []
    for _ in range(n):
        if pos+8 > 32+size:
            raise Error("truncated Mach-O load commands")
        cmd, length = struct.unpack_from("<II", data, pos)
        if length < 8 or pos+length > 32+size:
            raise Error("invalid Mach-O load command size")
        if cmd == 0x32 and length >= 24:  # LC_BUILD_VERSION
            system, version = struct.unpack_from("<II", data, pos+8)
            if system != 1:
                raise Error("expected a macOS target")
        elif cmd == 0x24 and length >= 16:  # LC_VERSION_MIN_MACOSX
            version, = struct.unpack_from("<I", data, pos+8)
        elif cmd == 0x19 and length >= 72:  # LC_SEGMENT_64
            count, = struct.unpack_from("<I", data, pos+64)
            if 72+80*count > length:
                raise Error("invalid Mach-O section count")
            for i in range(count):
                row = pos+72+80*i
                if data[row:row+8] == b"__llvqm\0" and data[row+16:row+23] == b"__TEXT\0":
                    extent, offset = struct.unpack_from("<QI", data, row+40)
                    sections.append((offset, extent))
        pos += length
    if version is None:
        raise Error("missing Mach-O deployment target")
    target = dict(os="macos", cpu={0x100000C: "arm64", 0x1000007: "x86_64"}.get(cpu),
                  minimum=f"{version >> 16}.{(version >> 8) & 255}")
    return target, sections


def _elf(data):
    kind, machine = struct.unpack_from("<HH", data, 16)
    table, = struct.unpack_from("<Q", data, 40)
    stride, count, strings = struct.unpack_from("<HHH", data, 58)
    if (kind not in (2, 3) or stride < 64 or not 0 < strings < count
            or table+stride*count > len(data)):
        raise Error("invalid ELF executable or section table")
    names, size = struct.unpack_from("<QQ", data, table+stride*strings+24)
    if names+size > len(data):
        raise Error("truncated ELF section names")
    sections = []
    for i in range(count):
        row = table+stride*i
        name, typ, flags = struct.unpack_from("<IIQ", data, row)
        if name+7 <= size and data[names+name:names+name+7] == b".llvqm\0":
            if typ != 1 or not flags & 2 or flags & 1:  # SHT_PROGBITS, SHF_ALLOC, !SHF_WRITE
                raise Error("expected a read-only ELF index")
            sections.append(struct.unpack_from("<QQ", data, row+24))
    return dict(os="linux", cpu={62: "x86_64", 183: "arm64"}.get(machine), minimum=None), sections


def _section(data):
    # User code may contain any bytes, even another copy of the magic.
    # Locate the named section without scanning a linked Lean runtime.
    if data[:4] == b"\xcf\xfa\xed\xfe" and len(data) >= 32:
        target, sections = _macho(data)
    elif data[:6] == b"\x7fELF\x02\x01" and len(data) >= 64:
        target, sections = _elf(data)
    else:
        raise Error("expected a Mach-O or ELF executable")
    if len(sections) != 1:
        raise Error("missing or duplicate LLVQM executable index section")
    start, size = sections[0]
    if (start+size > len(data) or size < len(_MAGIC)+_HEADER.size
            or data[start:start+len(_MAGIC)] != _MAGIC):
        raise Error("invalid or truncated LLVQM executable index")
    return target, start+len(_MAGIC), start+size


def _validate(doc, target):
    from .optimization import LEVELS
    def name(s):
        return isinstance(s, str) and bool(s)

    if (not isinstance(doc, dict) or doc.get("schema") != SCHEMA or not name(doc.get("entry"))
            or type(doc.get("staticInstructions")) is not int or doc["staticInstructions"] < 1
            or not isinstance(doc.get("hosts"), list) or not isinstance(doc.get("abi"), dict)
            or not isinstance(doc.get("optimization"), dict)):
        raise Error("invalid LLVQM executable index")
    if not target["cpu"] or target != doc.get("target"):
        raise Error(f"executable target mismatch: {target}, expected {doc.get('target')}")
    abi, settings = doc["abi"], doc["optimization"]
    if (not name(abi.get("schema")) or not name(abi.get("llvqm")) or abi.get("runtime") not in ("qir/1", "control/2")
            or (abi["runtime"] == "control/2" and not name(abi.get("lean")))
            or (abi["runtime"] == "qir/1" and doc["hosts"])):
        raise Error("invalid executable ABI")
    flags = settings.get("overrides", {})
    if (not name(settings.get("tune")) or any(type(settings.get(k)) is not bool for k in ("lto", "hostLto"))
            or not isinstance(flags, dict) or not all(name(k) and type(v) is bool for k, v in flags.items())):
        raise Error("invalid executable optimization settings")
    if settings.get("level") is None:
        passes = settings.get("passes")
        if not isinstance(passes, list) or not all(map(name, passes)) or flags:
            raise Error("invalid executable pass list")
    elif settings["level"] not in [f"-O{level}" for level in LEVELS] or "passes" in settings:
        raise Error("invalid executable optimization level")
    seen = set()
    for host in doc["hosts"]:
        if (not isinstance(host, dict) or not name(host.get("name")) or not name(host.get("out"))
                or host["out"] in seen or not isinstance(host.get("module"), list)
                or not host["module"] or not all(map(name, host["module"]))):
            raise Error("invalid executable host reference")
        seen.add(host["out"])


def read_index(path):
    """Read the retained bytes with no SDK, application, or child process."""
    path = Path(path)
    if not path.is_file() or not path.stat().st_size:
        raise Error(f"missing or empty executable: {path}")
    with path.open("rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as data:
        target, pos, end = _section(data)
        n, digest = _HEADER.unpack_from(data, pos)
        pos += _HEADER.size
        if n != end-pos or hashlib.sha256(data[pos:end]).digest() != digest:
            raise Error("LLVQM executable index checksum mismatch")
        doc = strict_json(data[pos:end])
    _validate(doc, target)
    return doc


def verify(path, expected):
    if read_index(path) != expected:
        raise Error("linked executable index disagrees with the selected program")
