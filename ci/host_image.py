"""Check LLVQM's thin Mach-O and dynamically linked ELF outputs without loading them.

Only loader metadata contributes to the compatibility record. Byte comparisons
include the entire file and identify metadata by its extent in both images.
"""
from contextlib import contextmanager
import mmap
from pathlib import Path
import re
import struct


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def _string(data, start, end):
    _require(0 <= start < end <= len(data), "invalid image string offset")
    stop = data.find(b"\0", start, end)
    _require(stop > start, "empty or unterminated image string")
    return data[start:stop].decode("utf-8")


def _macho(data):
    cpu, _, kind, count, size = struct.unpack_from("<5I", data, 4)
    cpu = {0x100000C: "arm64", 0x1000007: "x86_64"}.get(cpu)
    pos, end = 32, 32 + size
    _require(cpu and kind == 2 and end <= len(data), "expected a 64-bit Mach-O executable")
    shared, spans = [], {}
    minimum = loader = None
    for _ in range(count):
        cmd, length = struct.unpack_from("<II", data, pos)
        stop = pos + length
        _require(8 <= length and length % 8 == 0 and stop <= end, "invalid Mach-O load command")
        if cmd == 0x32:  # LC_BUILD_VERSION
            platform, version = struct.unpack_from("<II", data, pos+8)
            _require(length >= 24 and minimum is None and platform == 1 and version, "expected macOS")
            minimum = f"{version >> 16}.{(version >> 8) & 255}"
            if version & 255:
                minimum += f".{version & 255}"
        elif cmd == 0xE:  # LC_LOAD_DYLINKER
            offset, = struct.unpack_from("<I", data, pos+8)
            _require(loader is None and offset >= 12, "invalid Mach-O interpreter")
            loader = _string(data, pos + offset, stop)
        elif cmd in (0xC, 0x80000018, 0x8000001F, 0x20, 0x80000023):  # dylib commands
            offset, = struct.unpack_from("<I", data, pos+8)
            _require(offset >= 24, "invalid Mach-O library name")
            name = _string(data, pos + offset, stop)
            _require(name.startswith(("/usr/lib/", "/System/Library/")) and ".." not in name.split("/"),
                     f"non-system Mach-O dependency: {name}")
            shared.append(name)
        elif cmd == 0x1B:  # LC_UUID
            _require(length == 24 and "LC_UUID" not in spans, "invalid Mach-O UUID")
            spans["LC_UUID"] = pos + 8, stop
        elif cmd == 0x1D:  # LC_CODE_SIGNATURE
            offset, size = struct.unpack_from("<II", data, pos+8)
            _require(length == 16 and end <= offset < offset + size <= len(data),
                     "invalid Mach-O signature extent")
            spans["LC_CODE_SIGNATURE"] = offset, offset + size
        elif cmd == 0x27:
            raise ValueError("unexpected LC_DYLD_ENVIRONMENT in standalone program")
        pos = stop
    _require(pos == end and minimum and loader == "/usr/lib/dyld" and shared,
             "missing or invalid macOS target, interpreter or dependencies")
    return dict(os="macos", cpu=cpu, minimum=minimum, shared=sorted(shared),
                interpreter=loader, glibc=None), spans


_LOADERS = {"x86_64": "/lib64/ld-linux-x86-64.so.2", "arm64": "/lib/ld-linux-aarch64.so.1"}
_SYSTEM = {"libc.so.6", "libm.so.6", "libgcc_s.so.1", "libstdc++.so.6", "libdl.so.2",
           "librt.so.1", "libpthread.so.0", "libatomic.so.1", "libresolv.so.2"}


def _notes(data, pos, end, spans):
    while pos + 12 <= end:
        namesz, descsz, kind = struct.unpack_from("<III", data, pos)
        name = pos + 12
        desc = name + ((namesz + 3) & ~3)
        _require(desc + descsz <= end, "truncated ELF note")
        if kind == 3 and namesz == 4 and data[name:desc] == b"GNU\0" and descsz:
            spans["NT_GNU_BUILD_ID"] = desc, desc + descsz
        pos = desc + ((descsz + 3) & ~3)


def _elf(data):
    kind, machine, _, entry, table = struct.unpack_from("<HHIQQ", data, 16)
    cpu = {62: "x86_64", 183: "arm64"}.get(machine)
    stride, count = struct.unpack_from("<HH", data, 54)
    _require(cpu and kind in (2, 3) and entry and stride == 56 and table+stride*count <= len(data),
             "invalid Linux ELF executable")
    loads, spans = {}, {}
    interpreter = dynamic = None
    for i in range(count):
        tag, _, offset, address, _, size = struct.unpack_from("<IIQQQQ", data, table+i*stride)
        end = offset + size
        _require(end <= len(data), "truncated ELF segment")
        if tag == 1:  # PT_LOAD
            loads[address] = offset, size
        elif tag == 2:  # PT_DYNAMIC
            _require(dynamic is None and size % 16 == 0, "invalid ELF dynamic table")
            dynamic = range(offset, end, 16)
        elif tag == 3:  # PT_INTERP
            _require(interpreter is None, "duplicate ELF interpreter")
            interpreter = _string(data, offset, end)
        elif tag == 4:  # PT_NOTE
            _notes(data, offset, end, spans)
    _require(interpreter == _LOADERS[cpu] and dynamic, f"unexpected Linux interpreter: {interpreter}")

    def position(address, size):
        for start, (offset, length) in loads.items():
            if start <= address and address+size <= start+length:
                return offset + address - start
        raise ValueError("ELF dynamic address outside loadable segments")

    # DT_STRTAB and DT_VERNEED hold virtual addresses. Use file-backed PT_LOAD
    # ranges, so no section table or installed copy of the libraries is needed.
    entries, needed = {}, []
    for pos in dynamic:
        tag, value = struct.unpack_from("<QQ", data, pos)
        if not tag:
            break
        if tag == 1:
            needed.append(value)
        elif tag in (5, 10, 0x6FFFFFFE, 0x6FFFFFFF):
            _require(tag not in entries, "duplicate ELF dynamic table entry")
            entries[tag] = value
        elif tag in (0x6FFFFEFB, 0x6FFFFEFC, 0x7FFFFFFD, 0x7FFFFFFF):
            raise ValueError("unexpected additional ELF loader dependency")
    else:
        raise ValueError("unterminated ELF dynamic table")
    _require(len(entries) == 4 and needed, "missing ELF dependencies or version requirements")
    strings = position(entries[5], entries[10])

    def string(offset):
        return _string(data, strings + offset, strings + entries[10])

    shared = sorted(map(string, needed))
    extra = set(shared) - _SYSTEM - {Path(interpreter).name}
    _require(not extra, f"non-system ELF dependencies: {sorted(extra)}")
    # Compare numeric components. A string comparison would rank 2.9 above 2.34.
    versions = []
    address = entries[0x6FFFFFFE]
    for i in range(entries[0x6FFFFFFF]):
        version, n, _, aux, step = struct.unpack_from("<HHIII", data, position(address, 16))
        _require(version == 1 and n and aux >= 16, "invalid ELF version requirement")
        _require(step >= 16 or i+1 == entries[0x6FFFFFFF], "truncated ELF version requirements")
        item = address + aux
        for j in range(n):
            name, delta = struct.unpack_from("<II", data, position(item, 16)+8)
            _require(delta >= 16 or j+1 == n, "truncated ELF auxiliary versions")
            match = re.fullmatch(r"GLIBC_(\d+(?:\.\d+)+)", string(name))
            if match:
                versions.append(tuple(map(int, match[1].split("."))))
            item += delta
        address += step
    _require(versions, "missing versioned glibc requirements")
    return dict(os="linux", cpu=cpu, minimum=None, shared=shared, interpreter=interpreter,
                glibc=".".join(map(str, max(versions)))), spans


def _parse(data):
    try:
        if data[:4] == b"\xcf\xfa\xed\xfe":
            return _macho(data)
        if data[:7] == b"\x7fELF\x02\x01\x01":
            return _elf(data)
    except struct.error as exc:
        raise ValueError("truncated native image metadata") from exc
    raise ValueError("expected thin Mach-O or little-endian ELF64")


@contextmanager
def _open(path):
    with Path(path).open("rb") as f:
        with mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as data:
            yield data


def inspect(path):
    """Return the target and declared runtime requirements, independently of the LLVQM index."""
    with _open(path) as data:
        return _parse(data)[0]


def _delta(a, b, start, stop, kind):
    """Compare offsets within one region using bounded memory for large Lean images."""
    first = last = None
    count = 0
    for pos in range(start, stop, 65536):
        end = min(pos + 65536, stop)
        x, y = a[pos:end], b[pos:end]
        if x != y:
            for i, (u, v) in enumerate(zip(x, y, strict=True), pos):
                if u != v:
                    if first is None:
                        first = i
                    last = i
                    count += 1
    if count:
        yield dict(kind=kind, firstOffset=first, lastOffset=last, changedBytes=count)


def compare(left, right):
    """Account for all differing offsets. Metadata labels identify locations, not causes."""
    with _open(left) as a, _open(right) as b:
        sa, sb = _parse(a)[1], _parse(b)[1]
        # Label only spans confirmed at the same positions in both files.
        spans = sorted((p, q, key) for key, (p, q) in sa.items() if sb.get(key) == (p, q))
        common, total = sorted([len(a), len(b)])
        pos, regions = 0, []
        for start, stop, key in spans:
            _require(start >= pos, "overlapping image metadata")
            regions.extend(_delta(a, b, pos, start, "unattributed"))
            regions.extend(_delta(a, b, start, stop, key))
            pos = stop
        regions.extend(_delta(a, b, pos, common, "unattributed"))
        if total > common:
            regions.append(dict(kind="left-only" if len(a) > len(b) else "right-only",
                                firstOffset=common, lastOffset=total-1, changedBytes=total-common))
        return dict(identical=not regions, leftBytes=len(a), rightBytes=len(b),
                    changedBytes=sum(r["changedBytes"] for r in regions), regions=regions)
