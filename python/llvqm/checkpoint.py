"""Versioned data-only serialization for one portable interpreter shot."""
import base64
import math
import os
from pathlib import Path
import struct
import tempfile

from .artifacts import strict_json
from .core import Error, digest

FORMAT = "llvqm.checkpoint/1"
ENCODING = "complex128-le-wire0-lsb"
MAX_BYTES = 64 << 20
MAX_QUBITS = 20
PAIR = struct.Struct("<QQ")


def _keys(obj, names):
    if type(obj) is not dict or obj.keys() != set(names.split()):
        raise Error(f"invalid checkpoint fields, expected {names}")


def _nat(n):
    if type(n) is not int or not 0 <= n < 2**64:
        raise Error("expected a nonnegative 64-bit checkpoint counter")


def _validate(data, limit):
    fields = "format program inputs bindings row cursor encoding state"
    if "specialization" in data:
        fields += " specialization"
    _keys(data, fields)
    if data["format"] != FORMAT or data["encoding"] != ENCODING:
        raise Error("incompatible checkpoint version or numeric encoding")
    if type(data["program"]) is not str or type(data["inputs"]) is not dict:
        raise Error("invalid checkpoint program or inputs")
    for pairs in (data["bindings"], data.get("specialization", [])):
        if not isinstance(pairs, list) or any(
                type(pair) is not list or len(pair) != 2 or not all(type(x) is str for x in pair)
                for pair in pairs):
            raise Error("invalid checkpoint bindings")
    if data.get("specialization") and data["bindings"]:
        raise Error("checkpoint bindings cannot be both specialized and live")
    c = data["cursor"]
    _keys(c, "block instruction steps draws qubits frame")
    for k in ("block", "instruction", "steps", "draws"):
        _nat(c[k])
    if c["steps"] < max(c["draws"], c["instruction"]):
        raise Error("inconsistent checkpoint counters")
    if type(c["frame"]) is not dict or len(c["frame"]) > 1000000:
        raise Error("invalid checkpoint frame")
    for x in c["frame"].values():
        if type(x) is not bool and not (type(x) is str and 0 < len(x) <= 100000
                                        and x.isascii() and x.isdecimal()):
            raise Error("invalid checkpoint frame value")
    row = data["row"]
    _keys(row, "shot seed samples")
    _nat(row["shot"])
    _nat(row["seed"])
    samples = row["samples"]
    if samples is not None and (type(samples) is not list or c["draws"] > len(samples) or any(
            type(x) not in (int, float) or not 0 <= x < 1 for x in samples)):
        raise Error("invalid checkpoint replay row")
    n = c["qubits"]
    if n is None:
        if data["state"] is not None or c["draws"]:
            raise Error("unexpected state for a classical checkpoint")
        return b""
    _nat(n)
    if n > min(limit, MAX_QUBITS):
        raise Error("checkpoint exceeds qubit limit")
    encoded = data["state"]
    size = (1 << n) * PAIR.size
    if type(encoded) is not str or len(encoded) != ((size+2)//3)*4:
        raise Error("checkpoint state dimension mismatch")
    try:
        raw = base64.b64decode(encoded, validate=True)
    except ValueError as exc:
        raise Error("invalid checkpoint state encoding") from exc
    if len(raw) != size or base64.b64encode(raw).decode("ascii") != encoded:
        raise Error("noncanonical checkpoint state")
    norm = sum(a*a + b*b for a, b in struct.iter_unpack("<dd", raw))
    if not math.isfinite(norm) or abs(norm-1) >= 1e-7:
        raise Error("invalid checkpoint state norm")
    return raw


def save(path, program, cfg, get, *, specialization=()):
    """Collect all chunks from one paused session before publishing."""
    from .control import _compact
    c = get("checkpoint")["cursor"]
    raw = bytearray()
    n = c["qubits"]
    if n is not None:
        if n > MAX_QUBITS:
            raise Error("checkpoint exceeds qubit limit")
        for i in range(0, 1 << n, 4096):
            for re, im in get(f"words {i}")["words"]:
                raw.extend(PAIR.pack(re, im))
    data = dict(format=FORMAT, encoding=ENCODING, program=program, inputs=cfg["inputs"],
                bindings=[list(pair) for pair in cfg["bindings"]], row=cfg["row"], cursor=c,
                state=None if n is None else base64.b64encode(raw).decode("ascii"))
    if specialization:
        data["specialization"] = [list(pair) for pair in specialization]
    _validate(data, cfg["maxQubits"])
    payload = (_compact(dict(data, checksum=digest(data))) + "\n").encode()
    if len(payload) > MAX_BYTES:
        raise Error("checkpoint exceeds 64 MiB")
    path = Path(path)
    tmp = None
    try:
        with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
            tmp = Path(f.name)
            f.write(payload)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, path)
    finally:
        if tmp is not None:
            tmp.unlink(missing_ok=True)


def load(path, max_qubits):
    with Path(path).open("rb") as f:
        payload = f.read(MAX_BYTES+1)
    if len(payload) > MAX_BYTES:
        raise Error("checkpoint exceeds 64 MiB")
    data = strict_json(payload)
    if type(data) is not dict or data.pop("checksum", None) != digest(data):
        raise Error("invalid checkpoint checksum")
    raw = _validate(data, max_qubits)
    return data, raw


def chunks(raw):
    from .control import _compact
    size = PAIR.size*4096
    for i in range(0, len(raw), size):
        yield _compact(list(PAIR.iter_unpack(raw[i:i+size])))
