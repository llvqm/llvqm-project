"""Stage, independently decode and publish exactly the bytes that passed.

All paths returned by a candidate remain private until publish(). The checked
representation is derived from the target program, never from writer output.
"""
from __future__ import annotations

import copy
import hashlib
import json
import math
import os
import re
import secrets
import sys
import tempfile
from dataclasses import dataclass
from decimal import Decimal, ROUND_CEILING, localcontext
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from typing import Callable

from .core import Error, digest
from .profiles import UnknownCapability

_TERM = re.compile(r"(-?)(?:(\d+)(\*pi)?|(pi))(?:/([1-9]\d*))?")


class AngleLimit(UnknownCapability):
    """The exact coefficient exceeds the reader's bounded decimal conversion."""


def coefficients(text):
    """Read the exact, closed angle grammar emitted by the Lean kernel."""
    r = k = Fraction(0)
    for term in text.split("+"):
        match = _TERM.fullmatch(term)
        if not match:
            raise Error(f"expected a closed rational target angle, found {text!r}")
        sign, number, multiple, pi, den = match.groups()
        limit = min(4096, sys.get_int_max_str_digits() or 4096)
        if max(len(number or ""), len(den or "")) > limit:
            raise AngleLimit(f"exact circuit angle exceeds the reader limit of {limit} digits per integer")
        coefficient = Fraction(int(sign + (number or "1")), int(den or "1"))
        if pi or multiple:
            k += coefficient
        else:
            r += coefficient
    return r, k


@lru_cache(maxsize=8)
def _pi_bounds(bits):
    """Enclose π by Machin's formula using directed integer rounding."""
    scale = 1 << bits

    def arctan(base):
        power = base
        low = high = 0
        n = 0
        while True:
            quotient, remainder = divmod(scale, (2*n+1)*power)
            upper = quotient + bool(remainder)
            if n % 2:
                low -= upper
                high -= quotient
            else:
                low += quotient
                high += upper
            if not quotient:
                # The entire alternating tail lies between zero and this term.
                return low, high
            power *= base*base
            n += 1

    a, b = arctan(5)
    c, d = arctan(239)
    return Fraction(16*a-4*d, scale), Fraction(16*b-4*c, scale)


def _upper_text(error):
    with localcontext() as ctx:
        ctx.prec = 12
        ctx.rounding = ROUND_CEILING
        return str(Decimal(error.numerator) / Decimal(error.denominator))


def quantize(text, unit, *, precision="binary64", periodic=False):
    """Round only if the whole enclosure has the same finite representation."""
    if precision != "binary64" or unit not in ("radian", "turn"):
        raise UnknownCapability("unknown external angle precision or unit")
    if periodic and unit != "turn":
        raise Error("one-turn reduction requires a periodic native axis")
    r, k = coefficients(text)
    for bits in (128, 256, 512, 1024, 2048, 4096, 8192):
        a, b = _pi_bounds(bits)
        if unit == "radian":
            lo, hi = sorted((r + k*a, r + k*b))
        else:
            lo, hi = sorted((r/(2*a) + k/2, r/(2*b) + k/2))
        if periodic:
            if math.floor(lo) != math.floor(hi):
                continue
            lo, hi = lo % 1, hi % 1
        try:
            x, y = float(lo), float(hi)
        except OverflowError:
            continue
        if not math.isfinite(x) or x.hex() != y.hex():
            continue
        value = Fraction.from_float(x)
        bound = max(abs(value-lo), abs(value-hi))
        return x, dict(exactRadians=text, value=x, unit=unit, precision=precision,
                       periodic=periodic, absoluteErrorUpperBound=_upper_text(bound))
    raise UnknownCapability(f"cannot establish {precision} rounding in {unit} for {text!r}")


def radians(text):
    return quantize(text, "radian")[0]


class Rounding:
    def __init__(self):
        self.entries = []

    def __call__(self, text, unit, *, precision="binary64", periodic=False):
        x, report = quantize(text, unit, precision=precision, periodic=periodic)
        self.entries.append(report)
        return x


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def strict_json(data):
    def keys(items):
        result = {}
        for key, value in items:
            if key in result:
                raise Error(f"duplicate JSON field {key!r}")
            result[key] = value
        return result

    def reject(number):
        raise Error(f"nonfinite JSON number {number}")

    try:
        doc = json.loads(data.decode("utf-8"), object_pairs_hook=keys, parse_constant=reject)
        json.dumps(doc, allow_nan=False)
        return doc
    except (ValueError, UnicodeError, RecursionError) as exc:
        raise Error(f"invalid JSON artifact: {exc}") from exc


def compare(expected, observed, path="$"):
    """Strict structure and scalar types, with an exact path to the first change."""
    if type(expected) is not type(observed):
        raise Error(f"readback type mismatch at {path}")
    if isinstance(expected, dict):
        if observed.keys() != expected.keys():
            raise Error(f"readback fields differ at {path}: {sorted(observed.keys() ^ expected.keys())}")
        for key in expected:
            compare(expected[key], observed[key], f"{path}.{key}")
    elif isinstance(expected, list):
        if len(expected) != len(observed):
            raise Error(f"readback length mismatch at {path}")
        for i, (a, b) in enumerate(zip(expected, observed, strict=True)):
            compare(a, b, f"{path}[{i}]")
    elif isinstance(expected, float):
        if not math.isfinite(expected) or expected.hex() != observed.hex():
            raise Error(f"readback number mismatch at {path}: {expected!r} vs {observed!r}")
    elif expected != observed:
        raise Error(f"readback mismatch at {path}: {expected!r} vs {observed!r}")


@dataclass(frozen=True)
class Codec:
    device: str
    suffix: str
    write: Callable
    expected: Callable
    read: Callable
    check: Callable
    readout: Callable | None = None
    exact: Callable | None = None
    tools: Callable | None = None


@dataclass(frozen=True)
class Verified:
    path: Path
    device: str
    revision: str
    targetHash: str
    readbackHash: str
    sha256: str
    size: int
    rounding: tuple
    checks: dict
    readout: dict | None
    tools: dict | None = None

    def report(self):
        data = {key: copy.deepcopy(value) for key, value in vars(self).items() if key != "path"}
        data["rounding"] = list(data["rounding"])
        if self.tools is None:
            del data["tools"]
        return data


def verify(program, codec, data):
    if program.get("device") != codec.device or not program.get("revision"):
        raise UnknownCapability("missing or mismatched target identity")
    rounding = Rounding()
    expected = codec.expected(copy.deepcopy(program), rounding)
    actual = codec.read(data)
    compare(expected, actual)
    if codec.exact:
        codec.exact(program, data, actual)
    checks = codec.check(data, copy.deepcopy(actual))
    if not isinstance(checks, dict) or not checks:
        raise UnknownCapability("missing device checks")
    for key, result in checks.items():
        if result == "violation":
            raise Error(f"{key} constraint violation")
        if result != "checked":
            raise UnknownCapability(f"{key} unverified")
    readout = codec.readout(copy.deepcopy(program)) if codec.readout else None
    if codec.readout and (not isinstance(readout, dict) or not readout):
        raise UnknownCapability("missing readout projection")
    result = dict(readout=readout, device=codec.device, revision=program["revision"], targetHash=digest(program),
                readbackHash=digest(actual), sha256=sha256(data), size=len(data),
                rounding=tuple(rounding.entries), checks={**checks, "readback": "checked"})
    if codec.tools:
        result["tools"] = codec.tools()
    return result


def _receipt_tools(device, recorded, current):
    # A native H2 receipt binds the Lean reader and the rules it implements.
    # Rechecking here still runs the pinned Python validator. Match its
    # profile, and every LLVM tool, before accepting that receipt format.
    if device == "h2" and isinstance(recorded, dict) and "llvqm-h2-readback" in recorded:
        current = dict(current)
        current["quantinuum-qircheck-profile"] = current.pop("quantinuum-qircheck")
        current["llvqm-h2-readback"] = "1"
    return current


def recheck(program, codec, path, receipt):
    """Validate an existing file against its receipt and the intended target."""
    path = Path(path)
    if path.is_symlink() or not path.is_file() or path.name != receipt.get("file"):
        raise Error("missing or unexpected artifact path")
    data = path.read_bytes()
    if sha256(data) != receipt.get("sha256") or digest(program) != receipt.get("targetHash"):
        raise Error("stale artifact or target representation")
    if codec.tools:
        # Check before decoding bitcode with a potentially incompatible LLVM.
        recorded = receipt.get("tools")
        current = _receipt_tools(codec.device, recorded, codec.tools())
        if (not isinstance(recorded, dict) or recorded.keys() != current.keys()
                or not all(isinstance(v, str) and v for v in recorded.values())):
            raise Error("invalid tool versions in artifact receipt")
        for tool, version in current.items():
            if version != recorded[tool]:
                raise UnknownCapability(
                    f"{tool} version differs: recorded {recorded[tool]}, installed {version}")
    result = verify(program, codec, data)
    if codec.tools:
        result["tools"] = _receipt_tools(codec.device, recorded, result["tools"])
    result["rounding"] = list(result["rounding"])
    compare(result, {k: v for k, v in receipt.items() if k != "file"})
    return result


class Artifacts:
    """One private staging directory per build, on the destination filesystem."""
    def __init__(self, directory):
        self.root = Path(directory)
        self._accepted = {}
        self._tmp = None

    def __enter__(self):
        self.root.mkdir(parents=True, exist_ok=True)
        self._tmp = tempfile.TemporaryDirectory(dir=self.root, prefix=".llvqm-")
        return self

    def __exit__(self, *args):
        self._accepted.clear()
        self._tmp.cleanup()
        self._tmp = None

    def stage(self, program, codec):
        if self._tmp is None:
            raise Error("staging directory is closed")
        # The private staging directory protects partial bytes. Publication keeps
        # the normal file mode selected by the caller's umask.
        path = Path(self._tmp.name)/(secrets.token_hex(16) + codec.suffix)
        with path.open("xb") as file:
            file.write(codec.write(copy.deepcopy(program)))
            file.flush()
            os.fsync(file.fileno())
        receipt = Verified(path, **verify(program, codec, path.read_bytes()))
        self._accepted[path] = receipt, digest(receipt.report())
        return receipt

    def publish(self, receipt, filename):
        saved, signature = self._accepted.get(receipt.path, (None, None))
        if saved is not receipt:
            raise Error("stale or foreign artifact receipt")
        if digest(receipt.report()) != signature:
            raise Error("artifact receipt changed after verification")
        if not filename or Path(filename).name != filename or filename in (".", ".."):
            raise Error("expected a single artifact file name")
        if Path(filename).suffix != receipt.path.suffix:
            raise Error("artifact suffix mismatch")
        path = receipt.path
        if path.is_symlink() or not path.is_file() or sha256(path.read_bytes()) != receipt.sha256:
            raise Error("staged bytes changed after verification")
        target = self.root / filename
        os.replace(path, target)
        del self._accepted[path]
        return dict(file=filename, **receipt.report())
