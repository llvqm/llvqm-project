"""Frozen device constraints. A checked result only covers this offline subset."""
import json

from .core import ROOT, Error, digest
from .physical import _inspect

PINS = {
    "kingston": "a9a1500fd6053e406e8c08274741afc11436928e87fae52a7f2f98def02dcb25",
    "forte": "e41ffa0cfc714d5688fcaa08a049d5242c434e4d1ca3ac6381fc34907c8f142c",
    "h2": "83185380b97134c601a453ac11de8be96ce22f830bb9b9f95e10e0b60ee36247",
}
DEVICES = tuple(PINS)


class UnknownCapability(Error):
    """A requested capability cannot be established from a pinned profile."""


def profile(device):
    if device not in DEVICES:
        raise UnknownCapability(f"no pinned device profile for {device!r}")
    try:
        data = json.loads((ROOT / "profiles" / f"{device}.json").read_text())
    except (OSError, ValueError) as exc:
        raise UnknownCapability(f"{device}: missing or invalid profile") from exc
    if digest(data) != PINS[device]:
        raise UnknownCapability(f"{device}: unexpected profile identity")
    return data


def require(data):
    """Do not fill missing properties or accept overrides under a pinned revision."""
    ref = profile(data.get("device"))
    for key in ("device", "backend", "revision", "sources", "unit", "format", "qubits",
                "instructions", "branch", "forbidden_in_branch", "mid_measure", "readout",
                "coupling", "initial_zero"):
        if data.get(key) is None or digest(data[key]) != digest(ref[key]):
            raise UnknownCapability(f"{data['device']}: unknown {key}, restore the pinned profile")
    if digest(ref) != digest(data):
        raise UnknownCapability("profile revision mismatch")
    return data


def isa(data):
    """Expand the compact topology as ordered operands for the exact Lean checker."""
    require(data)
    n = data["qubits"]
    pairs = data["coupling"]
    if pairs == "all-to-all":
        pairs = [[i, j] for i in range(n) for j in range(n) if i != j]
    operands = [[[]], [[i] for i in range(n)], pairs]
    instructions = [
        dict(name=name, arity=arity, parameters=len(bounds), bounds=bounds, operands=operands[arity])
        for name, (arity, *bounds) in data["instructions"].items()
    ]
    return dict(llvqm_isa=1, name=data["revision"], qubits=n, instructions=instructions,
                forbidden_in_branch=data["forbidden_in_branch"])


def inspect(data, rows, unit):
    try:
        target = isa(data)
    except UnknownCapability as exc:
        return dict(status=3, verdict="unverified", findings=[dict(
            severity="unverified", message=str(exc))])
    if unit != data["unit"]:
        return dict(status=1, verdict="violation", findings=[dict(
            severity="violation", message=f"expected {data['unit']} angles, got {unit}")])
    return _inspect(target, rows)


def forte_bits(result, wires, qubits, encoding):
    """Decode an artifact string or a legacy decimal key. Never guess the encoding."""
    if encoding == "decimal":
        if not isinstance(result, str) or not result.isascii() or not result.isdecimal():
            raise Error("expected a decimal histogram key")
        result = format(int(result), f"0{qubits}b")[::-1]
    elif encoding != "wire-order":
        raise UnknownCapability("unknown Forte readout encoding")
    if not isinstance(result, str) or len(result) != qubits or set(result) - set("01"):
        raise Error("invalid Forte readout width or value")
    if any(type(i) is not int or not 0 <= i < qubits for i in wires):
        raise Error("invalid physical result index")
    return "".join(result[i] for i in wires)
