"""Forte native circuit input, with explicit reconstruction of implicit readout."""
from fractions import Fraction
import json
import math

from .artifacts import Codec, coefficients, compare, quantize, recheck, strict_json
from .core import Error, check as kernel_check, instruction, width
from .forte import logical_bits, terminal
from .native import require_checked
from .profiles import UnknownCapability, inspect, profile


def write(program):
    tape = terminal(program)
    circuit = []
    for pulse in tape["pulses"]:
        name, wires = pulse["name"], pulse["wires"]
        value, _ = quantize(pulse["angles"][0], "turn", periodic=name != "zz")
        if name == "zz":
            circuit.append(dict(gate=name, targets=wires, angle=value))
        else:
            circuit.append(dict(gate=name, target=wires[0], phase=value))
    doc = dict(qubits=program["flow"]["qubits"], gateset="native", circuit=circuit)
    return (json.dumps(doc, indent=2, allow_nan=False) + "\n").encode()


def expected(program, rounding):
    # Use the ordered blocks from the checked target, independent of the
    # writer and its extraction of the terminal tape.
    ir = program["flow"]
    if program["angleUnit"] != "radian":
        raise UnknownCapability("expected exact radians inside the Forte target")
    ops = []
    for block in reversed(ir["blocks"]):
        for op in block["ops"]:
            name = op["name"]
            if name in ("measure", "barrier"):
                continue
            (text,) = op["angles"]
            if name == "zz":
                r, k = coefficients(text)
                if not r and not 0 <= k/2 <= Fraction(1, 4):
                    raise Error("unsupported exact Forte ZZ angle")
            value = rounding(text, "turn", periodic=name in ("gpi", "gpi2"))
            if name == "zz" and not 0 <= value <= 0.25:
                raise Error("unsupported exact Forte ZZ angle")
            ops.append(dict(name=name, wires=op["wires"], turns=value))
    return dict(qubits=ir["qubits"], pulses=ops)


def _fields(obj, names):
    if not isinstance(obj, dict) or set(obj) != set(names):
        raise Error(f"expected only the native IonQ fields {', '.join(names)}")


def read(data):
    obj = strict_json(data)
    _fields(obj, ("qubits", "gateset", "circuit"))
    if obj["gateset"] != "native" or not isinstance(obj["circuit"], list):
        raise Error("expected a native IonQ circuit")
    n = obj["qubits"]
    if type(n) is not int or not 1 <= n <= profile("forte")["qubits"]:
        raise Error("invalid Forte qubit count")
    pulses = []
    for i, gate in enumerate(obj["circuit"]):
        name = gate.get("gate") if isinstance(gate, dict) else None
        if name in ("gpi", "gpi2"):
            _fields(gate, ("gate", "target", "phase"))
            wires, angle, maximum = [gate["target"]], gate["phase"], 1
        elif name == "zz":
            _fields(gate, ("gate", "targets", "angle"))
            wires, angle, maximum = gate["targets"], gate["angle"], 0.25
            if not isinstance(wires, list) or len(wires) != 2:
                raise Error(f"expected two ZZ targets at pulse {i}")
        else:
            raise Error(f"unknown native gate at pulse {i}")
        if (any(type(q) is not int or not 0 <= q < n for q in wires)
                or len(set(wires)) != len(wires)):
            raise Error(f"invalid Forte operand at pulse {i}")
        if (type(angle) not in (int, float) or not 0 <= angle <= maximum
                or not math.isfinite(angle)):
            raise Error(f"invalid angle in turns at pulse {i}")
        pulses.append(dict(name=name, wires=wires, turns=float(angle)))
    return dict(qubits=n, pulses=pulses)


def check(data, observed):
    rows = [dict(line=i+1, depth=0, op=instruction(op["name"], *op["wires"],
                 angles=[str(Fraction.from_float(op["turns"]))]))
            for i, op in enumerate(observed["pulses"])]
    require_checked(inspect(profile("forte"), rows, "turn"))
    return dict(native="checked", isa="checked", units="checked")


def readout(program):
    data = profile("forte")
    if data.get("readout") != "wire-order":
        raise UnknownCapability("unknown Forte result order")
    tape = terminal(program)
    if len(tape["output"]) != width(program["flow"]):
        raise Error("wrong Forte public result width")
    return dict(encoding=data["readout"], output=tape["output"],
                measurements=[dict(slot=u["slot"], wire=u["wires"][0])
                              for u in tape["measurements"]])


def exact(program, data, observed):
    """Let the Lean checker rebuild the complete text from the exact target.

    The angles only propose the numbers it should find. Lean reads them as
    exact decimals and compares every character of the file.
    """
    try:
        text = data.decode("utf-8")
    except UnicodeError as exc:
        raise Error(f"invalid IonQ text: {exc}") from exc
    angles = [json.dumps(u["turns"]) for u in observed["pulses"]]
    compare(terminal(program), kernel_check(dict(program=program, angles=angles, text=text), "--ionq"))


CODEC = Codec("forte", ".json", write, expected, read, check, readout, exact)


def decode(program, path, receipt, raw, *, encoding):
    """Use the saved logical mapping only after rechecking its file and target."""
    recheck(program, CODEC, path, receipt)
    return logical_bits(program, raw, encoding)
