"""Exact Forte IR and its terminal mapping. External pulse arguments use turns."""
from fractions import Fraction

from .artifacts import coefficients, compare, quantize
from .core import Error, instruction
from .profiles import forte_bits, inspect, profile
from .routing import check_control


def terminal(program):
    """Independently recover the pulse stream and physical readout addresses."""
    data = profile("forte")
    ir = program["flow"]
    if program["angleUnit"] != "radian" or program["revision"] != data["revision"]:
        raise Error("unexpected Forte target unit or revision")
    if not 1 <= ir["qubits"] <= data["qubits"]:
        raise Error("invalid Forte register width")
    active = program["placement"] + ([] if program["ancilla"] is None else [program["ancilla"]])
    if (len(set(active)) != len(active)
            or any(type(w) is not int or not 0 <= w < ir["qubits"] for w in active)):
        raise Error("invalid Forte data or phase address")
    if not ir["blocks"]:
        raise Error("empty Forte control graph")
    pulses, measurements = [], []
    slots = {}
    i = len(ir["blocks"])-1
    while i >= 0:
        b = ir["blocks"][i]
        for op in b["ops"]:
            if any(type(q) is not int or q not in active for q in op["wires"]):
                raise Error("operand outside the allocated Forte wires")
            if op["name"] == "measure":
                q, = op["wires"]
                if (q == program["ancilla"] or q not in program["placement"]
                        or op["slot"] in slots):
                    raise Error("invalid Forte readout")
                slots[op["slot"]] = q
                measurements.append(op)
            elif op["name"] in data["instructions"]:
                pulses.append(op)
            elif op["name"] != "barrier":
                raise Error(f"unsupported Forte operation {op['name']}")
        if i == 0 and b["test"] == -1:
            break
        if i == 0 or b["test"] != -2 or b["one"] != i-1 or b["zero"] != i-1:
            raise Error("expected a straight-line Forte trace")
        i -= 1
    check_control(ir, data)
    try:
        output = [slots[r] if r >= 0 else r for r in ir["blocks"][0]["output"]]
    except KeyError as exc:
        raise Error("unknown Forte result reference") from exc
    return dict(pulses=pulses, measurements=measurements, output=output)


def check_native(program, tape, data):
    compare(terminal(program), tape)
    rows = []
    for op in tape["pulses"]:
        name = op["name"]
        angle, = op["angles"]
        if name == "zz":
            r, k = coefficients(angle)
            if not r and not 0 <= k/2 <= Fraction(1, 4):
                raise Error("ZZ must lie between 0 and 1/4 turn")
        value, _ = quantize(angle, "turn", periodic=name != "zz")
        # An angle with a rational number of radians never reaches a boundary exactly.
        if name == "zz" and not 0 <= value <= 0.25:
            raise Error("ZZ must lie between 0 and 1/4 turn")
        actual = instruction(name, *op["wires"], angles=[str(Fraction.from_float(value))])
        rows.append(dict(op=actual, line=len(rows)+1, depth=0))
    return inspect(data, rows, "turn")


def logical_bits(program, raw, encoding):
    """A terminal measurement returns physical wires, including any unused ones."""
    tape = terminal(program)
    n = program["flow"]["qubits"]
    bits = forte_bits(raw, list(range(n)), n, encoding)
    return "".join("1" if r == -2 else "0" if r == -1 else bits[r] for r in tape["output"])
