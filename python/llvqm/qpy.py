"""Read bound Qiskit instructions and capture maps without text export by Qiskit."""
from __future__ import annotations

import io
import math
from decimal import Decimal
from .core import Error


def decode(data, private, public):
    from qiskit import qpy
    from qiskit.circuit.classical import expr
    from qiskit.circuit import Clbit, ControlledGate
    from qiskit.circuit.library import get_standard_gate_name_mapping
    circuits = qpy.load(io.BytesIO(data))
    if len(circuits) != 1 or circuits[0].parameters:
        raise Error("expected one bound QPY circuit")
    circuit = circuits[0]
    registers = (circuit.metadata or {}).get("llvqm_registers")
    internal = {b for r in circuit.cregs if r.name == private for b in r}
    outputs = [b for b in circuit.clbits if b not in internal]
    if registers is not None and sum(r["width"] for r in registers) != len(outputs):
        raise Error("stale QPY output layout")
    if any(len(circuit.find_bit(b).registers) > 1 for b in circuit.clbits):
        raise Error("overlapping classical registers")
    # Emit the restricted AST reader's dialect, using the flat Qiskit indices
    # for block captures. global_phase gates and per-block phases both matter.
    lines = ["OPENQASM 3.0;", 'include "stdgates.inc";']
    if circuit.num_qubits:
        lines.append(f"qubit[{circuit.num_qubits}] q;")
    bits = {}
    for name, region in [(private, [b for b in circuit.clbits if b in internal]), (public, outputs)]:
        if region:
            lines.append(f"bit[{len(region)}] {name};")
        bits.update({b: f"{name}[{i}]" for i,b in enumerate(region)})
    standard = get_standard_gate_name_mapping()

    def number(val):
        x = float(val)
        if not math.isfinite(x):
            raise Error("nonfinite QPY angle")
        # The intermediate parser treats decimal text as an exact rational.
        # A rounded decimal can change the phase before reduction modulo 2π.
        return format(Decimal.from_float(x), "f")

    def visit(qc, qs, cs):
        if qc.global_phase:
            lines.append(f"gphase({number(qc.global_phase)});")
        for row in qc.data:
            op = row.operation
            q = [qs[b] for b in row.qubits]
            c = [cs[b] for b in row.clbits]
            if op.name == "if_else":
                if not isinstance(op.condition, tuple):
                    raise Error("unsupported QPY condition expression")
                bit, value = op.condition
                if not isinstance(bit,Clbit):
                    if len(bit) != 1:
                        raise Error("expected a single-bit QPY test")
                    bit = bit[0]
                if value not in (0,1):
                    raise Error("invalid QPY test value")
                lines.append(f"if ({cs[bit]} == {int(value)}) {{")
                for i, body in enumerate(op.blocks):
                    if i:
                        lines.append("} else {")
                    visit(body, dict(zip(body.qubits,q,strict=True)), dict(zip(body.clbits,c,strict=True)))
                lines.append("}")
            elif op.name == "store":
                value = op.rvalue
                if not isinstance(op.lvalue, expr.Var) or not isinstance(op.lvalue.var,Clbit):
                    raise Error("unsupported QPY store destination")
                if isinstance(value, expr.Var) and isinstance(value.var,Clbit):
                    rhs = cs[value.var]
                elif isinstance(value, expr.Value) and value.value in (0,1):
                    rhs = str(bool(value.value)).lower()
                else:
                    raise Error("unsupported QPY store expression")
                lines.append(f"{cs[op.lvalue.var]} = {rhs};")
            elif op.name == "measure":
                lines.append(f"{c[0]} = measure {q[0]};")
            elif op.name in ("reset", "barrier"):
                lines.append(op.name + " " + ", ".join(q) + ";")
            elif op.name == "global_phase":
                lines.append(f"gphase({number(op.params[0])});")
            else:
                if op.name not in standard or op.base_class is not standard[op.name].base_class:
                    raise Error(f"unsupported QPY instruction {op.name}")
                if isinstance(op,ControlledGate) and op.ctrl_state != 2**op.num_ctrl_qubits-1:
                    raise Error("open QPY controls unsupported")
                name = {"u":"U", "u3":"U"}.get(op.name,op.name)
                args = "(" + ",".join(map(number,op.params)) + ")" if op.params else ""
                lines.append(f"{name}{args} " + ", ".join(q) + ";")

    visit(circuit, {b: f"q[{i}]" for i,b in enumerate(circuit.qubits)}, bits)
    return "\n".join(lines), registers
