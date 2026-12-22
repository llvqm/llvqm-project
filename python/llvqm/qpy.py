"""Read bound Qiskit instructions and capture maps without text export by Qiskit."""
from __future__ import annotations

import io
import struct
from .core import Error, binary64_angle


# Combined qubits and classical bits materialized by a single adapter.
MAX_WIDTH = 100_000


def _check_header(data):
    """Check the single top-level circuit before Qiskit allocates its registers."""
    from qiskit.qpy import common, formats as f, type_keys
    header = f.FILE_HEADER._make(struct.unpack_from(f.FILE_HEADER_PACK, data))
    version = header.qpy_version
    if header.preface != b"QISKIT" or not 1 <= version <= common.QPY_VERSION:
        raise Error("invalid or unsupported QPY header")
    if header.num_programs != 1:
        raise Error("expected one bound QPY circuit")
    pos = f.FILE_HEADER_SIZE if version < 10 else f.FILE_HEADER_V10_SIZE
    if version >= 5:
        if data[pos:pos+1] != type_keys.Program.CIRCUIT:
            raise Error("expected a QPY circuit")
        pos += f.TYPE_KEY_SIZE
    if version >= 16:
        pos, = struct.unpack_from(f.CIRCUIT_TABLE_ENTRY_PACK, data, pos)
    if version < 2:
        header, layout = f.CIRCUIT_HEADER, f.CIRCUIT_HEADER_PACK
    elif version < 12:
        header, layout = f.CIRCUIT_HEADER_V2, f.CIRCUIT_HEADER_V2_PACK
    else:
        header, layout = f.CIRCUIT_HEADER_V12, f.CIRCUIT_HEADER_V12_PACK
    circuit = header._make(struct.unpack_from(layout, data, pos))
    if circuit.num_qubits + circuit.num_clbits > MAX_WIDTH:
        raise Error("QPY circuit width limit exceeded")


def decode(data, private, public):
    from qiskit import qpy
    from qiskit.exceptions import QiskitError
    try:
        _check_header(data)
        circuits = qpy.load(io.BytesIO(data))
        # Qiskit also materializes nested instructions lazily while iterating.
        return _convert(circuits, private, public)
    except (QiskitError, struct.error, OverflowError, EOFError) as exc:
        raise Error(f"invalid QPY file: {exc}") from exc


def _convert(circuits, private, public):
    from qiskit.circuit.classical import expr
    from qiskit.circuit import Clbit, ControlledGate
    from qiskit.circuit.library import get_standard_gate_name_mapping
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
        return binary64_angle(float(val), "QPY")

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
