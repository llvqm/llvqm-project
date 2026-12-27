"""Read bound Qiskit instructions and capture maps without text export by Qiskit."""
from __future__ import annotations

import io
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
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


def decode(data, private, public, *, control=False):
    try:
        _check_header(data)
    except (struct.error, OverflowError, EOFError) as exc:
        raise Error(f"invalid QPY file: {exc}") from exc
    if sys.platform == "linux":
        return _isolated(data, private, public, control)
    return _decode(data, private, public, control)


def _isolated(data, private, public, control=False):
    """Keep Qiskit's eager and lazy nested allocations inside the same worker."""
    root = str(Path(__file__).resolve().parents[1])
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1",
               MKL_NUM_THREADS="1", RAYON_NUM_THREADS="1")
    env["PYTHONPATH"] = os.pathsep.join([root, *filter(None, sys.path)])
    proc = subprocess.run([sys.executable, "-P", "-m", "llvqm.qpy", private, public, str(int(control))],
                          env=env, input=data, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if proc.returncode:
        raise Error("QPY reader exceeded its memory limit or stopped unexpectedly")
    try:
        result = json.loads(proc.stdout)
    except (ValueError, UnicodeError) as exc:
        raise Error("invalid response from QPY reader") from exc
    if "error" in result:
        raise Error(result["error"])
    return result["text"], result["registers"]


def _limit_memory():
    import resource
    # Do not raise a tighter inherited limit. Limit only the worker, before
    # importing Qiskit, and keep the limit through conversion of nested gates.
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    cap = 1024 ** 3
    if soft == resource.RLIM_INFINITY or soft > cap:
        resource.setrlimit(resource.RLIMIT_AS, (cap, hard))


def _worker():
    if sys.platform == "linux":
        _limit_memory()
    try:
        text, registers = _decode(sys.stdin.buffer.read(), *sys.argv[1:3], sys.argv[3:] == ["1"])
        result = dict(text=text, registers=registers)
    except (Error, ValueError, TypeError, IndexError, KeyError, RecursionError) as exc:
        result = dict(error=str(exc))
    json.dump(result, sys.stdout, allow_nan=False)


def _decode(data, private, public, control=False):
    from qiskit import qpy
    from qiskit.exceptions import QiskitError
    try:
        circuits = qpy.load(io.BytesIO(data))
        # Qiskit also materializes nested instructions lazily while iterating.
        return _convert(circuits, private, public, control)
    except (QiskitError, struct.error, OverflowError, EOFError) as exc:
        raise Error(f"invalid QPY file: {exc}") from exc


def _convert(circuits, private, public, control=False):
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
    variables = {}
    if control:
        from qiskit.circuit.classical import types
        if registers is None:
            registers = [dict(name=r.name, width=len(r)) for r in circuit.cregs if r.name != private]
            if sum(r["width"] for r in registers) != len(outputs):
                raise Error("expected registered QPY outputs")
        aliases = (circuit.metadata or {}).get("llvqm_inputs", {})
        for port, group in [(True, circuit.iter_input_vars()), (False, circuit.iter_declared_vars())]:
            for v in group:
                ty = v.type
                if isinstance(ty, types.Bool):
                    name = "bool"
                elif isinstance(ty, types.Uint) and 1 <= ty.width <= 64:
                    name = f"uint[{ty.width}]"
                else:
                    raise Error(f"unsupported QPY type {ty}")
                key = f"var_{len(variables)}"
                variables[v.var] = key
                init = "input " if port else ""
                comment = " // " + json.dumps(aliases.get(v.name, v.name)) if port else ""
                lines.append(f"{init}{name} {key};{comment}")

    def expression(x, cs):
        if isinstance(x, expr.Var):
            return cs[x.var] if isinstance(x.var, Clbit) else variables[x.var]
        if isinstance(x, expr.Value) and type(x.value) in (bool, int):
            if isinstance(x.type, types.Bool) and x.value in (0, 1):
                return str(bool(x.value)).lower()
            if isinstance(x.type, types.Uint) and 0 <= x.value < 2**min(64, x.type.width):
                return str(int(x.value))
            raise Error("invalid QPY literal")
        if isinstance(x, expr.Unary) and x.op.name == "LOGIC_NOT":
            return f"!({expression(x.operand, cs)})"
        if isinstance(x, expr.Cast) and isinstance(x.type, types.Uint) and x.type.width == 64:
            return f"uint[64]({expression(x.operand, cs)})"
        if isinstance(x, expr.Binary):
            name = {"EQUAL": "==", "NOT_EQUAL": "!=", "LESS": "<", "LOGIC_AND": "&&",
                    "LOGIC_OR": "||", "ADD": "+", "MUL": "*", "SUB": "-"}.get(x.op.name)
            if name and (not isinstance(x.type, types.Uint) or x.type.width == 64):
                return f"({expression(x.left, cs)} {name} {expression(x.right, cs)})"
        raise Error(f"unsupported QPY expression {type(x).__name__}")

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
            if control and op.name in ("if_else", "while_loop"):
                cond = op.condition
                if isinstance(cond, tuple):
                    bit, val = cond
                    if not isinstance(bit, Clbit) or val not in (0, 1):
                        raise Error("expected a single-bit condition")
                    test = cs[bit] if val else "!" + cs[bit]
                else:
                    test = expression(cond, cs)
                keyword = "while" if op.name == "while_loop" else "if"
                lines.append(f"{keyword} ({test}) {{")
                for i, body in enumerate(op.blocks):
                    if i:
                        lines.append("} else {")
                    visit(body, dict(zip(body.qubits, q, strict=True)), dict(zip(body.clbits, c, strict=True)))
                lines.append("}")
            elif control and op.name == "store":
                if not isinstance(op.lvalue, expr.Var):
                    raise Error("unsupported QPY store destination")
                lines.append(f"{expression(op.lvalue, cs)} = {expression(op.rvalue, cs)};")
            elif op.name == "if_else":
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


if __name__ == "__main__":
    _worker()
