"""OpenQASM 3 and QPY. Explicit classical storage separates public bits
from measurements used only for feedback. Never evaluate source expressions."""
from __future__ import annotations

import io
import json
import re
import sys
from fractions import Fraction
from .core import Error, block, build_successors, flow, instruction, kernel, size, size_limit, width
from .qir import slots
from .qpy import MAX_WIDTH

TEMP = "llvqm_internal"
OUT = "llvqm_out"

# OpenQASM 3 keywords, built-ins and the global names from stdgates.inc.
# Export works without installing the optional OpenQASM parser or Qiskit.
_RESERVED = frozenset("""
    OPENQASM include defcalgrammar def cal defcal gate extern box let break continue
    if else end return for while in switch case default nop pragma input output
    const readonly mutable qreg qubit creg bool bit int uint float angle complex
    array void duration stretch gphase inv pow ctrl negctrl durationof delay
    reset measure barrier true false im pi π tau τ euler ℇ U
    p x y z h s sdg t tdg sx rx ry rz cx cy cz cp crx cry crz ch swap ccx cswap
    cu CX phase cphase id u1 u2 u3
    arccos arcsin arctan atan2 ceil cos exp floor log mod popcount pow
    rotl rotr sin sqrt tan sizeof real imag
""".split())


def _parameter_aliases(params):
    used = set(params)
    aliases = {}
    index = 0
    for name in params:
        # A conservative subset of Identifier and FirstIdCharacter. Python
        # also accepts combining marks, middle dots and non-ASCII digits.
        if (name in _RESERVED or not name or name[0].isdigit()
                or not all(c == "_" or c.isalpha() or "0" <= c <= "9" for c in name)):
            while f"llvqm_param_{index}" in used:
                index += 1
            aliases[name] = f"llvqm_param_{index}"
            index += 1
    return aliases


def _rename_symbols(expr, names):
    # Replace whole generators of checked affine terms, including -x and 2*x/3.
    return re.sub(r"(^|[+*-])([^+*/-]+)(?=[+/]|$)",
                  lambda m: m[1] + names.get(m[2], m[2]), expr)


def _qasm_register_names(params):
    """Keep input symbols unchanged and allocate distinct storage names."""
    used = set(params)

    def fresh(base):
        name = base
        suffix = 0
        while name in used:
            suffix += 1
            name = f"{base}_{suffix}"
        used.add(name)
        return name

    return fresh("q"), fresh(TEMP), fresh(OUT)


# One term as the kernel renders it, n/d, x/d or n*x/d with an optional sign.
_TERM = re.compile(r"(-?)(?:([0-9]+)(?![^*/]))?\*?([^+*/-]*)(?:/([0-9]+))?")
_PI = Fraction("3.14159265358979323846264338327950288419716939937510582097494")
# The OpenQASM reader accepts this many digits in a decimal.
_MAX_DIGITS = 2048


def _quotient(n, d):
    """Write n/d exactly with decimals that are finite as binary64 numbers."""
    twos = (d & -d).bit_length() - 1
    rest, fives = d >> twos, 0
    while rest % 5 == 0:
        rest, fives = rest//5, fives+1
    shift = max(twos, fives)
    if rest == 1:
        parts = [n * 10**shift // d]
    else:
        # Scale both by one power of ten to keep the numerator close to n/d.
        parts, shift = [n, d], len(str(d)) - (n < d)
    if shift > _MAX_DIGITS or max(parts) >= 10**_MAX_DIGITS:
        raise Error(f"OpenQASM angle needs more than {_MAX_DIGITS} decimal digits")
    return "/".join(f"{part}e-{shift}" for part in parts)


def _qasm_angle(expr, names):
    """Write a canonical angle for readers that evaluate it in binary64."""
    terms, closed = [], 0
    for term in expr.split("+"):
        match = _TERM.fullmatch(term)
        if not match:
            # Numerical lowering has already rounded this decimal to binary64.
            terms.append(term)
            continue
        sign, n, x, d = match.groups()
        if max(len(n or ""), len(d or "")) > 2*_MAX_DIGITS + 1:
            raise Error(f"OpenQASM angle needs more than {_MAX_DIGITS} decimal digits")
        x, scale = names.get(x, x), Fraction(int(n or 1), int(d or 1))
        value = scale * _PI if x == "pi" else scale
        if x in ("", "pi"):
            closed += -value if sign else value
        if max(value, abs(closed)) > sys.float_info.max:
            raise Error("OpenQASM angle is outside the finite binary64 range")
        if d and max(4*scale.numerator, scale.denominator) > sys.float_info.max:
            # A literal or n*pi would overflow although the quotient does not.
            text = _quotient(scale.numerator, scale.denominator) + (x and "*" + x)
        elif x:
            text = (n + "*" if n else "") + x + ("/" + d if d else "")
        else:
            # Integer / integer has integer semantics in OpenQASM.
            text = n + (".0/" + d if d else "")
        terms.append(sign + text)
    return "+".join(terms).replace("+-", "-")


def _u_rotations(name, angles, wires):
    """Emit U or controlled U without adding angles inside a gate matrix."""
    theta, phi, lam = angles[:3]
    if name == "cu":
        return [("p", angles[3], wires[:1]), ("cp", lam, wires),
                ("cry", theta, wires), ("cp", phi, wires)]
    return [("p", lam, wires), ("ry", theta, wires), ("p", phi, wires)]


def _direct_outputs(ir):
    """Map each measurement ID to one public bit, including sparse IDs."""
    if len(ir["blocks"]) != 1:
        return None
    block = ir["blocks"][0]
    measured = {op["slot"] for op in block["ops"] if op["name"] == "measure"}
    output = block["output"]
    if len(measured) == len(output) and measured == set(output):
        return {slot: i for i, slot in enumerate(output)}
    return None


def _qasm_gate(name, args, operands, symbols):
    args = [_qasm_angle(a, symbols) for a in args]
    if name in ("U", "u3", "cu"):
        if name == "u3":
            # Rz(x) = exp(-ix/2) P(x). The last pair supplies the
            # theta phase without accumulating large gphase angles.
            theta, phi, lam = args
            gates = [("rz", lam, operands), ("ry", theta, operands),
                     ("rz", phi, operands), ("rz", theta, operands),
                     ("p", f"-({theta})", operands)]
        else:
            gates = _u_rotations(name, args, operands)
        return [f"{g}({val}) {', '.join(qs)};" for g, val, qs in gates]
    wires = ", ".join(operands)
    stmt = name + ("(" + ", ".join(args) + ")" if args else "") + (" " + wires if wires else "")
    return [stmt + ";"]


def write(ir, fmt, bindings, version="3.0", consumer="standard"):
    if version not in ("3.0","3.1") or consumer not in ("standard","ibm-composer-v1"):
        raise Error("unsupported OpenQASM destination")
    if fmt == "qpy":
        return dump_qpy(kernel(ir, "lower", bindings=bindings))
    if bindings:
        ir = kernel(ir, "lower", bindings=bindings)
    elif ir["coefficients"]["name"] is not None:
        if ir["params"]:
            raise Error("OpenQASM cannot preserve coefficient restrictions, supply --bind for "
                        + ", ".join(ir["params"]))
        kernel(ir, "lower")
    if not bindings:
        # Render factors in the kernel's canonical order so 2/3*pi never
        # turns into integer division in OpenQASM.
        ir = kernel(ir, "bind")
    aliases = _parameter_aliases(ir["params"])
    params = [aliases.get(k, k) for k in ir["params"]]
    symbols = {**aliases, "π": "pi"}
    qreg, memory, out = _qasm_register_names(params)
    lines = [f"OPENQASM {version};", 'include "stdgates.inc";']
    lines.append("// llvqm.registers " + json.dumps(ir["registers"]))
    if aliases:
        lines.append("// llvqm.params " + json.dumps({v: k for k, v in aliases.items()}))
    lines += [f"input float[64] {k};" for k in params]
    if ir["qubits"]:
        lines.append(f'qubit[{ir["qubits"]}] {qreg};')
    addresses = _direct_outputs(ir) if consumer == "ibm-composer-v1" else None
    direct = addresses is not None
    if slots(ir) and not direct:
        lines.append(f"bit[{slots(ir)}] {memory};")
    if width(ir):
        prefix = "output " if consumer == "standard" else ""
        lines.append(f"{prefix}bit[{width(ir)}] {out};")

    def emit_block(i, pad):
        if len(lines) > 1000000:
            raise Error("QASM expansion limit exceeded")
        b = ir["blocks"][i]
        for op in b["ops"]:
            operands = [f"{qreg}[{j}]" for j in op["wires"]]
            wires = ", ".join(operands)
            name, args = op["name"], op["angles"]
            if name == "measure":
                addr = f'{out}[{addresses[op["slot"]]}]' if direct else f'{memory}[{op["slot"]}]'
                stmt = f"{addr} = measure {wires}"
            elif name in ("reset", "barrier"):
                stmt = name + " " + wires
            else:
                lines.extend(pad + line for line in _qasm_gate(name, args, operands, symbols))
                continue
            lines.append(pad + stmt + ";")
        if b["test"] == -1:
            for k, x in enumerate([] if direct else b["output"]):
                expr = {-1: "false", -2: "true"}.get(x, f"{memory}[{x}]")
                lines.append(pad + f"{out}[{k}] = {expr};")

    def emit(nodes, pad):
        for node in nodes:
            if "block" in node:
                emit_block(node["block"], pad)
            else:
                lines.append(pad + f'if ({memory}[{node["slot"]}]) {{')
                emit(node["one"], pad + "  ")
                lines.append(pad + "} else {")
                emit(node["zero"], pad + "  ")
                lines.append(pad + "}")

    from .routing import schedule
    emit(schedule(ir), "")
    return ("\n".join(lines) + "\n").encode()


def _qpy_gate(qc, name, angles, wires):
    from qiskit.circuit.library import GlobalPhaseGate
    if name == "gphase":
        qc.append(GlobalPhaseGate(angles[0]), [])
    elif name in ("U", "u3", "cu"):
        if name == "u3":
            for angle in angles:
                qc.append(GlobalPhaseGate(-angle/2), [])
        for gate, val, qs in _u_rotations(name, angles, wires):
            getattr(qc, gate)(val, *qs)
    else:
        getattr(qc, name.lower())(*angles, *wires)


def dump_qpy(ir):
    from qiskit import QuantumCircuit, QuantumRegister, ClassicalRegister, qpy
    addresses = _direct_outputs(ir)
    # Dense private storage keeps sparse IR identifiers inexpensive.
    private = {} if addresses is not None else {
        slot: i for i, slot in enumerate(op["slot"] for b in ir["blocks"]
                                        for op in b["ops"] if op["name"] == "measure")}
    if ir["qubits"] + len(private) + width(ir) > MAX_WIDTH:
        raise Error("QPY circuit width limit exceeded")
    q = QuantumRegister(ir["qubits"], "q")
    qc = QuantumCircuit(q)
    memory, out = [], []
    if private:
        memory = ClassicalRegister(len(private), TEMP)
        qc.add_register(memory)
    if width(ir):
        out = ClassicalRegister(width(ir), OUT)
        qc.add_register(out)
    qc.metadata = {"llvqm_registers": ir["registers"]}
    budget = 65536

    def emit_block(i, qc):
        nonlocal budget
        budget -= 1
        if budget < 0:
            raise Error("QPY expansion limit exceeded")
        b = ir["blocks"][i]
        for op in b["ops"]:
            name, wires, angles = op["name"], op["wires"], list(map(float, op["angles"]))
            if name == "measure":
                slot = op["slot"]
                destination = out[addresses[slot]] if addresses is not None else memory[private[slot]]
                qc.measure(wires[0], destination)
            else:
                _qpy_gate(qc, name, angles, wires)
        if b["test"] == -1 and addresses is None:
            for k, x in enumerate(b["output"]):
                qc.store(out[k], memory[private[x]] if x >= 0 else x == -2)

    def emit(nodes, qc):
        for node in nodes:
            if "block" in node:
                emit_block(node["block"], qc)
                continue
            # Keep the classical bit layout identical in every nested block.
            # Subset captures can move stores to unrelated bits in Aer.
            yes = QuantumCircuit(*qc.qregs, *qc.cregs)
            no = QuantumCircuit(*qc.qregs, *qc.cregs)
            emit(node["one"], yes)
            emit(node["zero"], no)
            qc.if_else((memory[private[node["slot"]]], 1), yes, no, qc.qubits, qc.clbits)

    from .routing import schedule
    emit(schedule(ir), qc)
    buf = io.BytesIO()
    qpy.dump(qc, buf)
    return buf.getvalue()


def angle(node, lines=()):
    from .qasm_static import value, render
    return render(value(node,{},lines)[0])


def parse_qasm(text):
    import openqasm3
    try:
        tree = openqasm3.parse(text)
    except (openqasm3.parser.QASM3ParsingError, AttributeError) as exc:
        # openqasm3 1.0.2 cannot compute a span for an empty token stream.
        raise Error("invalid or empty OpenQASM source") from exc
    if not tree.statements:
        raise Error("expected at least one OpenQASM statement")
    return tree


def read(data, fmt):
    from openqasm3 import ast as a
    registers = None
    originals = {}
    if fmt == "qpy":
        from .qpy import decode
        text, registers = decode(data, TEMP, OUT)
    else:
        text = data.decode()
        header = re.search(r"^// llvqm.registers (.+)$", text, re.M)
        if header:
            registers = json.loads(header[1])
        headers = re.findall(r"^// llvqm\.params (.+)$", text, re.M)
        if headers:
            originals = json.loads(headers[0])
            if (len(headers) != 1 or not isinstance(originals, dict)
                    or not all(isinstance(v, str) for v in originals.values())):
                raise Error("invalid parameter metadata")
    from .qasm_static import EXPANSION_LIMIT, Expander, integer
    exp = Expander(text,fmt=="qpy")
    tree = parse_qasm(text)
    if tree.version not in (None,"3","3.0","3.1"):
        raise Error("expected OpenQASM 3")
    nodes = tree.statements
    outputs = []
    qs, cs, params, code = {}, {}, [], []
    nq = 0
    declared = 0
    for s in nodes:
        if isinstance(s, a.Include) and s.filename == "stdgates.inc":
            continue
        if isinstance(s,a.QuantumGateDefinition):
            if s.name.name in exp.defs:
                raise Error("duplicate gate definition")
            exp.defs[s.name.name] = s
        elif isinstance(s,a.ConstantDeclaration) and isinstance(s.type,(a.IntType,a.UintType)):
            exp.constants[s.identifier.name] = ({"":integer(s.init_expression,exp.constants)},True)
        elif isinstance(s, a.QubitDeclaration):
            count = integer(s.size,exp.constants) if s.size else 1
            declared += count
            if declared > MAX_WIDTH:
                raise Error("OpenQASM total declared width limit exceeded")
            if s.qubit.name in qs or count <= 0:
                raise Error("invalid qubit declaration")
            qs[s.qubit.name] = list(range(nq, nq+count))
            nq += count
        elif isinstance(s, (a.ClassicalDeclaration, a.IODeclaration)) and isinstance(s.type, a.BitType):
            count = integer(s.type.size,exp.constants) if s.type.size else 1
            declared += count
            if declared > MAX_WIDTH:
                raise Error("OpenQASM total declared width limit exceeded")
            if s.identifier.name in cs or count <= 0:
                raise Error("invalid bit declaration")
            cs[s.identifier.name] = [(s.identifier.name, i) for i in range(count)]
            if isinstance(s,a.IODeclaration):
                if s.io_identifier.name != "output":
                    raise Error("runtime classical inputs unsupported")
                outputs.append(s.identifier.name)
            elif s.init_expression is not None:
                if not isinstance(s.init_expression,a.QuantumMeasurement):
                    raise Error("expected a measurement initializer")
                code.append(a.QuantumMeasurementStatement(s.init_expression,s.identifier))
        elif isinstance(s, a.IODeclaration) and isinstance(s.type, (a.AngleType, a.FloatType)):
            if s.io_identifier.name != "input":
                raise Error("expected an input angle")
            params.append(s.identifier.name)
        else:
            code.append(s)

    def refs(x, table, env=None):
        if isinstance(x, a.Identifier):
            if x.name not in table:
                raise Error(f"undeclared register {x.name}")
            return table[x.name]
        if isinstance(x, a.IndexedIdentifier) and len(x.indices) == 1:
            reg, indices = x.name.name, x.indices[0]
        elif isinstance(x, a.IndexExpression) and isinstance(x.collection, a.Identifier):
            reg, indices = x.collection.name, x.index
        else:
            raise Error(f"unsupported reference {type(x).__name__}")
        if len(indices) != 1:
            raise Error("expected a single constant index")
        idx = integer(indices[0],env or exp.constants)
        if reg not in table or not 0 <= idx < len(table[reg]):
            raise Error(f"invalid address {reg}[{idx}]")
        return [table[reg][idx]]

    def single_bit(expr, env):
        addresses = refs(expr, cs, env)
        if len(addresses) != 1:
            raise Error(f"line {expr.span.start_line}: expected a one-bit comparison or assignment")
        return addresses[0]

    # All suspended visitors share one bit map. An arm need only remember
    # the old value at its first write to each address, even for aliases.
    values = {}

    def write_bit(addr, value, undo):
        if undo is not None:
            undo.setdefault(addr, values.get(addr))
        values[addr] = value

    def restore(undo):
        for addr, prior in undo.items():
            if prior is None:
                del values[addr]
            else:
                values[addr] = prior

    def read_bit(expr, env):
        if isinstance(expr, (a.BooleanLiteral, a.IntegerLiteral)) and expr.value in (0,1):
            return -2 if expr.value else -1
        addr = single_bit(expr, env)
        if addr not in values:
            raise Error(f"read before write: {addr}")
        return values[addr]

    # Composer uses plain bit arrays. Recognize the generated pair even when
    # a tool strips LLVQM's register metadata. A suffixed name on its own
    # can be a public array in an unrelated program.
    _, memory, out = _qasm_register_names(params)
    if registers is None and out not in cs:
        memory = TEMP
    names = outputs or [name for name in cs if name != memory]
    public = [key for name in names for key in cs[name]]
    if registers is None:
        registers = [dict(name=name, width=len(cs[name])) for name in names]
    if sum(r["width"] for r in registers) != len(public):
        raise Error("inconsistent public output metadata")
    blocks = []
    fresh = 0

    # The AST budget bounds initial expansion. This second budget also
    # covers operations and output words copied across distinct paths.
    # A copied operation can have many wires, so bound its size as well.
    remaining = EXPANSION_LIMIT
    room = size_limit(text)

    def spend(n):
        nonlocal remaining
        remaining -= n
        if remaining < 0:
            raise Error("OpenQASM expansion limit exceeded")

    def add(ops, *args, **kwargs):
        nonlocal room
        room -= size(ops)
        if room < 0:
            raise Error("OpenQASM expansion limit exceeded")
        blocks.append(block(ops, *args, **kwargs))
        return len(blocks)-1

    def prepend(nodes, tail):
        # Share the unprocessed suffix instead of slicing it at every join.
        return (nodes, 0, tail) if nodes else tail

    def straight(arm):
        # A branch of gates and assignments can rejoin when both arms
        # leave the same classical values, even for aliased registers.
        undo = {}
        gates = []
        try:
            for item in arm:
                if isinstance(item, dict):
                    gates.append(item)
                    continue
                stmt, env = item
                if not isinstance(stmt, a.ClassicalAssignment) or stmt.op.name != "=":
                    return None
                write_bit(single_bit(stmt.lvalue, env), read_bit(stmt.rvalue, env), undo)
            return gates, {k: values[k] for k, old in undo.items() if values[k] != old}
        finally:
            restore(undo)

    def build(cursor, known, undo):
        nonlocal fresh
        ops = []
        spend(1)
        while cursor:
            nodes, pos, rest = cursor
            s = nodes[pos]
            cursor = (nodes, pos+1, rest) if pos+1 < len(nodes) else rest
            spend(1)
            if isinstance(s, dict):
                ops.append(s)
                continue
            env = exp.constants
            if isinstance(s,tuple):
                s,env = s
            if isinstance(s, a.QuantumMeasurementStatement):
                if not isinstance(s.measure, a.QuantumMeasurement):
                    raise Error(f"line {s.span.start_line}: expected a measure expression")
                wires = refs(s.measure.qubit, qs, env)
                exp.spend(len(wires))
                spend(len(wires)-1)
                keys = refs(s.target, cs, env) if s.target else [None]*len(wires)
                for q, key in zip(wires, keys, strict=True):
                    ops.append(instruction("measure", q, slot=fresh))
                    if key is not None:
                        write_bit(key, fresh, undo)
                    fresh += 1
            elif isinstance(s, a.ClassicalAssignment) and s.op.name == "=":
                key = single_bit(s.lvalue, env)
                write_bit(key, read_bit(s.rvalue, env), undo)
            elif isinstance(s, a.BranchingStatement):
                expr = s.condition
                invert = False
                if isinstance(expr, a.BinaryExpression) and expr.op.name in ("==","!="):
                    if getattr(expr.rhs, "value", None) not in (0,1):
                        raise Error(f"line {expr.span.start_line}: expected a one-bit comparison")
                    invert = (expr.op.name == "==") != bool(expr.rhs.value)
                    expr = expr.lhs
                if isinstance(expr, a.UnaryExpression) and expr.op.name == "!":
                    invert = not invert
                    expr = expr.expression
                slot = read_bit(expr, env)
                arms = [s.if_block, s.else_block]
                if invert:
                    arms.reverse()
                if slot < 0 or slot in known:
                    taken = slot == -2 if slot < 0 else known[slot]
                    cursor = prepend(arms[0 if taken else 1], cursor)
                    continue
                left, right = (straight(arm) for arm in arms) if cursor else (None, None)
                if left is not None and right is not None and left[1] == right[1]:
                    spend(sum(len(arm) + 1 for arm in arms))
                    for key, value in left[1].items():
                        write_bit(key, value, undo)
                    join = yield build(cursor, known, undo)
                    edges = []
                    for gates, _ in (left, right):
                        if gates:
                            edges.append(add(gates, test=-2, one=join, zero=join))
                        else:
                            edges.append(join)
                    yes, no = edges
                else:
                    # Slot IDs are immutable even if the source bit is overwritten.
                    del left, right
                    saved = {}
                    known[slot] = True
                    yes = yield build(prepend(arms[0], cursor), known, saved)
                    restore(saved)
                    known[slot] = False
                    no = yield build(prepend(arms[1], cursor), known, undo)
                    del known[slot]
                return add(ops, test=slot, one=yes, zero=no)
            else:
                raise Error(f"unsupported OpenQASM statement {type(s).__name__}")
        spend(len(public))
        if any(k not in values for k in public):
            raise Error("public bit not defined on every path")
        return add(ops, [values[k] for k in public])

    nodes = exp.expand(code, qs, refs)
    # A loop or a register-wide gate writes many operations in a short source.
    room += 40 * (EXPANSION_LIMIT - exp.remaining)
    build_successors(build(prepend(nodes, None), {}, None))
    if originals:
        params = [originals.get(k, k) for k in params]
        expected = {v: k for k, v in _parameter_aliases(params).items()}
        if (originals != expected or len(set(params)) != len(params)
                or any(k in ("", "pi", "π") or re.search(r"[+*/-]", k) for k in params)):
            raise Error("inconsistent parameter metadata")
        for b in blocks:
            for op in b["ops"]:
                op["angles"] = [_rename_symbols(a, originals) for a in op["angles"]]
    return flow(nq, blocks, len(public), registers, params)
