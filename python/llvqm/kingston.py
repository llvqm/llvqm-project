"""Physical Kingston OpenQASM. The file contains no logical qubit declaration."""
from fractions import Fraction
import math
import re

from .artifacts import Codec, radians
from .core import Error, instruction, kernel, width
from .native import require_checked
from .profiles import UnknownCapability, inspect, profile
from .qir import slots
from .routing import check_control

MEM = "llvqm_mem"
OUT = "llvqm_out"


def _layout(ir):
    # A single output permutation on every exit can be measured directly.
    exits = {tuple(b["output"]) for b in ir["blocks"] if b["test"] == -1}
    count = slots(ir)
    if count > 1_000_000:
        raise UnknownCapability("physical readback supports up to one million result slots")
    if len(exits) == 1:
        order, = exits
        if sorted(order) == list(range(count)):
            return OUT, {q: i for i, q in enumerate(order)}, 0
    return MEM, {i: i for i in range(count)}, count


def readout(program):
    """Mapping for raw measurements, including repeated and constant output bits."""
    ir = program["flow"]
    name, addresses, _ = _layout(ir)
    return dict(register=name if addresses else None, slots=[addresses[i] for i in range(len(addresses))],
                exits=[dict(block=i, output=b["output"]) for i, b in enumerate(ir["blocks"])
                       if b["test"] == -1])


def logical_bits(program, raw):
    """Map measured bits in ascending classical index order onto one public exit."""
    ir = program["flow"]
    layout = readout(program)
    if not isinstance(raw, str) or len(raw) != len(layout["slots"]) or set(raw) - set("01"):
        raise Error("invalid Kingston measurement string in classical index order")
    memory = [raw[j] for j in layout["slots"]]
    i = len(ir["blocks"])-1
    for _ in ir["blocks"]:
        b = ir["blocks"][i]
        if b["test"] == -1:
            return "".join("1" if k == -2 else "0" if k == -1 else memory[k] for k in b["output"])
        i = b["one"] if b["test"] == -2 or memory[b["test"]] == "1" else b["zero"]
    raise Error("unterminated Kingston readout graph")


def write(program):
    ir = program["flow"]
    view = check_control(ir, profile("kingston"))
    name, addresses, count = _layout(ir)
    lines = ["OPENQASM 3.0;", 'include "stdgates.inc";']
    if count:
        lines.append(f"bit[{count}] {MEM};")
    if width(ir):
        lines.append(f"bit[{width(ir)}] {OUT};")

    def emit(nodes, pad):
        for node in nodes:
            if "block" not in node:
                lines.append(pad + f'if ({name}[{addresses[node["slot"]]}] == 1) {{')
                emit(node["one"], pad + "  ")
                lines.append(pad + "} else {")
                emit(node["zero"], pad + "  ")
                lines.append(pad + "}")
                continue
            b = ir["blocks"][node["block"]]
            for op in b["ops"]:
                wires = ", ".join(f"${w}" for w in op["wires"])
                if op["name"] == "measure":
                    stmt = f'{name}[{addresses[op["slot"]]}] = measure {wires}'
                else:
                    params = ", ".join(repr(radians(t)) for t in op["angles"])
                    stmt = op["name"] + (f"({params})" if params else "") + f" {wires}"
                lines.append(f"{pad}{stmt};")
            if b["test"] == -1 and name == MEM:
                for i, ref in enumerate(b["output"]):
                    source = {-1: "0", -2: "1"}.get(ref, f"{MEM}[{ref}]")
                    lines.append(f"{pad}{OUT}[{i}] = {source};")

    emit(view, "")
    return ("\n".join(lines) + "\n").encode()


def expected(program, rounding):
    # Read the raw Lean tree independently of the writer's suffix factoring.
    data = profile("kingston")
    if program["revision"] != data["revision"] or program["angleUnit"] != "radian":
        raise UnknownCapability("unexpected Kingston profile revision or angle unit")
    ir = program["flow"]
    register, addresses, count = _layout(ir)
    tree = kernel(ir, "structure")
    blocks = []
    for b in ir["blocks"]:
        body = []
        for op in b["ops"]:
            angles = [rounding(t, "radian") for t in op["angles"]]
            slot = addresses[op["slot"]] if op["name"] == "measure" else op["slot"]
            body.append(dict(op, angles=angles, slot=slot))
        if b["test"] == -1 and register == MEM:
            body.extend(dict(store=i, value=v) for i, v in enumerate(b["output"]))
        blocks.append(body)

    def sequence(t):
        ops = []
        while True:
            kind, item = next(iter(t.items()))
            ops.extend(blocks[item["block"]])
            if kind == "done":
                return ops
            if kind == "next":
                t = item["tail"]
                continue
            if kind != "branch":
                raise Error("incomplete control tree")
            ops.append(dict(slot=addresses[item["slot"]], equals=1,
                            one=sequence(item["one"]), zero=sequence(item["zero"])))
            return ops

    return dict(memory=count, output=width(ir), body=sequence(tree))


def _decode(data):
    import openqasm3
    from openqasm3 import ast as a

    try:
        ast = openqasm3.parse(data.decode("utf-8"))
    except (UnicodeError, ValueError, openqasm3.parser.QASM3ParsingError) as exc:
        raise Error(f"invalid physical OpenQASM: {exc}") from exc
    stmts = ast.statements
    if (ast.version != "3.0" or not stmts or not isinstance(stmts[0], a.Include)
            or stmts[0].filename != "stdgates.inc" or stmts[0].annotations):
        raise Error("expected OpenQASM 3.0 with stdgates.inc")

    def literal(expr):
        if not isinstance(expr, a.IntegerLiteral) or expr.value < 0:
            raise Error("expected a nonnegative integer literal")
        return expr.value

    sizes = {}
    pos = 1
    while pos < len(stmts) and isinstance(stmts[pos], a.ClassicalDeclaration):
        s = stmts[pos]
        key = s.identifier.name
        if (s.annotations or not isinstance(s.type, a.BitType) or s.init_expression is not None
                or key not in (MEM, OUT) or key in sizes):
            raise Error("unsupported bit declaration")
        sizes[key] = literal(s.type.size)
        if not sizes[key]:
            raise Error("empty bit register")
        pos += 1

    def index(expr, reg):
        if isinstance(expr, a.IndexedIdentifier) and len(expr.indices) == 1:
            base, indices = expr.name, expr.indices[0]
        elif isinstance(expr, a.IndexExpression):
            base, indices = expr.collection, expr.index
        else:
            raise Error(f"expected an indexed {reg} bit")
        if (not isinstance(base, a.Identifier) or base.name != reg
                or not isinstance(indices, list) or len(indices) != 1):
            raise Error(f"invalid {reg} address")
        addr = literal(indices[0])
        if addr >= sizes.get(reg, 0):
            raise Error(f"out-of-bounds {reg} address")
        return addr

    def wire(expr):
        if not isinstance(expr, a.Identifier) or not re.fullmatch(r"\$[0-9]+", expr.name):
            raise Error("expected physical qubit")
        return int(expr.name[1:])

    def number(expr):
        sign = 1
        if isinstance(expr, a.UnaryExpression) and expr.op.name == "-":
            sign, expr = -1, expr.expression
        if not isinstance(expr, a.FloatLiteral) or not math.isfinite(expr.value):
            raise Error("expected a finite binary64 radian literal")
        return sign * expr.value

    reg = MEM if MEM in sizes else OUT
    rows = []

    def record(s, op, depth):
        # Check the actual rounded operands using their exact binary rationals.
        angles = [str(Fraction.from_float(x)) for x in op["angles"]]
        rows.append(dict(line=s.span.start_line, op=dict(op, angles=angles), depth=depth))

    def visit(statements, known, depth):
        body = []
        for s in statements:
            if isinstance(s, a.Pragma):
                raise Error("unexpected pragma in physical OpenQASM")
            if s.annotations:
                raise Error("unexpected statement annotation")
            if isinstance(s, a.BranchingStatement):
                if depth:
                    raise Error("nested conditional on Kingston")
                cond = s.condition
                if not isinstance(cond, a.BinaryExpression) or cond.op.name != "==":
                    raise Error("unexpected conditional expression")
                slot = index(cond.lhs, reg)
                bit = literal(cond.rhs)
                if bit not in (0, 1) or slot not in known:
                    raise Error("invalid or uninitialized condition bit")
                record(s, instruction("if_else"), depth)
                left, lbits = visit(s.if_block, known.copy(), depth+1)
                right, rbits = visit(s.else_block, known.copy(), depth+1)
                known = lbits & rbits
                body.append(dict(slot=slot, equals=bit, one=left, zero=right))
                continue
            if isinstance(s, a.ClassicalAssignment):
                if s.op.name != "=":
                    raise Error("expected a simple bit assignment")
                i = index(s.lvalue, OUT)
                if isinstance(s.rvalue, a.IntegerLiteral):
                    bit = literal(s.rvalue)
                    if bit > 1:
                        raise Error("invalid constant output bit")
                    value = -1-bit
                else:
                    value = index(s.rvalue, MEM)
                    if value not in known:
                        raise Error("uninitialized output bit")
                body.append(dict(store=i, value=value))
                continue
            if isinstance(s, a.QuantumMeasurementStatement):
                target = index(s.target, reg)
                known.add(target)
                op = instruction("measure", wire(s.measure.qubit), slot=target)
            elif isinstance(s, a.QuantumBarrier):
                op = instruction("barrier", *map(wire, s.qubits))
            elif isinstance(s, a.QuantumReset):
                op = instruction("reset", wire(s.qubits))
            elif (isinstance(s, a.QuantumGate) and not s.modifiers and s.duration is None
                  and s.name.name in ("sx", "x", "rz", "cz")):
                op = instruction(s.name.name, *map(wire, s.qubits),
                                 angles=list(map(number, s.arguments)))
            else:
                raise Error(f"line {s.span.start_line}: unsupported physical statement")
            body.append(op)
            record(s, op, depth)
        return body, known

    ops, _ = visit(stmts[pos:], set(), 0)
    return dict(memory=sizes.get(MEM, 0), output=sizes.get(OUT, 0), body=ops), rows


def read(data):
    doc, _ = _decode(data)
    # Distribute the suffix over both arms. Count work before expanding
    # unrelated sequential conditions in a modified artifact.
    visits = 0

    def expand(nodes):
        nonlocal visits
        result = []
        for i, item in enumerate(nodes):
            visits += 1
            if visits > 1_000_000:
                raise UnknownCapability("physical readback expansion exceeds one million operations")
            if "equals" in item:
                tail = nodes[i+1:]
                result.append(dict(item, one=expand(item["one"] + tail),
                                   zero=expand(item["zero"] + tail)))
                break
            result.append(item)
        return result

    doc["body"] = expand(doc["body"])
    return doc


def decode_rows(data):
    return _decode(data)[1]


def check(data, observed):
    rows = decode_rows(data)
    require_checked(inspect(profile("kingston"), rows, "radian"))
    return dict(openqasm="checked", isa="checked", control="checked")


CODEC = Codec("kingston", ".qasm", write, expected, read, check, readout)
