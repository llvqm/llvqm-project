"""Physical Kingston OpenQASM. The file contains no logical qubit declaration."""
from dataclasses import replace
from fractions import Fraction
from functools import partial
import json
import math
import re
import warnings

from .artifacts import Codec, compare, radians
from .core import Error, check as kernel_check, instruction, width
from .native import require_checked
from .profiles import UnknownCapability, inspect, profile
from .qir import slots
from .routing import check_control, control_graph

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
        public = set(order)
        if len(public) == len(order) and all(0 <= slot < count for slot in public):
            private = [i for i in range(count) if i not in public]
            return OUT, {slot: i for i, slot in enumerate([*private, *order])}, len(private)
    return MEM, {i: i for i in range(count)}, count


def readout(program):
    """Mapping for raw measurements, including repeated and constant output bits."""
    ir = program["flow"]
    name, addresses, count = _layout(ir)
    registers = ([MEM] if count else []) + ([OUT] if name == OUT and width(ir) else [])
    return dict(register=registers[0] if len(registers) == 1 else None, registers=registers,
                slots=[addresses[i] for i in range(len(addresses))],
                exits=[dict(block=i, output=b["output"]) for i, b in enumerate(ir["blocks"])
                       if b["test"] == -1])


def logical_bits(program, raw, *, order=None):
    """Map ascending classical bits or an explicitly identified Qiskit counts key."""
    if order == "qiskit":
        return qiskit_bits(program, raw)
    if order not in (None, "classical"):
        raise Error("expected Kingston bit order 'classical' or 'qiskit'")
    ir = program["flow"]
    layout = readout(program)
    if not isinstance(raw, str) or len(raw) != len(layout["slots"]) or set(raw) - set("01"):
        raise Error("invalid Kingston measurement string in classical index order. "
                    "Use qiskit_bits(program, key) for a counts key")
    if order is None and len(raw) > 1:
        warnings.warn("Kingston input assumed to be in ascending classical order. "
                      "Pass order='classical' explicitly or use qiskit_bits(program, key) for Qiskit.",
                      UserWarning, stacklevel=2)
    memory = [raw[j] for j in layout["slots"]]
    i = len(ir["blocks"])-1
    for _ in ir["blocks"]:
        b = ir["blocks"][i]
        if b["test"] == -1:
            return "".join("1" if k == -2 else "0" if k == -1 else memory[k] for k in b["output"])
        i = b["one"] if b["test"] == -2 or memory[b["test"]] == "1" else b["zero"]
    raise Error("unterminated Kingston readout graph")


def qiskit_bits(program, key):
    """Decode a Qiskit counts key with high indices and the last register first."""
    name, _, count = _layout(program["flow"])
    bits = width(program["flow"])
    sizes = ([bits] if bits else []) + ([count] if count else [])
    parts = key.split(" ") if isinstance(key, str) and key else []
    if (not isinstance(key, str) or list(map(len, parts)) != sizes
            or any(set(word) - set("01") for word in parts)):
        raise Error("invalid Kingston Qiskit counts key")
    raw = "".join(parts)[::-1]
    return logical_bits(program, raw if name == OUT else raw[:count], order="classical")


def write(program):
    ir = program["flow"]
    view = check_control(ir, profile("kingston"))
    name, addresses, count = _layout(ir)
    lines = ["OPENQASM 3.0;", 'include "stdgates.inc";']
    if count:
        lines.append(f"bit[{count}] {MEM};")
    if width(ir):
        lines.append(f"bit[{width(ir)}] {OUT};")

    def bit(slot):
        i = addresses[slot]
        return f"{MEM}[{i}]" if i < count else f"{OUT}[{i-count}]"

    def emit(nodes, pad):
        for node in nodes:
            if "block" not in node:
                lines.append(pad + f'if ({bit(node["slot"])}) {{')
                emit(node["one"], pad + "  ")
                lines.append(pad + "} else {")
                emit(node["zero"], pad + "  ")
                lines.append(pad + "}")
                continue
            b = ir["blocks"][node["block"]]
            for op in b["ops"]:
                wires = ", ".join(f"${w}" for w in op["wires"])
                if op["name"] == "measure":
                    stmt = f'{bit(op["slot"])} = measure {wires}'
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


class _Tape:
    """Intern instructions in successor-first order, visiting the true arm first.

    Equal tails have the same reference, regardless of how the file factored
    them. Compare full node contents and edges, without enumerating paths.
    """
    def __init__(self):
        self.nodes = []
        self.ids = {}

    def add(self, op):
        key = json.dumps(op, sort_keys=True)
        if key not in self.ids:
            self.ids[key] = len(self.nodes)
            self.nodes.append(op)
        return self.ids[key]

    def body(self, entry):
        if any("equals" in op for op in self.nodes):
            return dict(entry=entry, nodes=self.nodes)
        # Keep the linear readback format for straight-line programs.
        return [{k: v for k, v in op.items() if k != "next"} for op in reversed(self.nodes)]


def expected(program, rounding, rules=None):
    # Read the Lean graph independently of the writer's scheduling decisions.
    data = profile("kingston")
    if program["revision"] != data["revision"] or program["angleUnit"] != "radian":
        raise UnknownCapability("unexpected Kingston profile revision or angle unit")
    ir = program["flow"]
    register, addresses, count = _layout(ir)
    graph = control_graph(ir, rules)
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

    tape = _Tape()
    entries = []
    for node in graph:
        if node["test"] == -1:
            tail = -1
        elif node["test"] == -2:
            tail = entries[node["one"]]
        else:
            tail = tape.add(dict(slot=addresses[node["test"]], equals=1,
                                 one=entries[node["one"]], zero=entries[node["zero"]]))
        for op in reversed(blocks[node["block"]]):
            tail = tape.add(dict(op, next=tail))
        entries.append(tail)

    return dict(memory=count, output=width(ir), body=tape.body(entries[-1]))


def _decode(data):
    # The OpenQASM grammar finder imports this module during import.
    # Load it first to avoid recursively re-entering the finder.
    import importlib.util
    try:
        from openqasm3 import ast as a
        from openqasm3.parser import QASM3ParsingError, parse
    except ImportError as exc:
        raise UnknownCapability(f"Kingston readback requires openqasm3[parser]: {exc}") from exc

    try:
        ast = parse(data.decode("utf-8"))
    except (UnicodeError, ValueError, QASM3ParsingError) as exc:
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
        # Qiskit count keys list registers in reverse declaration order.
        # readout() and qiskit_bits() rely on the writer declaring MEM first.
        if key == MEM and OUT in sizes:
            raise Error(f"expected {MEM} before {OUT} in bit declaration order")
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

    def address(expr):
        base = expr.name if isinstance(expr, a.IndexedIdentifier) else getattr(expr, "collection", None)
        if not isinstance(base, a.Identifier) or base.name not in sizes:
            raise Error("expected a declared classical bit")
        offset = sizes.get(MEM, 0) if base.name == OUT else 0
        return offset + index(expr, base.name)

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
                slot = address(cond)
                if slot not in known:
                    raise Error("invalid or uninitialized condition bit")
                record(s, instruction("if_else"), depth)
                left, lbits = visit(s.if_block, known.copy(), depth+1)
                right, rbits = visit(s.else_block, known.copy(), depth+1)
                known = lbits & rbits
                body.append(dict(slot=slot, equals=1, one=left, zero=right))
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
                record(s, instruction("store"), depth)
                body.append(dict(store=i, value=value))
                continue
            if isinstance(s, a.QuantumMeasurementStatement):
                target = address(s.target)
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
    tape = _Tape()

    def sequence(nodes, tail):
        for item in reversed(nodes):
            if "equals" in item:
                one = sequence(item["one"], tail)
                zero = sequence(item["zero"], tail)
                tail = tape.add(dict(item, one=one, zero=zero))
            else:
                tail = tape.add(dict(item, next=tail))
        return tail

    doc["body"] = tape.body(sequence(doc["body"], -1))
    return doc


def decode_rows(data):
    return _decode(data)[1]


def check(data, observed):
    rows = decode_rows(data)
    require_checked(inspect(profile("kingston"), rows, "radian"))
    return dict(openqasm="checked", isa="checked", control="checked")


def exact(program, data, observed, rules=None):
    """Let the Lean checker rebuild the complete text from the exact target.

    The decimals are only proposals. Lean compares each one with its exact
    angle, and then every character of the file. It also returns the register
    layout, which the readout and the counts decoder rely on. An earlier
    version of the rules reproduces the branch structure of an older build.
    """
    try:
        text = data.decode("utf-8")
    except UnicodeError as exc:
        raise Error(f"invalid physical OpenQASM: {exc}") from exc
    ir = program["flow"]
    angles = {t: repr(radians(t)) for b in ir["blocks"] for op in b["ops"] for t in op["angles"]}
    name, addresses, count = _layout(ir)
    layout = dict(memory=count, direct=name == OUT, slots=sorted(addresses, key=addresses.get))
    request = dict(program=program, angles=list(angles.items()), text=text)
    if rules is not None:
        request["rules"] = rules
    compare(layout, kernel_check(request, "--kingston"))


CODEC = Codec("kingston", ".qasm", write, expected, read, check, readout, exact)


def codec(rules):
    """Compare a file with the branch structure of the release that wrote it."""
    return replace(CODEC, expected=partial(expected, rules=rules), exact=partial(exact, rules=rules))
