"""Data-only readers for the portable subset of adaptive control formats."""
import json
import re

from .core import Error, check, flow
from .control_export import prepare_plan
from .qiskit_io import TEMP, OUT


def program(wires, registers, blocks, inputs=(), angles=()):
    return dict(flow(wires, blocks, 0, registers, angles), format="llvqm.ir/2",
                inputs=list(inputs), entry=0)


def value(x):
    if type(x) is bool:
        return {"bool": x}
    if type(x) is int and 0 <= x < 2**64:
        return {"nat": str(x)}
    raise Error("expected a bool or a uint64 literal")


def _guard_ports(ir, widths):
    """The scalar ABI accepts arbitrary Nat. Enforce each external port
    domain before any of the imported effects can execute."""
    if not widths:
        return ir
    ops = []
    tests = []
    names = {p["name"] for p in ir["inputs"]}

    def test(op, args):
        i = len(ops)
        while f"range{i}" in names:
            i += 1
        out = f"range{i}"
        names.add(out)
        ops.append(dict(op=op, out=out, args=args))
        return dict(ref=out)

    for port, bits in widths.items():
        tests.append(test("lt", [value(2**bits-1), dict(ref=port)]))
    invalid = tests[0]
    for x in tests[1:]:
        invalid = test("or", [invalid, x])
    i = len(ir["blocks"])
    args = [dict(ref=p["name"]) for p in ir["inputs"]]
    term = dict(op="br", cond=invalid, one=dict(target=i+1, args=[]), zero=dict(target=0, args=args))
    ir["blocks"].extend([dict(id=i, params=ir["inputs"], ops=ops, term=term),
                         dict(id=i+1, params=[], ops=[], term=dict(op="fail", message="input exceeds port width"))])
    ir["entry"] = i
    return check(ir, "--llqir2")


class Structured:
    """Translate mutable cells to block-local SSA. Each transfer reads
    a single snapshot, including temporary stores before a self edge."""

    def __init__(self, text, registers, qpy):
        from openqasm3 import ast
        self.a = ast
        self.lines = text.split("\n")
        self.qpy, self.registers = qpy, registers
        self.types, self.inputs, self.widths = {}, [], {}
        self.angles = {}
        self.bits, self.wires, self.outputs = {}, {}, []
        self.cells, self.blocks, self.labels = [], [], set()
        self.env = {}
        self.count = self.cost = 0
        self.names = set()

    def label(self, name):
        if name in self.labels:
            raise Error(f"duplicate declaration {name}")
        self.labels.add(name)

    def fresh(self):
        while True:
            self.count += 1
            name = f"r{self.count}"
            if name not in self.names:
                return name

    def number(self, node):
        if isinstance(node, self.a.IntegerLiteral) and 0 <= node.value <= 100000:
            return node.value
        raise Error("expected a static size or index up to 100000")

    def add(self, key, bits, initial):
        if len(self.cells) >= 100000:
            raise Error("too many classical variables")
        self.cells.append(key)
        self.types[key] = bits
        self.env[key] = initial

    def declaration(self, s):
        a = self.a
        if isinstance(s, a.Include):
            if s.filename != "stdgates.inc":
                raise Error("only stdgates.inc is supported")
            return True
        if isinstance(s, a.QubitDeclaration):
            name = s.qubit.name
            self.label(name)
            count = 1 if s.size is None else self.number(s.size)
            start = sum(map(len, self.wires.values()))
            if not count or start+count > 100000:
                raise Error("invalid qubit count")
            self.wires[name] = range(start, start+count)
            return True
        io = isinstance(s, a.IODeclaration)
        if not io and not isinstance(s, a.ClassicalDeclaration):
            return False
        name = s.identifier.name
        self.label(name)
        ty = s.type
        kind = s.io_identifier.name if io else None
        if kind == "input":
            original = name
            meta = re.search(r'//\s*(".*")\s*$', self.lines[s.span.start_line-1])
            if meta:
                original = json.loads(meta[1])
            if isinstance(ty, a.FloatType) and self.number(ty.size) == 64:
                self.angles[name] = self.aliases.get(name, original)
                return True
            if isinstance(ty, a.UintType):
                bits = self.number(ty.size)
                if not 1 <= bits <= 64:
                    raise Error("expected 1 to 64 input bits")
                self.widths[original] = bits
            elif isinstance(ty, a.BoolType):
                bits = 0
            else:
                raise Error("expected a bool or unsigned input")
            self.names.add(original)
            self.inputs.append(dict(name=original, type="Nat" if bits else "Bool"))
            self.add(name, bits, dict(ref=original))
            return True
        if isinstance(ty, a.BitType):
            count = 1 if ty.size is None else self.number(ty.size)
            if not count:
                raise Error("empty bit register")
            cells = [(name, i) for i in range(count)]
            self.bits[name] = cells
            for x in cells:
                self.add(x, 0, value(False))
            if kind == "output" or (self.qpy and name == OUT):
                self.outputs.append(dict(name=name, width=count))
        elif not io and (isinstance(ty, a.BoolType) or
                         isinstance(ty, a.UintType) and self.number(ty.size) == 64):
            nat = isinstance(ty, a.UintType)
            self.add(name, 64 if nat else 0, value(0 if nat else False))
        else:
            raise Error("expected bit output, bool or uint[64] local")
        if not io and s.init_expression is not None:
            key = self.cell(s.identifier)
            if not isinstance(s.init_expression, (a.BooleanLiteral, a.IntegerLiteral, a.Cast)):
                raise Error("expected literal initializer")
            rhs, bits = self.expr(s.init_expression)
            if bool(bits) != bool(self.types[key]):
                raise Error("initializer type mismatch")
            self.env[key] = rhs
        return True

    def cell(self, node, wire=False):
        a = self.a
        idx = None
        if isinstance(node, a.IndexedIdentifier) and len(node.indices) == 1 and len(node.indices[0]) == 1:
            idx = self.number(node.indices[0][0])
            node = node.name
        if isinstance(node, a.IndexExpression) and len(node.index) == 1:
            idx = self.number(node.index[0])
            node = node.collection
        if not isinstance(node, a.Identifier):
            raise Error("expected single indexed operand")
        k = node.name
        if not wire and k in self.types and idx is None:
            return k
        items = (self.wires if wire else self.bits).get(k, ())
        if idx is None and len(items) == 1:
            idx = 0
        if idx is None or idx >= len(items):
            raise Error(f"unknown or out-of-range operand {k}")
        return items[idx]

    def start(self, block):
        self.block = block
        self.env = {k: dict(ref=p["name"]) for k, p in zip(self.cells, block["params"], strict=True)}

    def new(self):
        self.cost += len(self.cells)+1
        if self.cost > 400000:
            raise Error("structured control graph exceeds import limit")
        params = [dict(name=self.fresh(), type="Nat" if self.types[k] else "Bool") for k in self.cells]
        b = dict(id=len(self.blocks), params=params, ops=[])
        self.blocks.append(b)
        return b

    def edge(self, target):
        return dict(target=target["id"], args=[self.env[k] for k in self.cells])

    def op(self, name, *args):
        out = self.fresh()
        self.block["ops"].append(dict(op=name, args=list(args), out=out))
        return dict(ref=out)

    def expr(self, x, safe_sub=None):
        a = self.a
        if isinstance(x, (a.IntegerLiteral, a.BooleanLiteral)):
            return value(x.value), 64 if isinstance(x, a.IntegerLiteral) else 0
        if isinstance(x, (a.Identifier, a.IndexExpression)):
            k = self.cell(x)
            return self.env[k], self.types[k]
        if isinstance(x, a.Cast):
            v, n = self.expr(x.argument)
            if n and isinstance(x.type, a.UintType) and self.number(x.type.size) == 64:
                return v, 64
            if not n and (isinstance(x.type, a.BoolType) or
                          isinstance(x.type, a.BitType) and x.type.size is None):
                return v, 0
            raise Error("unsupported narrowing or bit cast")
        if isinstance(x, a.UnaryExpression) and x.op.name == "!":
            v = self.condition(x.expression)
            return self.op("not", v), 0
        if isinstance(x, a.BinaryExpression):
            l, n = self.expr(x.lhs)
            r, m = self.expr(x.rhs)
            name = x.op.name
            if name in ("==", "!=") and bool(n) == bool(m):
                v = self.op("eq", l, r)
                return (v if name == "==" else self.op("not", v)), 0
            if name == "<" and n and m:
                return self.op("lt", l, r), 0
            if name in ("&&", "||") and not n and not m:
                return self.op("and" if name == "&&" else "or", l, r), 0
            if name in ("+", "-", "*") and n == m == 64:
                if name == "-" and safe_sub != (l, r):
                    raise Error("unsigned subtraction needs an explicit underflow guard")
                return self.op({"+": "add", "-": "sub", "*": "mul"}[name], l, r), 64
        raise Error(f"unsupported expression {type(x).__name__}")

    def condition(self, node):
        v, bits = self.expr(node)
        if bits:
            raise Error("expected boolean test")
        return v

    def sequence(self, nodes, safe_sub=None):
        for s in nodes:
            try:
                self.statement(s, safe_sub)
                # The guard names refer to values in the original frame.
                safe_sub = None
            except Error as exc:
                raise Error(f"line {s.span.start_line}: {exc}") from exc

    def statement(self, s, safe_sub):
        a = self.a
        ops = self.block["ops"]
        if isinstance(s, a.ClassicalAssignment) and s.op.name == "=":
            k = self.cell(s.lvalue)
            if k in self.readonly:
                raise Error("cannot assign to an input")
            rhs, bits = self.expr(s.rvalue, safe_sub)
            if bool(bits) != bool(self.types[k]):
                raise Error("assignment type mismatch")
            self.env[k] = rhs
        elif isinstance(s, a.QuantumMeasurementStatement):
            k = self.cell(s.target)
            if k in self.readonly or self.types[k]:
                raise Error("expected writable measurement bit")
            out = self.fresh()
            ops.append(dict(op="measure", wire=self.cell(s.measure.qubit, True), out=out))
            self.env[k] = dict(ref=out)
        elif isinstance(s, a.QuantumReset):
            ops.append(dict(op="reset", wire=self.cell(s.qubits, True)))
        elif isinstance(s, a.QuantumBarrier):
            ops.append(dict(op="barrier", wires=[self.cell(q, True) for q in s.qubits]))
        elif isinstance(s, (a.QuantumGate, a.QuantumPhase)):
            from .qasm_static import value as angle, normalize, render
            if s.modifiers or getattr(s, "duration", None):
                raise Error("unsupported gate modifier")
            phase = isinstance(s, a.QuantumPhase)
            name = "gphase" if phase else s.name.name
            args = [angle(x, {}, self.lines)[0] for x in ([s.argument] if phase else s.arguments)]
            wires = [self.cell(q, True) for q in s.qubits]
            for gate, qs, xs in normalize(name, wires, args, self.qpy):
                angles = [render({self.angles.get(k, k): v for k, v in x.items()}) for x in xs]
                ops.append(dict(op="gate", name=gate, wires=qs, angles=angles))
        elif isinstance(s, a.BranchingStatement):
            cond = self.condition(s.condition)
            yes, no, end = self.new(), self.new(), self.new()
            self.block["term"] = dict(op="br", cond=cond, one=self.edge(yes), zero=self.edge(no))
            self.start(yes)
            self.sequence(s.if_block)
            self.block["term"] = dict(op="jump", edge=self.edge(end))
            self.start(no)
            test = s.condition
            guard = None
            if isinstance(test, a.BinaryExpression) and test.op.name == "<":
                guard = (self.expr(test.lhs)[0], self.expr(test.rhs)[0])
            self.sequence(s.else_block, guard)
            self.block["term"] = dict(op="jump", edge=self.edge(end))
            self.start(end)
        elif isinstance(s, a.WhileLoop):
            head, body, end = self.new(), self.new(), self.new()
            self.block["term"] = dict(op="jump", edge=self.edge(head))
            self.start(head)
            test = self.condition(s.while_condition)
            self.block["term"] = dict(op="br", cond=test, one=self.edge(body), zero=self.edge(end))
            self.start(body)
            self.sequence(s.block)
            self.block["term"] = dict(op="jump", edge=self.edge(head))
            self.start(end)
        else:
            raise Error(f"unsupported statement {type(s).__name__}")

    def build(self, text):
        from .qiskit_io import parse_qasm
        from .control_opt import _dead
        tree = parse_qasm(text)
        if tree.version not in ("3", "3.0", "3.1"):
            raise Error("expected OPENQASM 3")
        self.aliases = {}
        for key, payload in re.findall(r"^// llvqm\.(params|registers) (.+)$", text, re.M):
            if key == "registers":
                self.registers = json.loads(payload)
            else:
                self.aliases = json.loads(payload)
        self.readonly = set()
        self.block = dict(id=0, params=self.inputs, ops=[])
        self.blocks = [self.block]
        for i, s in enumerate(tree.statements):
            try:
                declaration = self.declaration(s)
            except Error as exc:
                raise Error(f"line {s.span.start_line}: {exc}") from exc
            if not declaration:
                self.sequence(tree.statements[i:])
                break
            if isinstance(s, self.a.IODeclaration) and s.io_identifier.name == "input":
                self.readonly.add(s.identifier.name)
        if not self.outputs and not self.qpy:
            self.outputs = [dict(name=k, width=len(v)) for k, v in self.bits.items() if k != TEMP]
        bits = [self.env[k] for reg in self.outputs for k in self.bits[reg["name"]]]
        self.block["term"] = dict(op="return", bits=bits)
        regs = self.outputs if self.registers is None else self.registers
        ir = program(sum(map(len, self.wires.values())), regs, self.blocks, self.inputs, self.angles.values())
        ir = check(ir, "--llqir2")
        # Arithmetic is exact only where no unsigned operation wraps.
        if any(op["op"] in ("add", "mul") for b in ir["blocks"] for op in b["ops"]):
            prepare_plan(ir, "qasm", (), {}, max(self.widths.values(), default=64))
        _dead(ir)
        return _guard_ports(check(ir, "--llqir2"), self.widths)


def import_control(data, fmt, *, filename="<input>"):
    """Decode bytes or text without loading source object files or LLVM code."""
    try:
        if isinstance(data, str):
            data = data.encode()
        if len(data) > 16*1024*1024:
            raise Error("input exceeds 16 MiB")
        if fmt == "qpy":
            from .qpy import decode
            text, registers = decode(data, TEMP, OUT, control=True)
            return Structured(text, registers, True).build(text)
        text = data.decode("utf-8")
        if fmt == "qasm":
            return Structured(text, None, False).build(text)
        if fmt == "qir":
            from .control_qir import parse_control
            return parse_control(text)
        raise Error("choose qasm, qpy or qir for control import")
    except ImportError as e:
        raise Error(f"{filename}: missing optional dependency {e.name} for {fmt}") from e
    except (Error, ValueError, AttributeError, KeyError, IndexError, TypeError, OverflowError, RecursionError) as e:
        raise Error(f"{filename}: {fmt} control import: {e}") from e
