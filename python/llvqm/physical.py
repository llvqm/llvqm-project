"""Extract physical instructions from OpenQASM. The exact checker lives in Lean."""
import json
from pathlib import Path
import sys

from .core import KERNEL, Error, compile_source, instruction, invoke, kernel, load
from .qiskit_io import angle, parse_qasm, read


def _inspect(target, rows):
    return json.loads(invoke([KERNEL, "--isa"], json.dumps(dict(target=target, rows=rows))))


def _unplaced(target):
    # Validate the ISA even when we cannot compare physical operands yet.
    report = _inspect(target, [])
    report.update(status=3, verdict="unverified", findings=[
        dict(line=1, instruction="placement", severity="unverified",
             message="logical circuit has no physical placement; supply OpenQASM with $0, $1, ...")])
    return report


def check_input(path, target, entry=None, fmt=None, paths=()):
    """Share validation and exit codes between verify and check-isa."""
    if isinstance(target, dict) and "llvqm_isa" not in target:
        from .metrics import check_isa
        return check_isa(load(path, entry, fmt, paths), target)
    # A physical checker traditionally accepts QASM on stdin and untyped files.
    suffix = Path(path).suffix[1:]
    if fmt is None and suffix in ("llq", "llqir", "ir", "json", "ll", "qir", "qpy"):
        fmt = suffix
    if fmt in (None, "qasm"):
        source = sys.stdin.read() if str(path) == "-" else Path(path).read_text()
        if fmt is None and str(path) == "-" and source.partition("\n")[0].strip() == "llq 1":
            compile_source(source, entry, path, paths)
            return _unplaced(target)
        if entry is not None:
            raise Error("--entry requires Lean DSL input")
        return check_physical(source, target)
    load(path, entry, fmt, paths)
    return _unplaced(target)


def check_physical(source, target):
    from openqasm3 import ast as a

    def wire(node):
        name = getattr(node, "name", "")
        if not isinstance(name, str) or not name.startswith("$") or not name[1:].isdigit():
            raise Error(f"line {node.span.start_line}: expected a physical wire like $0")
        return int(name[1:])

    rows = []
    lines = source.split("\n")

    sizes = {}
    unsupported = []

    def address(expr, line):
        if isinstance(expr, a.Identifier):
            if sizes.get(expr.name) != 1:
                raise Error(f"line {line}: expected a declared single bit")
            return expr.name, 0
        if isinstance(expr, a.IndexedIdentifier) and len(expr.indices) == 1:
            base, indices = expr.name, expr.indices[0]
        elif isinstance(expr, a.IndexExpression):
            base, indices = expr.collection, expr.index
        else:
            raise Error(f"line {line}: expected a single classical bit")
        if (not isinstance(base, a.Identifier) or not isinstance(indices, list)
                or len(indices) != 1 or not isinstance(indices[0], a.IntegerLiteral)):
            raise Error(f"line {line}: expected a literal bit index")
        index = indices[0].value
        if not 0 <= index < sizes.get(base.name, 0):
            raise Error(f"line {line}: undeclared or out-of-bounds bit {base.name}[{index}]")
        return base.name, index

    def visit(statements, known, depth=0):
        for s in statements:
            line = s.span.start_line
            if getattr(s, "annotations", None):
                raise Error(f"line {line}: unsupported physical annotation")
            if isinstance(s, a.Include) and s.filename == "stdgates.inc" and not depth:
                continue
            if isinstance(s, a.QuantumGateDefinition):
                raise Error(f"line {line}: gate definitions are not physical ISA instructions")
            if (isinstance(s, a.ClassicalDeclaration) and isinstance(s.type, a.BitType)
                    and s.init_expression is None and not depth):
                size = s.type.size
                name = s.identifier.name
                if name in sizes or (size is not None and
                                     (not isinstance(size, a.IntegerLiteral) or size.value < 1)):
                    raise Error(f"line {line}: invalid bit declaration {name}")
                sizes[name] = size.value if size is not None else 1
                continue
            if isinstance(s, a.BranchingStatement):
                cond = s.condition
                comparison = isinstance(cond, a.BinaryExpression) and cond.op.name in ("==", "!=")
                if comparison:
                    cond = cond.lhs
                if isinstance(cond, a.UnaryExpression) and cond.op.name == "!":
                    cond = cond.expression
                size = sizes.get(cond.name, 0) if isinstance(cond, a.Identifier) else 0
                if size > 1 and comparison and isinstance(s.condition.rhs, a.IntegerLiteral):
                    if s.condition.rhs.value.bit_length() > size:
                        raise Error(f"line {line}: comparison value exceeds register width")
                    if sum(name == cond.name for name, _ in known) != size:
                        raise Error(f"line {line}: uninitialized condition bit")
                    unsupported.append(dict(line=line, instruction="if_else", severity="unverified",
                                            message="multi-bit register comparison is unverified"))
                elif comparison and (not isinstance(s.condition.rhs, (a.BooleanLiteral, a.IntegerLiteral))
                                     or s.condition.rhs.value not in (0, 1)):
                    raise Error(f"line {line}: expected a one-bit comparison")
                elif address(cond, line) not in known:
                    raise Error(f"line {line}: uninitialized condition bit")
                rows.append(dict(line=line, op=instruction("if_else"), depth=depth))
                left = visit(s.if_block, known.copy(), depth+1)
                right = visit(s.else_block, known.copy(), depth+1)
                known = left & right
                continue
            if isinstance(s, a.QuantumMeasurementStatement):
                if not isinstance(s.measure, a.QuantumMeasurement):
                    raise Error(f"line {line}: expected a measure expression")
                if s.target is not None:
                    known.add(address(s.target, line))
                op = instruction("measure", wire(s.measure.qubit))
            elif isinstance(s,a.QuantumBarrier):
                op = instruction("barrier", *map(wire, s.qubits))
            elif isinstance(s,a.QuantumReset):
                op = instruction("reset", wire(s.qubits))
            elif isinstance(s,a.QuantumGate) and not s.modifiers and not s.duration:
                if s.name.name == "if_else":
                    raise Error(f"line {line}: if_else is reserved for branch instructions")
                op = instruction(s.name.name, *map(wire, s.qubits), angles=[angle(x,lines) for x in s.arguments])
            else:
                raise Error(f"line {line}: unsupported physical statement {type(s).__name__}")
            rows.append(dict(line=line, op=op, depth=depth))
        return known

    statements = parse_qasm(source).statements
    if any(isinstance(s, a.QubitDeclaration) for s in statements):
        kernel(read(source.encode(), "qasm"))
        return _unplaced(target)
    # The native writer may materialize ordered output bits at a return.
    # Parse the complete register layout and send each store to the checker.
    def stores(body):
        return any(isinstance(s, a.ClassicalAssignment)
                   or (isinstance(s, a.BranchingStatement)
                       and (stores(s.if_block) or stores(s.else_block))) for s in body)

    if stores(statements) and any(isinstance(s, a.ClassicalDeclaration)
                                  and s.identifier.name == "llvqm_out" for s in statements):
        from .kingston import decode_rows
        return _inspect(target, decode_rows(source.encode()))
    visit(statements, set())
    report = _inspect(target, rows)
    report["findings"].extend(unsupported)
    if unsupported and report["status"] == 0:
        report.update(status=3, verdict="unverified")
    return report
