"""Extract physical instructions from OpenQASM. The exact checker lives in Lean."""
import json
from pathlib import Path
import sys

from .core import KERNEL, Error, compile_source, instruction, invoke, kernel, load
from .qiskit_io import angle, read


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
    import openqasm3
    from openqasm3 import ast as a

    def wire(node):
        name = getattr(node, "name", "")
        if not isinstance(name, str) or not name.startswith("$") or not name[1:].isdigit():
            raise Error(f"line {node.span.start_line}: expected a physical wire like $0")
        return int(name[1:])

    rows = []
    lines = source.splitlines()

    def visit(statements, depth=0):
        for s in statements:
            line = s.span.start_line
            if isinstance(s, (a.Include, a.QuantumGateDefinition)):
                continue
            if isinstance(s,a.ClassicalDeclaration) and isinstance(s.type,a.BitType) and not s.init_expression:
                continue
            if isinstance(s,a.BranchingStatement):
                rows.append(dict(line=line, op=instruction("if_else"), depth=depth))
                visit(s.if_block, depth+1)
                visit(s.else_block, depth+1)
                continue
            if isinstance(s,a.QuantumMeasurementStatement):
                op = instruction("measure", wire(s.measure.qubit))
            elif isinstance(s,a.QuantumBarrier):
                op = instruction("barrier", *map(wire, s.qubits))
            elif isinstance(s,a.QuantumReset):
                op = instruction("reset", wire(s.qubits))
            elif isinstance(s,a.QuantumGate) and not s.modifiers and not s.duration:
                op = instruction(s.name.name, *map(wire, s.qubits), angles=[angle(x,lines) for x in s.arguments])
            else:
                raise Error(f"line {line}: unsupported physical statement {type(s).__name__}")
            rows.append(dict(line=line, op=op, depth=depth))

    try:
        statements = openqasm3.parse(source).statements
    except openqasm3.parser.QASM3ParsingError as e:
        raise Error(f"invalid OpenQASM: {e}") from e
    if any(isinstance(s, a.QubitDeclaration) for s in statements):
        kernel(read(source.encode(), "qasm"))
        return _unplaced(target)
    # The native writer may materialize ordered output bits at a return.
    # Parse the complete classical subset before treating those stores as
    # non-quantum instructions. Keep other physical dialects unchanged.
    def stores(body):
        return any(isinstance(s, a.ClassicalAssignment)
                   or (isinstance(s, a.BranchingStatement)
                       and (stores(s.if_block) or stores(s.else_block))) for s in body)

    if stores(statements) and any(isinstance(s, a.ClassicalDeclaration)
                                  and s.identifier.name == "llvqm_out" for s in statements):
        from .kingston import decode_rows
        return _inspect(target, decode_rows(source.encode()))
    visit(statements)
    return _inspect(target, rows)
