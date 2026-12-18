"""Extract physical instructions from OpenQASM. The exact checker lives in Lean."""
import json
from .core import KERNEL, Error, instruction, invoke
from .qiskit_io import angle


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

    def visit(statements):
        for s in statements:
            line = s.span.start_line
            if isinstance(s, (a.Include, a.QuantumGateDefinition)):
                continue
            if isinstance(s,a.ClassicalDeclaration) and isinstance(s.type,a.BitType) and not s.init_expression:
                continue
            if isinstance(s,a.BranchingStatement):
                rows.append(dict(line=line, op=instruction("if_else")))
                visit(s.if_block)
                visit(s.else_block)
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
            rows.append(dict(line=line, op=op))

    visit(openqasm3.parse(source).statements)
    return json.loads(invoke([KERNEL, "--isa"], json.dumps(dict(target=target, rows=rows))))
