"""Direct graph emission. No unfolding of a back edge or simulation of a shot."""
from contextlib import contextmanager
import io
import json

from .core import Error, check, width
from .qiskit_io import _qasm_gate, _qpy_gate, MAX_WIDTH, OUT, TEMP


def _nat(arg, types):
    return types[arg["ref"]] if "ref" in arg else "nat" in arg


def _locals(block):
    types = {p["name"]: p["type"] == "Nat" for p in block["params"]}
    for op in block["ops"]:
        if "out" in op:
            types[op["out"]] = (op["op"] in ("add", "mul", "guardSub", "minSub")
                                or op["op"] in ("choose", "mux") and _nat(op["args"][1], types))
    return types


def _quantum(op):
    if op["op"] == "gate":
        return op["name"], op["angles"], op["wires"]
    if op["op"] == "reset":
        return "reset", [], [op["wire"]]
    return "barrier", [], op["wires"]


def _structured(ir, inputs, writer):
    """Snapshot the dispatch label once per iteration and edge operands
    before any destination write. Self edges can permute their parameters."""
    ids = {b["id"]: i for i, b in enumerate(ir["blocks"])}
    halt = len(ids)
    ports = [writer.port(i, p, inputs) for i, p in enumerate(ir["inputs"])]
    pc = writer.var("pc", True)
    at = writer.var("at", True)
    frames = {}
    temps = {}
    for i, b in enumerate(ir["blocks"]):
        frames[b["id"]] = {name: writer.var(f"v{i}_{j}", nat)
                            for j, (name, nat) in enumerate(_locals(b).items())}
        temps[b["id"]] = [writer.var(f"t{i}_{j}", p["type"] == "Nat")
                          for j, p in enumerate(b["params"])]
    for p, value in zip(ir["inputs"], ports):
        writer.store(frames[ir["entry"]][p["name"]], value)
    writer.store(pc, writer.literal(ids[ir["entry"]]))
    with writer.loop(writer.binary("lt", pc, writer.literal(halt))):
        writer.store(at, pc)
        for i, b in enumerate(ir["blocks"]):
            local = frames[b["id"]]

            def read(arg):
                if "ref" in arg:
                    return local[arg["ref"]]
                return writer.literal(arg["bool"] if "bool" in arg else int(arg["nat"]))

            def jump(edge):
                if edge["via"] != "scratch":
                    raise Error("expected a staged edge")
                target = edge["target"]
                slots = temps[target]
                for slot, arg in zip(slots, edge["args"], strict=True):
                    writer.store(slot, read(arg))
                for slot, param in zip(slots, ir["blocks"][ids[target]]["params"]):
                    writer.store(frames[target][param["name"]], slot)
                writer.store(pc, writer.literal(ids[target]))

            with writer.branch(writer.binary("eq", at, writer.literal(i))):
                for op in b["ops"]:
                    name = op["op"]
                    if name == "measure":
                        writer.measure(op["wire"], local[op["out"]])
                    elif "out" not in op:
                        writer.gate(*_quantum(op))
                    else:
                        out = local[op["out"]]
                        args = [read(x) for x in op["args"]]
                        if name in ("choose", "guardSub"):
                            cond = args[0] if name == "choose" else writer.binary("lt", *args)
                            with writer.branch(cond) as other:
                                writer.store(out, args[1] if name == "choose" else writer.literal(0))
                            with other:
                                writer.store(out, args[2] if name == "choose" else writer.binary("sub", *args))
                        elif name == "not":
                            writer.store(out, writer.negate(args[0]))
                        else:
                            writer.store(out, writer.binary(name, *args))
                t = b["term"]
                if t["op"] == "jump":
                    jump(t["edge"])
                elif t["op"] == "br":
                    with writer.branch(read(t["cond"])) as other:
                        jump(t["one"])
                    with other:
                        jump(t["zero"])
                elif t["op"] == "return":
                    for j, bit in enumerate(t["bits"]):
                        writer.output(j, read(bit))
                    writer.store(pc, writer.literal(halt))
                else:
                    raise Error(f"block {b['id']}: unsupported control terminator")
    return writer.finish()


class StructuredText:
    def binary(self, name, a, b):
        op = {"lt": "<", "eq": "==", "and": "&&", "or": "||", "different": "!=",
              "add": "+", "sub": "-", "mul": "*"}[name]
        # Operands are literals or single variables. Conditions acquire
        # their parentheses in branch()/loop().
        return f"{a} {op} {b}"

    def negate(self, a):
        return f"!{a}"

    def store(self, dest, value):
        self.body.append(f"{self.pad}{dest} = {value};")

    @contextmanager
    def scope(self, label):
        self.body.append(self.pad + label + " {")
        self.pad += "  "
        yield self.scope("else")
        self.pad = self.pad[:-2]
        self.body.append(self.pad + "}")

    def branch(self, cond):
        return self.scope(f"if ({cond})")

    def loop(self, cond):
        return self.scope(f"while ({cond})")


class Qasm(StructuredText):
    def __init__(self, ir, version, bits):
        self.bits = bits
        self.head = [f"OPENQASM {version};", 'include "stdgates.inc";',
                     "// llvqm.registers " + json.dumps(ir["registers"])]
        self.symbols = {name: f"angle_{i}" for i, name in enumerate(ir["params"])}
        if self.symbols:
            self.head.append("// llvqm.params " + json.dumps({v: k for k, v in self.symbols.items()}))
            self.head.extend(f"input float[64] {v};" for v in self.symbols.values())
        self.body = []
        self.pad = ""
        if width(ir):
            self.body.append(f"output bit[{width(ir)}] {OUT};")
        if ir["qubits"]:
            self.body.extend([f"qubit[{ir['qubits']}] q;", f"bit {TEMP};"])

    def port(self, i, p, inputs):
        name = p["name"]
        nat = p["type"] == "Nat"
        if name in inputs:
            return self.literal(int(inputs[name]) if nat else inputs[name])
        wire = f"port{i}"
        ty = f"uint[{self.bits}]" if nat else "bool"
        self.head.append(f"input {ty} {wire}; // " + json.dumps(name))
        return f"uint[64]({wire})" if nat else wire

    def var(self, name, nat):
        self.body.append(("uint[64]" if nat else "bool") + f" {name};")
        return name

    def literal(self, v):
        return str(v).lower() if type(v) is bool else f"uint[64]({v})"

    def output(self, i, value):
        self.store(f"{OUT}[{i}]", f"bit({value})")

    def measure(self, q, dest):
        self.store(TEMP, f"measure q[{q}]")
        self.store(dest, f"bool({TEMP})")

    def gate(self, name, angles, wires):
        operands = [f"q[{q}]" for q in wires]
        if name in ("reset", "barrier"):
            self.body.append(self.pad + name + " " + ", ".join(operands) + ";")
        else:
            self.body.extend(self.pad + line for line in _qasm_gate(name, angles, operands, self.symbols))

    def finish(self):
        return ("\n".join(self.head + self.body) + "\n").encode()


class Qpy:
    def __init__(self, ir, bits):
        from qiskit import QuantumCircuit, ClassicalRegister
        from qiskit.circuit.classical import expr, types
        self.expr, self.types, self.bits = expr, types, bits
        if ir["qubits"] + width(ir) + 1 > MAX_WIDTH:
            raise Error("QPY circuit width limit exceeded")
        self.qc = QuantumCircuit(ir["qubits"])
        if ir["qubits"]:
            mem = ClassicalRegister(1, TEMP)
            self.qc.add_register(mem)
            self.scratch = mem[0]
        if width(ir):
            self.out = ClassicalRegister(width(ir), OUT)
            self.qc.add_register(self.out)
        self.qc.metadata = {"llvqm_registers": ir["registers"], "llvqm_inputs": {}}

    def port(self, i, p, inputs):
        name = p["name"]
        nat = p["type"] == "Nat"
        if name in inputs:
            return self.literal(int(inputs[name]) if nat else inputs[name])
        wire = f"port{i}"
        self.qc.metadata["llvqm_inputs"][wire] = name
        port = self.qc.add_input(wire, self.types.Uint(self.bits) if nat else self.types.Bool())
        return self.expr.cast(port, self.types.Uint(64)) if nat and self.bits < 64 else port

    def literal(self, value):
        return self.expr.lift(value, self.types.Bool() if type(value) is bool else self.types.Uint(64))

    def var(self, name, nat):
        return self.qc.add_var(name, self.literal(0 if nat else False))

    def binary(self, name, a, b):
        fn = {"lt": "less", "eq": "equal", "and": "logic_and", "or": "logic_or", "different": "not_equal"}
        return getattr(self.expr, fn.get(name, name))(a, b)

    def negate(self, a):
        return self.expr.logic_not(a)

    def store(self, dest, value):
        self.qc.store(dest, value)

    def output(self, i, value):
        self.store(self.out[i], value)

    def measure(self, q, dest):
        self.qc.measure(q, self.scratch)
        self.store(dest, self.scratch)

    def gate(self, name, angles, wires):
        _qpy_gate(self.qc, name, list(map(float, angles)), wires)

    def branch(self, cond):
        return self.qc.if_test(cond)

    def loop(self, cond):
        return self.qc.while_loop(cond)

    def finish(self):
        from qiskit import qpy
        buf = io.BytesIO()
        qpy.dump(self.qc, buf)
        # Read only our own freshly written bytes. Check nested captures and
        # the public layout before the caller can publish the payload.
        buf.seek(0)
        circuits = qpy.load(buf)
        if (len(circuits) != 1 or circuits[0].metadata != self.qc.metadata
                or circuits[0] != self.qc):
            raise Error("QPY readback differs from the control circuit")
        return buf.getvalue()


def prepare_plan(ir, target, bindings, inputs, input_bits=None):
    if inputs is None:
        inputs = {}
    if not isinstance(inputs, dict) or not all(isinstance(k, str) for k in inputs):
        raise Error("expected a JSON object of control inputs")
    if input_bits is not None and (type(input_bits) is not int or not 1 <= input_bits <= 64):
        raise Error("input bits must be between 1 and 64")
    if isinstance(bindings, dict):
        bindings = list(bindings.items())
    checked = check(dict(program=ir, inputs=inputs, inputBits=input_bits,
                         target=target, bindings=bindings), "--plan2")
    if checked["format"] != target:
        raise Error("control backend format mismatch")
    return checked, inputs


def render(ir, fmt, bindings, inputs, input_bits, version):
    target = "qir" if fmt == "ll" else fmt
    checked, inputs = prepare_plan(ir, target, bindings, inputs, input_bits)
    if target == "cudaq":
        from .cudaq import ControlKernel
        return _structured(checked, inputs, ControlKernel(checked, input_bits))
    if target == "qir":
        from .control_qir import render_qir
        return render_qir(checked, inputs).encode()
    if version not in ("3.0", "3.1"):
        raise Error("unsupported OpenQASM version")
    writer = Qasm(checked, version, input_bits) if fmt == "qasm" else Qpy(checked, input_bits)
    return _structured(checked, inputs, writer)
