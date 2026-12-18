"""Regenerate an editable specialized Lean circuit (public bits in register order)."""
import json
from .core import Error, width

CHUNK = 64


def string(text):
    return json.dumps(text, ensure_ascii=False)


def list_literal(items):
    return "[" + ", ".join(items) + "]"


def vector_literal(items, element_type):
    # Keep each literal small enough for Lean's default elaboration depth.
    if len(items) <= CHUNK:
        return "#v" + list_literal(items)
    # Each operand of ++ needs a known type, even a chunk of only fixed bits.
    chunks = (f"(#v{list_literal(items[i:i+CHUNK])} : Vector {element_type} _)"
              for i in range(0, len(items), CHUNK))
    return "(" + " ++ ".join(chunks) + ")"


def bit_value(slot):
    return {-1: "false", -2: "true"}.get(slot, f"m{slot}")


def terminal_readout(measurements, output, qubits):
    # Wire order determines which sample each measurement consumes. Only
    # permute references to the results, including repeated or omitted bits.
    ids = [op["wires"][0] for op in measurements]
    # For wide vectors, prove the literal bounds directly to save elaboration work.
    proof = "'(by decide)" if max(len(ids), len(output)) > CHUNK else ""
    wires = "qs"
    if len(ids) != qubits or ids != list(range(qubits)):
        wires = vector_literal([f"qs[{i}]{proof}" for i in ids], "Qubit")
    positions = {op["slot"]: i for i, op in enumerate(measurements)}
    if list(positions) == output:
        return f"measureAll {wires}"
    if list(reversed(positions)) == output:
        return f"measureWith {wires} Vector.reverse"
    bits = [f"bits[{positions[i]}]{proof}" if i in positions else f".fixed {bit_value(i)}"
            for i in output]
    arg = "bits" if any(i in positions for i in output) else "_"
    layout = vector_literal(bits, f"(LLVQM.ReadoutBit {len(ids)})")
    return f"measureWith {wires} fun {arg} => {layout}"


def render(ir):
    n = width(ir)
    lines = ["llq 1", "", f"def specialized : Circuit (Vector Bool {n}) := do"]
    if ir["qubits"]:
        lines.append(f'  let qs ← (Vector.range {ir["qubits"]}).mapM fun _ => qubit')
    count = 0

    def write(index, indent):
        nonlocal count
        # A terminal measurement sequence can cross unconditional jumps.
        ops = []
        while True:
            count += 1
            if count > 65536:
                raise Error("DSL expansion exceeds 65536 blocks")
            b = ir["blocks"][index]
            ops.extend(b["ops"])
            if b["test"] != -2:
                break
            index = b["one"]
        end = len(ops)
        if b["test"] == -1:
            while end and ops[end - 1]["name"] == "measure":
                end -= 1
        for op in ops[:end]:
            name = op["name"]
            wires = [f"qs[{i}]" for i in op["wires"]]
            if name == "measure":
                stmt = f'let m{op["slot"]} ← measure {wires[0]}'
            elif name == "reset":
                stmt = f"reset {wires[0]}"
            elif name == "barrier":
                stmt = f"barrier {list_literal(wires)}"
            else:
                args = list_literal(map(string, op["angles"]))
                stmt = f"applyGate .{'u' if name == 'U' else name} {list_literal(wires)} {args}"
            lines.append(indent + stmt)
        if end < len(ops):
            lines.append(indent + terminal_readout(ops[end:], b["output"], ir["qubits"]))
        elif b["test"] >= 0:
            lines.append(indent + f'if m{b["test"]} then')
            write(b["one"], indent + "  ")
            lines.append(indent + "else")
            write(b["zero"], indent + "  ")
        else:
            vals = vector_literal([bit_value(i) for i in b["output"]], "Bool")
            lines.append(indent + "return " + vals)

    write(len(ir["blocks"]) - 1, "  ")
    regs = list_literal("⟨" + string(r["name"]) + ", " + str(r["width"]) + "⟩" for r in ir["registers"])
    c = ir["coefficients"]
    cfg = ["registers := some " + regs, "params := " + list_literal(map(string, ir["params"]))]
    if c["name"] is not None:
        syms = list_literal(f"({string(x)}, {k})" for x, k in c["symbols"])
        eqs = list_literal("⟨" + str(e["vars"]) + ", " + list_literal(map(string, e["lhs"])) + ", " +
                           list_literal(map(string, e["rhs"])) + "⟩" for e in c["equations"])
        cfg.append("coefficients := { name := some " + string(c["name"]) + ", features := " +
                   list_literal(map(string, c["features"])) + ", symbols := " + syms +
                   ", equations := " + eqs + ", hadamard := " + list_literal(map(string, c["hadamard"])) + " }")
    lines.extend(["", "#circuit specialized with { " + ", ".join(cfg) + " }"])
    return "\n".join(lines) + "\n"
