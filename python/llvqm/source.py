"""Regenerate an editable specialized Lean circuit (public bits in register order)."""
import json
from .core import Error, width


def string(text):
    return json.dumps(text, ensure_ascii=False)


def vector(items):
    return "[" + ", ".join(items) + "]"


def render(ir):
    n = width(ir)
    lines = ["llq 1", "", f"def specialized : Circuit (Vector Bool {n}) := do"]
    for q in range(ir["qubits"]):
        lines.append(f"  let q{q} ← qubit")
    count = 0

    def write(index, indent):
        nonlocal count
        count += 1
        if count > 65536:
            raise Error("DSL expansion exceeds 65536 blocks")
        b = ir["blocks"][index]
        ops = b["ops"]
        # A whole terminal vector remains linear on recompilation.
        bulk = (n and b["test"] == -1 and len(ops) >= n and
                all(o["name"] == "measure" for o in ops[-n:]) and
                [o["slot"] for o in ops[-n:]] == b["output"])
        for op in (ops[:-n] if bulk else ops):
            name = op["name"]
            wires = [f"q{i}" for i in op["wires"]]
            if name == "measure":
                stmt = f'let m{op["slot"]} ← measure {wires[0]}'
            elif name == "reset":
                stmt = f"reset {wires[0]}"
            elif name == "barrier":
                stmt = f"barrier {vector(wires)}"
            else:
                args = vector(map(string, op["angles"]))
                stmt = f"applyGate .{'u' if name == 'U' else name} {vector(wires)} {args}"
            lines.append(indent + stmt)
        if bulk:
            qs = vector(f'q{o["wires"][0]}' for o in ops[-n:])
            lines.append(indent + f"measureAll #v{qs}")
        elif b["test"] == -2:
            write(b["one"], indent)
        elif b["test"] >= 0:
            lines.append(indent + f'if m{b["test"]} then')
            write(b["one"], indent + "  ")
            lines.append(indent + "else")
            write(b["zero"], indent + "  ")
        else:
            vals = vector({-1: "false", -2: "true"}.get(i, f"m{i}") for i in b["output"])
            lines.append(indent + f"return #v{vals}")

    write(len(ir["blocks"]) - 1, "  ")
    regs = vector("⟨" + string(r["name"]) + ", " + str(r["width"]) + "⟩" for r in ir["registers"])
    c = ir["coefficients"]
    cfg = ["registers := some " + regs, "params := " + vector(map(string, ir["params"]))]
    if c["name"] is not None:
        syms = vector(f"({string(x)}, {k})" for x, k in c["symbols"])
        eqs = vector("⟨" + str(e["vars"]) + ", " + vector(map(string, e["lhs"])) + ", " +
                     vector(map(string, e["rhs"])) + "⟩" for e in c["equations"])
        cfg.append("coefficients := { name := some " + string(c["name"]) + ", features := " +
                   vector(map(string, c["features"])) + ", symbols := " + syms +
                   ", equations := " + eqs + ", hadamard := " + vector(map(string, c["hadamard"])) + " }")
    lines.extend(["", "#circuit specialized with { " + ", ".join(cfg) + " }"])
    return "\n".join(lines) + "\n"
