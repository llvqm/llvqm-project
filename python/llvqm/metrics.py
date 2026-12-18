"""Control flow aware cost and physical gate-set checks."""
import math


def metrics(ir):
    depths = []
    gates = doubles = multi = measurements = 0
    for b in ir["blocks"]:
        times = [0] * ir["qubits"]
        for op in b["ops"]:
            wires = op["wires"]
            name = op["name"]
            end = max((times[q] for q in wires), default=0) + (name != "barrier")
            for q in wires:
                times[q] = end
            if name == "measure":
                measurements += 1
            elif name not in ("barrier", "reset"):
                gates += 1
                doubles += len(wires) == 2
                multi += len(wires) >= 2
        child = max(depths[b["one"]], depths[b["zero"]]) if b["test"] != -1 else 0
        depths.append(max(times, default=0) + child)
    return {"qubits": ir["qubits"], "blocks": len(depths), "gates": gates,
            "two_qubit": doubles, "multi_qubit": multi, "measurements": measurements,
            "path_depth_bound": depths[-1], "cost": gates + 2*multi + depths[-1]}


def check_isa(ir, isa):
    errors, unknown = [], []
    if ir["qubits"] > isa["qubits"]:
        errors.append("qubit count exceeds target")
    gates = isa["gates"]
    for i, b in enumerate(ir["blocks"]):
        if b["test"] >= 0 and not isa.get("feedback", False):
            errors.append(f"block {i}: feedback unsupported")
        for op in b["ops"]:
            if op["name"] == "barrier":
                continue
            name = op["name"]
            desc = f"{i}: {name} {op['wires']}"
            if name not in gates:
                errors.append(desc + " unsupported")
                continue
            allowed = gates[name]
            if allowed is None:
                unknown.append(desc + " undeclared placement")
                continue
            if allowed != "*" and op["wires"] not in allowed:
                errors.append(desc + " invalid placement")
            for arg, limits in zip(op["angles"], isa.get("bounds", {}).get(name, [])):
                if limits is None:
                    unknown.append(desc + " missing angle bound")
                    continue
                try:
                    x = float(arg)
                    if not math.isfinite(x) or not limits[0] <= x <= limits[1]:
                        errors.append(desc + " angle outside bounds")
                except ValueError:
                    unknown.append(desc + " unresolved angle")
    return dict(status=1 if errors else 3 if unknown else 0, violations=errors, undecided=unknown)
