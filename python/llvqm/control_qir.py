"""LLQIR 2 to QIR 2 adaptive control flow with explicit SSA edge arguments."""
import json
from .control_export import _locals, _nat, _quantum
from .core import width
from .qir import RT, handle, qis


def _loop_flag(blocks):
    # Remove sinks to distinguish cycles from arbitrary block numbering.
    parents = {b["id"]: [] for b in blocks}
    pending = {}
    for b in blocks:
        t = b["term"]
        edges = [t[key] for key in ("edge", "one", "zero") if key in t]
        pending[b["id"]] = len(edges)
        for edge in edges:
            parents[edge["target"]].append(b["id"])
    todo = [i for i in pending if not pending[i]]
    while todo:
        for parent in parents[todo.pop()]:
            pending[parent] -= 1
            if pending[parent] == 0:
                todo.append(parent)
    # General CFGs may contain both iterations and conditional loops.
    return 3 if any(pending.values()) else 0


def render_qir(ir, inputs, *, interactive=False):
    blocks = ir["blocks"]
    ids = {b["id"]: i for i, b in enumerate(blocks)}
    types = [_locals(b) for b in blocks]
    names = [{k: f"%v{i}_{j}" for j, k in enumerate(ty)} for i, ty in enumerate(types)]
    count = width(ir)
    decl = {}
    incoming = [[] for _ in blocks]
    entry = ids[ir["entry"]]
    incoming[entry].append(("entry", [str(int(inputs[p["name"]])) for p in ir["inputs"]]))
    outputs = ["out", *(f"out{i}" for i in range(count))]
    code = ["; llvqm.registers " + json.dumps(ir["registers"])]
    for label in outputs:
        code.append(f'@{label} = internal constant [{len(label)+1} x i8] c"{label}\\00"')
    code += ["", "define i64 @main() #0 {", "entry:"]

    def call(key, args, dest=None):
        effect = " #1" if key in (qis("measure"), qis("reset")) else ""
        ret = "i1" if dest else "void"
        sig = ", ".join(a.split()[0] for a in args)
        decl[key] = f"declare {ret} @{key}({sig}){effect}"
        code.append("  " + (dest + " = " if dest else "") + f"call {ret} @{key}({', '.join(args)})")

    def read(i, arg):
        if "ref" in arg:
            return names[i][arg["ref"]]
        return arg["nat"] if "nat" in arg else str(int(arg["bool"]))

    # Distinct predecessor labels also cover two arms targeting the same
    # block with different values. LLVM phi reads are simultaneous.
    edges = []
    for i, b in enumerate(blocks):
        for key in ("edge", "one", "zero"):
            e = b["term"].get(key)
            if e is not None:
                j = ids[e["target"]]
                label = f'{e["via"]}{i}'
                incoming[j].append((label, [read(i, a) for a in e["args"]]))
                edges += [label + ":", f"  br label %b{j}"]

    call(RT+"initialize", ["ptr null"])
    code.append(f"  br label %b{entry}")
    results = 0
    returns = []
    failed = False
    for i, b in enumerate(blocks):
        code.append(f"b{i}:")
        for j, param in enumerate(b["params"]):
            ty = "i64" if param["type"] == "Nat" else "i1"
            args = ", ".join(f"[ {xs[j]}, %{pred} ]" for pred, xs in incoming[i])
            code.append(f'  {names[i][param["name"]]} = phi {ty} {args}')
        # Private ORC probes follow phi selection. Neither scratch LLVM
        # instructions nor edge labels consume a control step.
        for index, op in enumerate(b["ops"]):
            if interactive:
                call("llvqm_tick", [f"i64 {i}", f"i64 {index}"])
            kind = op["op"]
            if kind == "measure":
                call(qis("measure"), [handle(op["wire"]), handle(results)])
                call(RT+"read_result", [handle(results)], names[i][op["out"]])
                results += 1
            elif "out" not in op:
                gate, angles, wires = _quantum(op)
                if gate == "barrier":
                    gate += "_" + str(len(wires))
                call(qis(gate), [f"double {float(a):.17e}" for a in angles] + [handle(w) for w in wires])
            else:
                dest = names[i][op["out"]]
                args = op["args"]
                xs = [read(i, x) for x in args]
                ty = "i64" if _nat(args[-1], types[i]) else "i1"
                if kind == "xorTrue":
                    rhs = f"xor i1 {xs[0]}, true"
                elif kind == "mux":
                    rhs = f"select i1 {xs[0]}, {ty} {xs[1]}, {ty} {xs[2]}"
                elif kind == "minSub":
                    code.append(f"  {dest}_lt = icmp ult i64 {xs[0]}, {xs[1]}")
                    code.append(f"  {dest}_min = select i1 {dest}_lt, i64 {xs[0]}, i64 {xs[1]}")
                    rhs = f"sub i64 {xs[0]}, {dest}_min"
                else:
                    opcode = {"eq": "icmp eq", "lt": "icmp ult"}.get(kind, kind)
                    rhs = f"{opcode} {ty} {xs[0]}, {xs[1]}"
                code.append(f"  {dest} = {rhs}")
        t = b["term"]
        if interactive:
            call("llvqm_tick", [f"i64 {i}", f'i64 {len(b["ops"])}'])
            if t["op"] == "br":
                call("llvqm_branch", [f'i1 {read(i, t["cond"])}'])
        if t["op"] == "jump":
            code.append(f"  br label %edge{i}")
        elif t["op"] == "br":
            code.append(f'  br i1 {read(i, t["cond"])}, label %one{i}, label %zero{i}')
        elif t["op"] == "return":
            returns.append((i, [read(i, bit) for bit in t["bits"]]))
            code.append("  br label %success")
        else:
            failed = True
            code.append("  br label %failure")
    code += edges
    # Each recording sequence must be immediately followed by its ret.
    # A separate failure return avoids recording invented output bits.
    if failed:
        code += ["failure:", "  ret i64 1"]
    if returns:
        code.append("success:")
        for j in range(count):
            args = ", ".join(f"[ {bits[j]}, %b{i} ]" for i, bits in returns)
            code.append(f"  %bit{j} = phi i1 {args}")
        call(RT+"array_record_output", [f"i64 {count}", "ptr @out"])
        for j in range(count):
            call(RT+"bool_record_output", [f"i1 %bit{j}", f"ptr @out{j}"])
        code.append("  ret i64 0")
    multiple_returns = "true" if failed and returns else "false"
    code += ["}", "", *decl.values(), "",
             'attributes #0 = { "entry_point" "qir_profiles"="adaptive_profile" '
             f'"output_labeling_schema"="llvqm" "required_num_qubits"="{ir["qubits"]}" '
             f'"required_num_results"="{results}" }}', 'attributes #1 = { "irreversible" }',
             '!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6, !7, !8}',
             '!0 = !{i32 1, !"qir_major_version", i32 2}',
             '!1 = !{i32 7, !"qir_minor_version", i32 0}',
             '!2 = !{i32 1, !"dynamic_qubit_management", i1 false}',
             '!3 = !{i32 1, !"dynamic_result_management", i1 false}',
             '!4 = !{i32 5, !"int_computations", !9}',
             f'!5 = !{{i32 1, !"backwards_branching", i2 {_loop_flag(blocks)}}}',
             f'!6 = !{{i32 1, !"multiple_return_points", i1 {multiple_returns}}}',
             '!7 = !{i32 1, !"multiple_target_branching", i1 false}',
             '!8 = !{i32 1, !"ir_functions", i1 false}',
             '!9 = !{!"i1", !"i64"}']
    return "\n".join(code) + "\n"
