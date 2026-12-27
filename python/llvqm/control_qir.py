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


def parse_control(text):
    """Read a single static-resource adaptive entry. LLVM text is never
    assembled, linked or executed. Only checked LLVQM data leaves here."""
    import re
    from collections import defaultdict, deque
    from .core import Error, check
    from .control_import import program, value
    from .control_export import prepare_plan
    from .qir import QIS, ALIASES, pointer, _double_angle

    name = r"[A-Za-z0-9_.$-]+"
    val = rf"(?:%{name}|true|false|[0-9]+)"
    ty = r"(i1|i64)"
    if re.findall(r'"qir_profiles"="([^"]*)"', text) != ["adaptive_profile"] or not re.search(
            r'!"qir_major_version",\s*i32 2\b', text):
        raise Error("expected adaptive QIR 2")
    if re.search(r'!"dynamic_(qubit|result)_management",\s*i1 (true|1)\b', text):
        raise Error("dynamic resources are unsupported")

    def resource(kind):
        sizes = re.findall(r'"required_num_' + kind + r'"="([0-9]+)"', text)
        if len(sizes) != 1 or int(sizes[0]) > 100000:
            raise Error(f"invalid QIR {kind} count")
        return int(sizes[0])

    qubits, results = resource("qubits"), resource("results")
    header = re.search(r"^; llvqm\.registers (.+)$", text, re.M)
    layout = json.loads(header[1]) if header else None
    labels, blocks, phis, preds = {}, [], [], defaultdict(set)
    defs, types, local, needs = {}, {}, [], []
    line_no, label, active, done = 0, None, False, False
    count, initialized = None, False
    inverse = {v: k for k, v in ALIASES.items()}

    def error(msg):
        raise Error(f"block {label}, line {line_no}: {msg}")

    def arg(x, t):
        if x.startswith("%"):
            if types.setdefault(x, t) != t:
                error(f"inconsistent type of {x}")
            return dict(ref=defs.setdefault(x, f"v{len(defs)}"))
        if t == "i1" and x in ("true", "false", "1", "0"):
            return value(x in ("1", "true"))
        if t == "i64" and x.isdecimal():
            return value(int(x))
        error(f"invalid {t} operand {x}")

    def define(x, t):
        dest = arg(x, t)["ref"]
        if dest in defined:
            error(f"duplicate SSA value {x}")
        defined.add(dest)
        local[-1].add(dest)
        return dest

    def target(dst):
        preds[dst].add(label)
        return dict(target=dst, args=[])

    defined = set()
    for line_no, raw in enumerate(text.splitlines(), 1):
        line = raw.partition(";")[0].strip()
        if not line:
            continue
        if not active:
            if match := re.fullmatch(rf"define (i64|void) @{name}\(\) #\d+ \{{", line):
                if done:
                    error("expected a single entry")
                active, ret = True, match[1]
            elif not line.startswith(("!", "attributes ", "declare ", "source_filename ", "target ")) and not (
                    re.fullmatch(rf'@{name} = internal constant \[\d+ x i8\] c"[^"]*"', line)):
                error("unsupported module item")
            continue
        if line == "}" or re.fullmatch(name + ":", line):
            if label is not None and "term" not in b:
                error("missing terminator")
            if line == "}":
                active, done = False, True
                continue
            label = line[:-1]
            if label in labels:
                error("duplicate label")
            labels[label] = len(blocks)
            ops, recorded, pending, recording = [], [], None, None
            tests, minima = {}, {}
            b = dict(id=len(blocks), params=[], ops=ops)
            blocks.append(b)
            phis.append([])
            local.append(set())
            needs.append(set())
            continue
        if label is None or "term" in b:
            error("instruction outside block or after terminator")
        if pending is not None and not re.fullmatch(
                rf"%{name} = call i1 @{RT}read_result\(.*\)", line):
            error("measurement requires immediate read_result")
        if recording is not None and not (line.startswith("ret ") or
                                           line.startswith(f"call void @{RT}bool_record_output(")):
            error("expected terminal output records")
        if m := re.fullmatch(rf"(%{name}) = phi {ty} (.+)", line):
            if ops or initialized and len(blocks) == 1:
                error("phi after instruction")
            dest = define(m[1], m[2])
            row = {}
            for part in re.split(r"\]\s*,\s*\[", m[3].removeprefix("[").removesuffix("]")):
                f = re.fullmatch(rf"\s*({val}),\s*%({name})\s*", part)
                if not f or f[2] in row or not (m[3].startswith("[") and m[3].endswith("]")):
                    error("malformed phi")
                row[f[2]] = arg(f[1], m[2])
            phis[-1].append((dest, row))
        elif m := re.fullmatch(rf"br label %({name})", line):
            b["term"] = dict(op="jump", edge=target(m[1]))
        elif m := re.fullmatch(rf"br i1 ({val}), label %({name}), label %({name})", line):
            b["term"] = dict(op="br", cond=arg(m[1], "i1"), one=target(m[2]), zero=target(m[3]))
        elif line in ("ret i64 0", "ret void", "ret i64 1"):
            if line.split()[1] != ret or recording is not None and recording != len(recorded):
                error("inconsistent return or output count")
            if line.endswith(" 1"):
                if recording is not None:
                    error("recorded output on failure")
                b["term"] = dict(op="fail", message="QIR entry returned 1")
            else:
                if count is not None and count != len(recorded):
                    error("inconsistent result widths")
                count = len(recorded)
                b["term"] = dict(op="return", bits=recorded)
        elif m := re.fullmatch(rf"(?:(%{name}) = )?call (void|i1) @({name})\((.*)\)", line):
            dest, kind, fn, raw_args = m.groups()
            args = raw_args.split(", ") if raw_args else []
            if fn == RT+"read_result":
                if not dest or kind != "i1" or pending is None or args != [pending[1]]:
                    error("unmatched result read")
                ops.append(dict(op="measure", wire=pending[0], out=define(dest, "i1")))
                pending = None
            elif dest or kind != "void":
                error("unexpected call result")
            elif fn == RT+"initialize" and args == ["ptr null"]:
                if initialized or len(blocks) != 1 or ops:
                    error("unexpected initialization")
                initialized = True
            elif fn in (RT+"array_record_output", RT+"bool_record_output"):
                if len(args) != 2 or not re.fullmatch(rf"ptr (?:@{name}|null)", args[1]):
                    error("invalid output arguments")
                if fn == RT+"array_record_output":
                    if recording is not None or not re.fullmatch(r"i64 [0-9]+", args[0]):
                        error("expected one array")
                    recording = int(args[0][4:])
                elif recording is not None and re.fullmatch(rf"i1 {val}", args[0]):
                    recorded.append(arg(args[0][3:], "i1"))
                else:
                    error("invalid bool output")
            elif fn.startswith(QIS):
                suf = fn[len(QIS):]
                gate = inverse.get(suf.removesuffix("__body"), suf.removesuffix("__body"))
                if fn != qis(gate):
                    error("unsupported QIS specialization")
                if gate == "measure":
                    if len(args) != 2 or pointer(args[1]) >= results:
                        error("invalid result handle")
                    pending = pointer(args[0]), args[1]
                    continue
                angles = []
                while args and args[0].startswith("double "):
                    angles.append(_double_angle(args.pop(0)[7:]))
                qs = list(map(pointer, args))
                if gate == "reset" and len(qs) == 1 and not angles:
                    ops.append(dict(op="reset", wire=qs[0]))
                elif gate == f"barrier_{len(qs)}" and not angles:
                    ops.append(dict(op="barrier", wires=qs))
                else:
                    ops.append(dict(op="gate", name=gate, angles=angles, wires=qs))
            else:
                error(f"unsupported call @{fn}")
        elif m := re.fullmatch(rf"(%{name}) = (icmp eq|icmp ult|and|or|xor|add|mul|sub) {ty} ({val}), ({val})", line):
            out, op, t, lhs, rhs = m.groups()
            if op not in ("icmp eq",) and (t == "i1") != (op in ("and", "or", "xor")):
                error("unsupported arithmetic width")
            if op == "icmp ult":
                tests[out] = (lhs, rhs)
            if op == "sub":
                if lhs != minima.get(rhs) and not (lhs.isdecimal() and rhs.isdecimal() and int(lhs) >= int(rhs)):
                    error("sub requires a checked unsigned minimum")
            op = {"icmp eq": "eq", "icmp ult": "lt"}.get(op, op)
            ops.append(dict(op=op, out=define(out, "i1" if op in ("eq", "lt") else t),
                            args=[arg(lhs, t), arg(rhs, t)]))
        elif m := re.fullmatch(rf"(%{name}) = select i1 ({val}), {ty} ({val}), \3 ({val})", line):
            out, cond, t, lhs, rhs = m.groups()
            if tests.get(cond) == (lhs, rhs):
                minima[out] = lhs
            ops.append(dict(op="select", out=define(out, t),
                            args=[arg(cond, "i1"), arg(lhs, t), arg(rhs, t)]))
        else:
            error(f"unsupported instruction {line[:90]}")

    if not done or not blocks or preds[next(iter(labels))] or set(defs.values()) != defined:
        error("incomplete entry, entry back edge or undefined SSA value")
    # Convert ordinary cross-block uses to extra block parameters. A phi's
    # operand is a use at the end of its specific predecessor, never a use
    # in the destination. This also handles the writer's empty arm labels.
    todo = deque()

    def use(i, x):
        k = x.get("ref")
        if k and k not in local[i] and k not in needs[i]:
            needs[i].add(k)
            todo.append((i, k))

    keys = list(labels)
    for label, i in labels.items():
        b = blocks[i]
        for _, row in phis[i]:
            if row.keys() != preds[label]:
                error("phi predecessor mismatch")
            for pred, x in row.items():
                use(labels[pred], x)
        for op in b["ops"]:
            for x in op.get("args", ()):
                use(i, x)
        t = b["term"]
        for x in t.get("bits", [t.get("cond", {})]):
            use(i, x)
    budget = 1000000
    while todo:
        i, k = todo.popleft()
        for pred in preds[keys[i]]:
            budget -= 1
            if budget < 0:
                error("too many SSA transfers")
            use(labels[pred], dict(ref=k))
    if needs[0]:
        error("SSA definition does not dominate use")
    types = {defs[x]: "Bool" if t == "i1" else "Nat" for x, t in types.items()}
    extra = [sorted(xs) for xs in needs]
    for label, i in labels.items():
        b = blocks[i]
        b["params"] = [dict(name=k, type=types[k]) for k in [*(k for k, _ in phis[i]), *extra[i]]]
        for key in ("one", "zero", "edge"):
            if edge := b["term"].get(key):
                if edge["target"] not in labels:
                    error("unknown destination")
                j = edge["target"] = labels[edge["target"]]
                edge["args"] = [row[label] for _, row in phis[j]] + [dict(ref=x) for x in extra[j]]
    if layout is None:
        layout = [dict(name="out", width=count)] if count else []
    ir = check(program(qubits, layout, blocks), "--llqir2")
    if any(op["op"] in ("add", "mul") for b in blocks for op in b["ops"]):
        prepare_plan(ir, "qir", (), {})
    return ir
