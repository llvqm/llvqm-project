"""QIR for the finite LLVQM control-flow graph. Only regenerated IR reaches ORC."""
import hashlib
import json
import os
import re
import shutil
import struct
import tempfile
from dataclasses import dataclass
from pathlib import Path

from .core import (ROOT, Error, LocalLimit, ToolUnavailable, binary64_angle, block, build_successors,
                   flow, instruction, invoke, invoke_parallel, size, size_limit, width)

RESULT_EXPANSION_LIMIT = 100_000
QIS = "__quantum__qis__"
RT = "__quantum__rt__"
ALIASES = {"cx": "cnot", "sdg": "s__adj", "tdg": "t__adj", "measure": "mz", "U": "u"}


def qis(name):
    key = ALIASES.get(name, name)
    return QIS + key + ("" if key.endswith("__adj") else "__body")


def handle(i):
    return "ptr null" if not i else f"ptr inttoptr (i64 {i} to ptr)"


def slots(ir):
    return 1 + max((op["slot"] for b in ir["blocks"] for op in b["ops"]
                    if op["name"] == "measure"), default=-1)


def render(ir):
    return _render(ir)


def render_h2(program):
    """Render the checked device graph without a host shim or comment metadata."""
    from .profiles import profile
    if (program["device"] != "h2" or program["revision"] != profile("h2")["revision"]
            or program["angleUnit"] != "radian"):
        raise Error("expected an H2 target with exact radian angles")
    return _render(program["flow"], h2=True)


def _render(ir, *, h2=False, symbol="main", initialize=True, record=True):
    from .artifacts import radians
    angle = radians if h2 else float
    decl = {}
    count = width(ir)
    blocks = ir["blocks"]
    base = not h2 and len(blocks) == 1 and all(i >= 0 for i in blocks[0]["output"])
    seen = False
    for op in blocks[0]["ops"]:
        if op["name"] == "reset" or (seen and op["name"] != "measure"):
            base = False
        seen |= op["name"] == "measure"
    lines = [] if h2 else ["; llvqm.registers " + json.dumps(ir["registers"])]
    exits = [i for i, b in enumerate(blocks) if b["test"] == -1]

    def output_label(i, j=None):
        prefix = f"exit{i}" if h2 else "out"
        return prefix if j is None else prefix + ("_" if h2 else "") + str(j)

    for label in [output_label(i, j) for i in (exits if h2 else [0]) for j in [None, *range(count)]]:
        lines.append(f'@{label} = internal constant [{len(label)+1} x i8] c"{label}\\00"')
    lines += ["", f"define i64 @{symbol}() #0 {{", "entry:"]

    def call(key, args, dest=None):
        irreversible = key in (qis("measure"), qis("reset"))
        result = "i1" if dest else "void"
        signature = ", ".join(x.split()[0] for x in args)
        decl[key] = f"declare {result} @{key}({signature})" + (" #1" if irreversible else "")
        start = dest + " = " if dest else ""
        lines.append(f"  {start}call {result} @{key}({', '.join(args)})")

    if initialize:
        call(RT + "initialize", ["ptr null"])
    lines.append(f"  br label %b{len(blocks)-1}")
    for i in reversed(range(len(blocks))):
        b = blocks[i]
        lines.append(f"b{i}:")
        split = False
        for op in b["ops"]:
            key = op["name"]
            args = ["double " + format(angle(a), ".17e") for a in op["angles"]]
            args += [handle(w) for w in op["wires"]]
            if key == "barrier":
                key += ("" if h2 else "_") + str(len(args))
            if key == "measure":
                if base and not split:
                    lines += ["  br label %measurements", "measurements:"]
                    split = True
                args.append(handle(op["slot"]))
            call(qis(key), args)
        if b["test"] == -2:
            lines.append(f'  br label %b{b["one"]}')
        elif b["test"] >= 0:
            call(RT+"read_result", [handle(b["test"])], f"%m{i}")
            lines.append(f'  br i1 %m{i}, label %b{b["one"]}, label %b{b["zero"]}')
        else:
            if base:
                if not split:
                    lines += ["  br label %measurements", "measurements:"]
                lines += ["  br label %output", "output:"]
            if record:
                call(RT+"array_record_output", [f"i64 {count}", f"ptr @{output_label(i)}"])
                for j, x in enumerate(b["output"]):
                    if x >= 0:
                        call(RT+"result_record_output", [handle(x), f"ptr @{output_label(i, j)}"])
                    else:
                        call(RT+"bool_record_output", [f"i1 {int(x == -2)}", f"ptr @{output_label(i, j)}"])
            lines.append("  ret i64 0" if base else "  br label %exit")
    if not base:
        lines += ["exit:", "  ret i64 0"]
    profile = "base" if base else "adaptive"
    lines += ["}", "", *decl.values(), "",
              f'attributes #0 = {{ "entry_point" "qir_profiles"="{profile}_profile" '
              f'"output_labeling_schema"="llvqm" "required_num_qubits"="{ir["qubits"]}" '
              f'"required_num_results"="{slots(ir)}" }}', 'attributes #1 = { "irreversible" }',
              '!llvm.module.flags = !{!0, !1, !2, !3' + ("" if base else ", !4, !5") + '}',
              '!0 = !{i32 1, !"qir_major_version", i32 2}',
              '!1 = !{i32 7, !"qir_minor_version", i32 0}',
              '!2 = !{i32 1, !"dynamic_qubit_management", i1 false}',
              '!3 = !{i32 1, !"dynamic_result_management", i1 false}']
    if not base:
        lines.extend(['!4 = !{i32 1, !"backwards_branching", i2 0}',
                      '!5 = !{i32 1, !"multiple_return_points", i1 false}'])
    return "\n".join(lines) + "\n"


def pointer(arg):
    if arg == "ptr null":
        return 0
    m = re.fullmatch(r"ptr inttoptr \(i64 (\d+) to ptr\)", arg)
    if not m:
        raise Error(f"expected constant QIR pointer: {arg}")
    return int(m[1])


def _double_angle(literal):
    # LLVM hex doubles encode the raw bits. Decimal literals round to binary64
    # before their value enters the exact IR, just as they do in LLVM.
    if re.fullmatch(r"f?0x[0-9a-fA-F]{16}", literal):
        value, = struct.unpack(">d", bytes.fromhex(literal[-16:]))
    elif re.fullmatch(r"-?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?", literal):
        value = float(literal)
    else:
        raise Error(f"invalid QIR double: {literal}")
    return binary64_angle(value, "QIR")


@dataclass(frozen=True)
class _ResultRead:
    """A read in the instruction stream, consumed during result resolution."""
    address: int


def parse(text, *, locations=None, filename="<QIR>"):
    def resource(name):
        m = re.search(r'"required_num_' + name + r'"="(\d+)"', text)
        if not m:
            raise Error("missing QIR resource count: " + name)
        return int(m[1])

    qubits, nresults = resource("qubits"), resource("results")
    profile = re.findall(r'"qir_profiles"="([^"]+)"', text)
    if profile not in (["base_profile"], ["adaptive_profile"]):
        raise Error("unsupported QIR profile")
    if not re.search(r'!"qir_major_version", i32 2\b', text):
        raise Error("expected QIR 2")
    # Count headers separately. An unterminated definition must never cause
    # a new scan of the remainder of the module at each following header.
    definitions = re.finditer(r"^[ \t]*define\b", text, re.M)
    first = next(definitions, None)
    if first is None or next(definitions, None) is not None:
        raise Error("expected one QIR entry")
    entry_header = re.compile(r'define (?:i64|void) @[\w.]+\(\) #\d+ \{').match(text, first.start())
    if not entry_header:
        raise Error("unsupported QIR entry signature")
    metadata = re.search(r"^; llvqm.registers (.+)$", text, re.M)
    registers = json.loads(metadata[1]) if metadata else None
    end = re.compile(r"^[ \t]*\}[ \t]*\r?(?:;[^\n]*)?$", re.M).search(text, entry_header.end())
    if end is None:
        raise Error("unterminated QIR entry")
    body = text[entry_header.end():end.start()]
    start_line = text.count("\n", 0, entry_header.end()) + 1
    table, numbers = {}, {}
    label = None
    for n, line in enumerate(body.splitlines(), start_line):
        line = line.split(";", 1)[0].strip()
        if line.endswith(":"):
            label = line[:-1]
            if label in table:
                raise Error("duplicate QIR label")
            table[label], numbers[label] = [], []
        elif line:
            if label is None:
                raise Error("expected QIR label")
            table[label].append(line)
            numbers[label].append(n)
    if not table:
        raise Error("empty QIR")
    blocks, seen, reachable = [], {}, set()
    writes = []
    aliases = {v: k for k, v in ALIASES.items()}
    from collections import Counter
    incoming = Counter(re.findall(r"label %([\w.]+)", body))
    entry = next(iter(table))
    for label, chunk in table.items():
        if not chunk:
            continue
        for target in re.findall(r"label %([\w.]+)", chunk[-1]):
            if target in table:
                continue
            unused = [n for n in table if n != entry and not incoming[n]]
            hint = f". Check the unreferenced block %{unused[0]}" if len(unused) == 1 else ""
            raise Error(f"{filename}:{numbers[label][-1]}: missing QIR label %{target}{hint}")

    active = set()

    def build(start):
        if start in seen:
            return seen[start]
        chain = []
        ops, out, reads = [], [], {}
        label, test, yes, no, declared = start, -1, 0, 0, None

        def capture(address):
            # Refer to this particular read by its position, even when a later
            # measurement overwrites the same QIR result address.
            ops.append(_ResultRead(address))
            return len(ops) - 1

        while True:
            if label not in table or label in active:
                raise Error(f"missing or cyclic QIR label {label}")
            active.add(label)
            chain.append(label)
            reachable.add(label)
            chunk = table[label]
            if not chunk:
                raise Error("empty QIR block")
            for n, line in enumerate(chunk[:-1]):
                call = re.fullmatch(r"(?:(%[\w.]+) = )?call (?:void|i1) @(\w+)\((.*)\)(?: #\d+)?", line)
                if not call:
                    raise Error("unsupported QIR instruction: " + line)
                dest, name, raw = call.groups()
                args = [x.strip() for x in raw.split(",") if x]
                if (name == RT+"read_result") != ("call i1 " in line and dest is not None):
                    raise Error("invalid QIR return signature")
                if name != RT+"read_result" and (dest or "call void " not in line):
                    raise Error("unexpected QIR call result")
                if name.startswith(RT):
                    arity = 1 if name in (RT+"initialize", RT+"read_result") else 2
                    if len(args) != arity or (arity == 2 and not args[1].startswith("ptr ")):
                        raise Error("invalid QIR runtime arguments")
                if name == RT+"initialize":
                    if args != ["ptr null"]:
                        raise Error("unexpected initialization argument")
                    continue
                if name == RT+"read_result":
                    address = pointer(args[0])
                    if dest in reads or address >= nresults or profile == ["base_profile"]:
                        raise Error("invalid QIR result read")
                    reads[dest] = capture(address)
                elif name == RT+"array_record_output":
                    if declared is not None or not re.fullmatch(r"i64 [0-9]+", args[0]):
                        raise Error("invalid QIR output array")
                    declared = int(args[0].split()[-1])
                elif name == RT+"result_record_output":
                    address = pointer(args[0])
                    if address >= nresults:
                        raise Error("output exceeds QIR allocation")
                    out.append(capture(address))
                elif name == RT+"bool_record_output":
                    if args[0] not in ("i1 false", "i1 true", "i1 0", "i1 1"):
                        raise Error("expected constant bool output")
                    out.append(-2 if args[0] in ("i1 true", "i1 1") else -1)
                elif name.startswith(QIS):
                    if not name.endswith(("__body", "__adj")):
                        raise Error("unsupported QIR gate specialization")
                    key = name[len(QIS):].removesuffix("__body")
                    key = aliases.get(key, key)
                    if key.startswith("barrier_"):
                        key = "barrier"
                    wires, angles = [], []
                    for arg in args:
                        if arg.startswith("double "):
                            if wires:
                                raise Error("angle follows wire in QIR call")
                            angles.append(_double_angle(arg[7:]))
                        else:
                            wires.append(pointer(arg))
                    if key == "measure" and len(wires) != 2:
                        raise Error("invalid QIR measurement signature")
                    if key == "barrier" and name != qis(f"barrier_{len(wires)}"):
                        raise Error("invalid QIR barrier signature")
                    slot = wires.pop() if key == "measure" else 0
                    if key == "measure":
                        if slot >= nresults:
                            raise Error("result exceeds QIR allocation")
                        writes.append(slot)
                    op = instruction(key, *wires, angles=angles, slot=slot)
                    if locations is not None:
                        op["_line"] = numbers[label][n]
                    ops.append(op)
                else:
                    raise Error("unsupported QIR call: " + name)
            term = chunk[-1]
            if term.startswith("br label %"):
                dest = term[10:]
                if incoming[dest] > 1 and table.get(dest) not in (["ret i64 0"], ["ret void"]):
                    test = -2
                    yes = no = yield build(dest)
                    break
                label = dest
                continue
            m = re.fullmatch(r"br i1 (%[\w.]+), label %([\w.]+), label %([\w.]+)", term)
            if m:
                if m[1] not in reads or out:
                    raise Error("expected measured branch condition")
                test = reads[m[1]]
                yes = yield build(m[2])
                no = yield build(m[3])
            elif term not in ("ret i64 0", "ret void"):
                raise Error("unexpected QIR terminator: " + term)
            break
        if declared is not None and declared != len(out):
            raise Error("QIR output count mismatch")
        idx = len(blocks)
        node = block(ops, out, test, yes, no)
        if locations is not None:
            node["_line"] = numbers[label][-1]
        blocks.append(node)
        active.difference_update(chain)
        seen[start] = idx
        return idx

    build_successors(build(entry))
    if reachable != table.keys():
        raise Error("unreachable QIR block")
    blocks = _resolve_results(blocks, rename=len(writes) != len(set(writes)), room=size_limit(text))
    if profile == ["base_profile"]:
        if len(blocks) != 1 or any(i < 0 for i in blocks[0]["output"]):
            raise Error("invalid Base Profile control flow")
        measured = False
        for op in blocks[0]["ops"]:
            if op["name"] == "reset" or (measured and op["name"] != "measure"):
                raise Error("non-terminal measurement or reset in Base Profile")
            measured |= op["name"] == "measure"
    if locations is not None:
        locations.clear()
        source = text.splitlines()
        for i, b in enumerate(blocks):
            for j, row in enumerate([*b["ops"], b]):
                line = row.pop("_line")
                raw = source[line-1]
                locations[i, j] = dict(line=line, column=len(raw)-len(raw.lstrip())+1,
                                       file=filename, text=raw)
    return flow(qubits, blocks, len(blocks[0]["output"]), registers=registers)


def _resolve_results(blocks, *, rename, room=size_limit("")):
    """Bind each read to the measurement visible at that point on its path."""
    result, memo = [], {}
    next_slot = 0
    remaining = RESULT_EXPANSION_LIMIT
    env = {}

    def visit(i):
        nonlocal next_slot, remaining, room
        # With unique writes the original IDs already identify their values,
        # so shared successors need only one copy.
        key = i
        if rename:
            # Reserve the address snapshot before constructing or sorting it.
            # A lookup also builds a temporary key on a cache hit.
            room -= len(env)
            if room < 0:
                raise Error("QIR expansion limit exceeded")
            key = (i, tuple(sorted(env.items())))
        if key in memo:
            return memo[key]
        b = blocks[i]
        # Charge every materialized copy, including reads, output entries
        # and branch-only blocks. Shared successors consume the budget once.
        # The second budget covers the wires and angle text of each copy.
        remaining -= 1 + len(b["ops"]) + len(b["output"])
        room -= size(op for op in b["ops"] if not isinstance(op, _ResultRead))
        if remaining < 0 or room < 0:
            raise Error("QIR expansion limit exceeded")
        undo = {}
        captured = {}
        ops = []
        for pos, op in enumerate(b["ops"]):
            if isinstance(op, _ResultRead):
                if op.address not in env:
                    raise Error(f"read of uninitialized QIR result {op.address}")
                captured[pos] = env[op.address]
                continue
            if op["name"] == "measure":
                address = op["slot"]
                if rename:
                    op = dict(op, slot=next_slot)
                    next_slot += 1
                undo.setdefault(address, env.get(address))
                env[address] = op["slot"]
            # Result reuse can split a shared block into several copies.
            ops.append(op.copy() if "_line" in op else op)
        test = b["test"]
        if test == -1:
            node = block(ops, [captured[v] if v >= 0 else v for v in b["output"]])
        else:
            test = captured[test] if test >= 0 else test
            one = yield visit(b["one"])
            zero = yield visit(b["zero"])
            node = block(ops, test=test, one=one, zero=zero)
        for address, prior in undo.items():
            if prior is None:
                del env[address]
            else:
                env[address] = prior
        if "_line" in b:
            node["_line"] = b["_line"]
        memo[key] = len(result)
        result.append(node)
        return memo[key]

    build_successors(visit(len(blocks)-1))
    return result


def _llvm_dirs():
    override = os.environ.get("LLVM_BIN")
    if override:
        # Use the requested installation consistently, even if a tool is missing.
        yield Path(override)
        return
    yield Path("/opt/homebrew/opt/llvm/bin")
    yield Path("/usr/local/opt/llvm/bin")
    linux = [p for p in Path("/usr/lib").glob("llvm-*") if p.name[5:].isdigit()]
    for p in sorted(linux, key=lambda p: int(p.name[5:]), reverse=True):
        yield p/"bin"
    for directory in os.get_exec_path():
        if directory:
            yield Path(directory)


def llvm(tool):
    searched = []
    for directory in _llvm_dirs():
        searched.append(str(directory))
        found = shutil.which(tool, path=str(directory))
        if not found:
            continue
        # Lean ships a private clang without the system C headers.
        if tool == "clang" and not os.getenv("LLVM_BIN"):
            root = Path(found).resolve().parent
            if (root/"lean").exists() and (root/"leanc").exists():
                continue
        return found
    raise ToolUnavailable(f"LLVM tool {tool} not found in {', '.join(dict.fromkeys(searched))}. "
                          "Set LLVM_BIN to the bin directory of a complete LLVM installation.")


def _llvm_env():
    # Lake adds its own LLVM shared libraries to the loader path. Only expose
    # the LLVM installation selected above to the native tools.
    env = os.environ.copy()
    root = env.get("LEAN_SYSROOT")
    if root:
        for key in ("DYLD_LIBRARY_PATH", "LD_LIBRARY_PATH"):
            if key in env:
                env[key] = os.pathsep.join(x for x in env[key].split(os.pathsep)
                                           if x and not x.startswith(root + os.sep))
    return env


def llvm_run(args, text=""):
    try:
        return invoke(args, text, _llvm_env())
    except (PermissionError, FileNotFoundError) as exc:
        raise ToolUnavailable(f"LLVM tool unavailable: {exc}") from exc


def llvm_compile(commands):
    try:
        invoke_parallel(commands, _llvm_env())
    except (PermissionError, FileNotFoundError) as exc:
        raise ToolUnavailable(f"LLVM tool unavailable: {exc}") from exc


def assemble(text):
    """Return the bytes produced by LLVM without linking the local runtime."""
    with tempfile.TemporaryDirectory() as directory:
        file = Path(directory) / "program.bc"
        llvm_run([llvm("llvm-as"), "-o", str(file), "-"], text)
        return file.read_bytes()


def disassemble(data):
    """Only inspect bitcode. Never execute imported bytes."""
    if not data.startswith(b"BC\xc0\xde"):
        raise Error("expected LLVM bitcode")
    with tempfile.TemporaryDirectory() as directory:
        file = Path(directory) / "program.bc"
        file.write_bytes(data)
        llvm_run([llvm("opt"), "-passes=verify", "-disable-output", str(file)])
        return llvm_run([llvm("llvm-dis"), str(file), "-o", "-"])


def verify_generated(ir, text):
    if render(ir) != text:
        raise Error("QIR changed after generation")
    _verify_structure(ir, text)


def render_part(ir, index, count):
    """Check the exact module passed to LLVM, including its shot boundaries."""
    if index != count - 1 and width(ir):
        raise Error("only the last QIR module may return bits")
    text = _render(ir, symbol=f"llvqm_part_{index}", initialize=index == 0, record=index == count - 1)
    _verify_structure(ir, text)
    return text


def _verify_structure(ir, text):
    result = parse(text)

    # Share IDs across both graphs. Keys contain only immediate successor IDs,
    # so hashing and comparing them never walks a shared suffix again.
    ids = {}

    def intern(key):
        return ids.setdefault(key, len(ids))

    def structure(graph):
        # Successors precede their parents. A jump just continues the same
        # instruction sequence, even when parsing changed the block boundaries.
        nodes = []
        for b in graph["blocks"]:
            if b["test"] == -2:
                node = nodes[b["one"]]
            elif b["test"] == -1:
                node = intern(("return", tuple(b["output"])))
            else:
                node = intern(("branch", b["test"], nodes[b["one"]], nodes[b["zero"]]))
            for op in reversed(b["ops"]):
                node = intern(("op", op["name"], tuple(op["wires"]), op["slot"],
                               tuple(map(float, op["angles"])), node))
            nodes.append(node)
        return nodes[-1]

    if (result["qubits"] != ir["qubits"] or result["registers"] != ir["registers"]
            or structure(result) != structure(ir)):
        raise Error("QIR check failed")


# Keep the exported QIR unchanged. Only the local ORC session has a batch
# driver. The runtime can sample a verified terminal suffix in one batch.
_DRIVER = """
declare i32 @llvqm_run(ptr)
define i32 @llvqm_batch() {
  %status = call i32 @llvqm_run(ptr @main)
  ret i32 %status
}
"""


def _instrument(text):
    """Only called on freshly generated and verified QIR for the local runtime."""
    def enter(match):
        return match[0] + f"\n  call void @llvqm_enter(i64 {match[1]})"
    return re.sub(r"^b(\d+):$", enter, text, flags=re.M) + "\ndeclare void @llvqm_enter(i64)\n"


def _terminal_readout(ir):
    """Only an unconditional path with a final sequence of measurements can share state."""
    index = len(ir["blocks"]) - 1
    measured = False
    while True:
        b = ir["blocks"][index]
        for op in b["ops"]:
            if op["name"] == "measure":
                measured = True
            elif op["name"] == "reset" or (measured and op["name"] != "barrier"):
                return False
        if b["test"] == -1:
            return True
        if b["test"] != -2 or not 0 <= b["one"] < index:
            return False
        index = b["one"]


def _fewest_draws(ir):
    """Every path through the acyclic graph consumes at least this many draws."""
    need = []
    for b in ir["blocks"]:
        count = sum(op["name"] in ("measure", "reset") for op in b["ops"])
        if b["test"] != -1:
            count += min(need[b["one"]], need[b["zero"]])
        need.append(count)
    return need[-1]


def _runtime(ir, directory, observe):
    """Compile the local runtime once per directory, compiler and source text."""
    code = (ROOT / "native/runtime.c").read_text()
    if observe:
        code = "#define LLVQM_OBSERVE 1\n" + code
    elif _terminal_readout(ir):
        code = "#define LLVQM_TERMINAL 1\n" + code
    barriers = {len(o["wires"]) for b in ir["blocks"] for o in b["ops"] if o["name"] == "barrier"}
    return _compile_runtime(code, directory, barriers)


def _with_barriers(code, barriers):
    for n in sorted(barriers):
        params = ", ".join(f"Handle a{j}" for j in range(n))
        code += f"\nvoid G(barrier_{n})({params}) {{}}\n"
    return code


def _compile_runtime(code, directory, barriers):
    code = _with_barriers(code, barriers)
    clang = llvm("clang")
    lib = Path(directory) / (hashlib.sha256(f"{clang}\n{code}".encode()).hexdigest() + ".so")
    if not lib.exists():
        source, part = lib.with_suffix(".c"), lib.with_suffix(".part")
        source.write_text(code)
        llvm_run([clang, "-std=c11", "-O2", "-fPIC", "-shared", source, "-lm", "-o", part])
        # An interrupted compiler leaves no library for a later request.
        part.replace(lib)
    return lib


def runtime_source(circuits):
    """Provide one runtime definition per barrier arity across all linked circuits."""
    code = (ROOT / "native/runtime.c").read_text()
    arities = {len(o["wires"]) for ir in circuits for b in ir["blocks"]
               for o in b["ops"] if o["name"] == "barrier"}
    return _with_barriers(code, arities)


def check_capacity(ir, max_qubits, backend):
    if ir["qubits"] > min(24, max_qubits):
        raise LocalLimit(f"{backend} capacity exceeded: {ir['qubits']} qubits "
                         f"(--max-qubits {max_qubits}, hard limit 24)")
    if slots(ir) > 1000000:
        raise LocalLimit(f"{backend} capacity exceeded: {slots(ir)} result slots (limit 1000000)")


def execute_batches(ir, batches, max_qubits, *, observe=False, emission=None, runtimes=None):
    """Run each batch in one ORC session. A caller can keep compiled runtimes in its own directory."""
    check_capacity(ir, max_qubits, "qJIT")
    # User LLVM text is never executed: re-emit from the validated flow.
    qir = render(ir)
    verify_generated(ir, qir)
    with tempfile.TemporaryDirectory() as d:
        lib = _runtime(ir, runtimes or d, observe)
        bitcode = Path(d) / "run.bc"
        # LLVM stores the input name in the module. Standard input has a fixed one.
        llvm_run([llvm("llvm-as"), "-", "-o", bitcode], (_instrument(qir) if observe else qir) + _DRIVER)
        command = [llvm("lli"), "--jit-kind=orc", "--entry-function=llvqm_batch",
                   f"--dlopen={lib}", bitcode]
        if emission is not None:
            # Capture the actual verified source and the bytes handed to lli.
            emission.update(engine="llvm-orc", entry="llvqm_batch", qir=qir,
                            qirSha256=hashlib.sha256(qir.encode()).hexdigest(),
                            driverSha256=hashlib.sha256(_DRIVER.encode()).hexdigest(),
                            bitcodeSha256=hashlib.sha256(bitcode.read_bytes()).hexdigest())
        resources = f'{ir["qubits"]} {slots(ir)}'
        need = _fewest_draws(ir)
        for shots in batches:
            for row in shots:
                if len(row) < need:
                    raise Error(f"qJIT: need at least {need} draws on this path, got {len(row)}")
            stdin = f"{resources} {len(shots)}\n" + "".join(
                f"{len(row)} " + " ".join(map(str, row)) + "\n" for row in shots)
            output = llvm_run(command, stdin).splitlines()
            if len(output) != len(shots):
                raise Error("qJIT shot count mismatch")
            for line in output:
                result = json.loads(line)
                if len(result["bits"]) != width(ir):
                    raise Error("qJIT result width mismatch")
                yield result


def observe(ir, draws, max_qubits=20):
    """Collect measurement and branch events on one actual regenerated ORC path."""
    shot, = execute_batches(ir, [[draws]], max_qubits, observe=True)
    raw = shot.pop("events")
    events, path = [], []
    for row in raw:
        if row["kind"] == "enter":
            if path:
                last = path[-1]
                previous = ir["blocks"][last]
                if previous["test"] == -2:
                    events.append(dict(kind="jump", block=last, instruction=len(previous["ops"]),
                                       draws=row["draws"], next=row["block"]))
                elif not events or events[-1]["kind"] != "branch" or events[-1]["block"] != last:
                    raise Error("qJIT entered a block without a branch")
                else:
                    events[-1]["next"] = row["block"]
            path.append(row["block"])
            b = ir["blocks"][path[-1]]
            positions = iter(i for i, op in enumerate(b["ops"]) if op["name"] in ("measure", "reset"))
        else:
            if not path:
                raise Error("qJIT missing entry block")
            if row["kind"] == "branch":
                index = len(b["ops"])
            else:
                index = next(positions, None)
                if index is None:
                    raise Error("qJIT unexpected observation")
            events.append(dict(row, block=path[-1], instruction=index))
    if not path or ir["blocks"][path[-1]]["test"] != -1:
        raise Error("qJIT missing terminal block")
    events.append(dict(kind="return", block=path[-1], instruction=len(b["ops"]),
                       draws=shot["draws"], bits=shot["bits"]))
    shot["path"] = path
    return dict(result=shot, events=events)


def execute(ir, draws, max_qubits):
    result, = execute_batches(ir, [[draws]], max_qubits)
    return result
