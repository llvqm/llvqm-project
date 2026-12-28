"""Native LLQ 2 / LLC 2 drivers for checked data and trusted compiled hosts."""
import json
import re

from . import executable, host_aot, macos
from .control import _compact
from .core import BUILD, DRIVER, Error, LocalLimit, ToolUnavailable, _lean_env, invoke
from .driver import report

PORTABLE = BUILD / "ir/LLVQM/Control/PortableMain.c"
HOST = BUILD / "ir/LLVQM/Control/HostMain.c"
_OCTAL = tuple(f"\\{n:03o}" for n in range(256))


def _name(parts):
    return ".".join(f"«{p}»" for p in parts)


def references(info):
    """Key each call by its unique SSA output, independent of block order."""
    return [dict(module=h["module"], name=h["name"], out=out)
            for h, out in zip(info.get("hostReferences", []), info.get("hostOutputs", []), strict=True)]


def _units(program, definitions):
    """Every imported initializer is a real dependency, even for a diamond."""
    needed, roots = {}, {}
    for definition in definitions:
        key = definition["module"]
        if key not in needed:
            roots[key] = _name(key)
            needed[key] = [definition["name"], ".".join(key)]
    pending = list(needed)
    while pending:
        key = pending.pop()
        row = program.modules[key]
        if row["kind"] != "oq" or not row.get("index"):
            raise Error(" → ".join(needed[key]) + ": missing generated C for " + ".".join(key)
                        + ". Rebuild the defining module and its users with llvqm -c.")
        for dep in map(tuple, row["imports"]):
            if dep in needed or dep not in program.modules or program.modules[dep]["kind"] == "sdk":
                continue
            needed[dep] = [*needed[key], ".".join(dep)]
            pending.append(dep)
    # The generated driver initializes its imports. Lean guards each module
    # against a second initialization, including transitive imports.
    units, initializers = [], []
    for key in needed:
        obj = program.native_object(key)
        if obj.index["module"] != list(key):
            raise Error(f"native object mismatch at {'.'.join(key)}")
        if key in roots:
            initializers.append(obj.index["initializer"])
        units.append((".".join(key), obj.c))
    return list(roots.values()), units, initializers


def _literal(value):
    return json.dumps(value, ensure_ascii=False)


def _argument(value):
    if isinstance(value, dict):
        return f'.port ⟨{_literal(value["name"])}, .{value["type"].lower()}⟩'
    if type(value) is bool:
        return f".constant (.bool {_literal(value)})"
    if isinstance(value, str) and value.isascii() and value.isdigit():
        return f".constant (.nat {value})"
    raise Error("invalid argument in checked control selection")


def _c_string(text):
    # Only fixed-width octal escapes reach the C lexer. In particular a Lean
    # name cannot end a literal, introduce a trigraph or extend an escape.
    data = text.encode("utf-8")
    return "\n".join('"' + "".join(_OCTAL[b] for b in data[i:i+128]) + '"'
                     for i in range(0, len(data), 128))


def _portable_driver(ir, bindings, limit):
    """Keep the SDK driver and data together, including for full host LTO."""
    report("qlink", "embed", PORTABLE)
    data = f"""
lean_object* llvqm_control_data(uint32_t field) {{
    static const char program[] =
{_c_string(ir)};
    static const char config[] =
{_c_string(_compact([bindings, limit]))};
    return field == 0 ? lean_mk_string_from_bytes(program, sizeof program - 1)
                      : lean_mk_string_from_bytes(config, sizeof config - 1);
}}
"""
    return PORTABLE.read_bytes() + data.encode("ascii")


def _main(header, call):
    return header + "def main (args : List String) : IO UInt32 :=\n  LLVQM.Control.Standalone." + call + "\n"


def _host_driver(definitions, units, initializers, symbols, config):
    """Bind a compiled Lean main to the selected Fn globals and module initializers.

    Only use names mangled by Lean and present in the defining module's C.
    A different code-generation convention goes through Lean as before.
    """
    if not symbols or not HOST.is_file():
        return None
    code = dict(units)
    declarations, init, load = [], [], []
    for name in initializers:
        # Object.parse has already matched each identifier to the C definition.
        declarations.append(f"lean_object* {name}(uint8_t);")
        init.extend([f"    result = {name}(1);",
                     "    if (lean_io_result_is_error(result)) return result;",
                     "    lean_dec_ref(result);"])
    for d in definitions:
        symbol = symbols.get(d["symbol"], "")
        if not re.fullmatch(r"l_[A-Za-z0-9_]+", symbol):
            return None
        pattern = rb"^LEAN_EXPORT (const )?lean_object\* " + symbol.encode() + rb"(?:;| = )"
        match = re.search(pattern, code[".".join(d["module"])], re.M)
        if not match:
            return None
        const = "const " if match[1] else ""
        declarations.append(f"extern {const}lean_object* {symbol};")
        load.extend([f"    lean_inc((lean_object*){symbol});",
                     f"    acc = lean_array_push(acc, (lean_object*){symbol});"])
    report("qlink", "embed", HOST)
    data = "\n".join([
        "", *declarations,
        "lean_object* llvqm_host_initialize(void) {",
        "    lean_object* result;", *init,
        "    return lean_io_result_mk_ok(lean_box(0));",
        "}",
        "lean_object* llvqm_host_definitions(lean_object* acc) {",
        *load, "    return acc;", "}",
        "lean_object* llvqm_host_config(lean_object* unit) {",
        "    static const char config[] =", _c_string(_compact(config)) + ";",
        "    return lean_mk_string_from_bytes(config, sizeof config - 1);",
        "}", ""])
    return HOST.read_bytes() + data.encode("ascii")


def _driver(program, info, ir, limit, bindings, work, *, save):
    """Reference the closed Fn constants, preserving private callbacks and instances."""
    code = work/"main.c"
    command = ["lean", "--stdin", "-DElab.async=false", "-c", code]
    header = "import LLVQM.Control.Standalone\n"
    if info.get("hosts"):
        definitions = program.definitions(info["entry"])
        roots, units, initializers = _units(program, definitions)
        header += "".join(f"import {root}\n" for root in roots)
        defs = ", ".join("_root_." + d["symbol"] for d in definitions)
        args = ", ".join(_argument(a) for a in info["arguments"])
        selection = f'⟨{_literal(info["entry"])}, [{args}]⟩'
        lower = f"LLVQM.Control.Source.lower {_literal(program.classical)} [{defs}] {selection}"
        edits = program.gate_changes(info["layout"], ir)
        size = executable.static_size(ir)
        prelude = _compact(info["prelude"]) if "prelude" in info else ""
        call = f"run ({lower}) args {limit} {_literal(edits)} (some {size})"
        if prelude or bindings:
            call += " " + _literal(prelude)
        if bindings:
            pairs = ", ".join(f"({_literal(k)}, {_literal(v)})" for k, v in bindings)
            call += f" [{pairs}]"
        body = _main(header, call)
        config = dict(classical=program.classical, entry=info["entry"], arguments=info["arguments"],
                      limit=limit, edits=edits, size=size, prelude=prelude, bindings=bindings)
        template = _host_driver(definitions, units, initializers, program.native_symbols, config)
        if template is not None:
            return body, [*units, (host_aot.RUNNER, template)]
        command.extend(program._options(work, native=roots))
        env = program.env
    else:
        data = _compact(ir)
        template = PORTABLE.is_file()
        body = None
        if save or not template:
            # Equivalent Lean source for inspection and older SDKs.
            pairs = ", ".join(f"({_literal(k)}, {_literal(v)})" for k, v in bindings)
            body = _main(header, f"runData {_literal(data)} [{pairs}] {limit} args")
        if template:
            return body, [(host_aot.RUNNER, _portable_driver(data, bindings, limit))]
        units = []
        env = _lean_env([])
    invoke(command, body, env)
    units.append((host_aot.RUNNER, code.read_bytes()))
    return body, units


def validate(ir, bindings, limit):
    if ir["qubits"] > min(limit, 24):
        raise LocalLimit(f"qlink capacity exceeded: {ir['qubits']} qubits (--max-qubits {limit}, hard limit 24)")
    if ir["format"] == "llvqm.host-layout/1":
        from .control_opt import gate_kernel
        gate_kernel(ir, "lower", bindings=bindings)
        return
    size = invoke([DRIVER, "--prepare-shot"], _compact(ir) + "\n" + _compact([bindings, limit]) + "\n")
    if int(size) != executable.static_size(ir):
        raise Error("native plan size disagrees with checked IR")


def build(work, program, info, ir, limit, bindings, target, index, files, *, host_lto=False, helper=None):
    entry = index["entry"]
    chain = ", ".join(info.get("hosts", [])) or entry
    report("qlink", entry, "control/2", target.os, target.cpu)
    try:
        portable = not info.get("hosts")
        if target.sdk:
            tools = macos.tools(work, target.sdk.resolve(), target.cpu, target.minimum, portable=portable)
        elif not target.native:
            raise ToolUnavailable(f"missing target Lean SDK for {target.cpu}. Pass --lean-sdk DIR.")
        else:
            tools = host_aot.native_tools(host_aot.ARCHIVE, target.minimum, portable=portable,
                                          sysroot=getattr(program, "sysroot", None))
        body, units = _driver(program, info, ir, limit, bindings, work, save=files is not None)
        code = [c for _, c in units]
        code[-1] += executable.declaration(index).encode()
        names = [name for name, _ in units]
        if files is not None:
            files["main.lean"] = body.encode()
            files["units.json"] = executable.encode(names)
            if not helper:
                files.update({f"unit{i}.c": unit for i, unit in enumerate(code)})
        if helper:
            from . import rust_link
            rust_link.build_control(helper, work, names, code, portable, tools, target.sdk, index, files)
        elif host_lto:
            from .host_lto import link_control
            link_control(work, names, code, *tools, target=target, keep=files)
        else:
            host_aot.compile_units(work, code, *tools)
    except (Error, OSError) as exc:
        detail = macos.explain(exc, target.cpu, target.minimum) if target.os == "macos" else exc
        raise Error(f"{chain} → {target.os} {target.cpu} runtime: {detail}\n"
                    "Install the matching Lean toolchain and run lake build LLVQM:static. "
                    "Rebuild missing user modules with llvqm -c.") from exc
