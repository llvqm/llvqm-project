"""Pass independent bitcode modules to the native linker for LLVM full LTO."""
import hashlib
import json
import os
import struct

from . import host_aot
from .core import Error, invoke, invoke_parallel
from .driver import report


_FULL = ("-O2", "-flto=full")
_OBJECT = "host-lto.o"


def failure(exc, target):
    linker = os.environ.get("LLVQM_LTO_LINKER") or ("ld or ld64.lld" if target.os == "macos" else "ld.lld")
    return Error(f"-fhost-lto for {target.os} {target.cpu} requires Clang and a compatible target linker "
                 f"({linker}): {exc}\nInstall the matching linker or set LLVQM_LTO_LINKER to its path. "
                 "Use -fno-host-lto to link without LLVM LTO.")


def _link(work, target, compiler, modules, tail):
    # Forward each .bc as a linker input. Otherwise Clang compiles it as a
    # fresh IR source and the bytes the user inspected are not the inputs.
    command = [*compiler, *_FULL]
    if target.os == "linux":
        command.append("-fuse-ld=lld")
        receipt = [f"--lto-obj-path={work/_OBJECT}"]
    elif target.os == "macos":
        receipt = ["-object_path_lto", work/_OBJECT]
    else:
        raise Error(f"-fhost-lto is unavailable for {target.os} {target.cpu}")
    if override := os.environ.get("LLVQM_LTO_LINKER"):
        command.append(f"--ld-path={override}")
    for arg in [*modules, *receipt]:
        command.extend(["-Xlinker", arg])
    return [*command, *tail, "-o", work/"program"]


def _object(work, target):
    path = work/_OBJECT
    # Apple's ld writes a file. ld64.lld uses the requested path as a
    # directory containing one native object for a full LTO link.
    if path.is_dir():
        items = list(path.glob("*.lto.o"))
        if len(items) != 1:
            raise Error("expected one full LTO object from the target linker")
        path, = items
    if not path.is_file():
        raise Error("target linker did not produce a full LTO object")
    data = path.read_bytes()
    if target.os == "macos":
        cpu = {"arm64": 0x100000c, "x86_64": 0x1000007}.get(target.cpu)
        valid = (len(data) >= 32 and data[:4] == b"\xcf\xfa\xed\xfe"
                 and struct.unpack_from("<I4xI", data, 4) == (cpu, 1))  # MH_OBJECT
    else:
        cpu = {"arm64": 183, "x86_64": 62}.get(target.cpu)
        valid = (len(data) >= 64 and data[:6] == b"\x7fELF\x02\x01"
                 and struct.unpack_from("<HH", data, 16) == (1, cpu))  # ET_REL
    if not valid:
        raise Error(f"expected a {target.os} {target.cpu} native object after full LTO")
    return data


def _record(work, target, names, modules, keep):
    """Check the actual linker product, including builds without -save-temps."""
    native = _object(work, target)
    rows = []
    for name, path in zip(names, modules, strict=True):
        data = path.read_bytes()
        if data[:4] not in (b"BC\xc0\xde", b"\xde\xc0\x17\x0b"):
            raise Error(f"expected LLVM bitcode for {name}")
        if keep is not None:
            keep[path.name] = data
            rows.append(dict(module=name, file=path.name, sha256=hashlib.sha256(data).hexdigest()))
    report("host-lto", "verified", target.os, target.cpu, _OBJECT)
    if keep is not None:
        record = dict(schema="llvqm.host-lto/1", mode="full", os=target.os, cpu=target.cpu,
                      inputs=rows, output=dict(file=_OBJECT, sha256=hashlib.sha256(native).hexdigest()))
        keep[_OBJECT] = native
        keep["host-lto.json"] = (json.dumps(record, ensure_ascii=False, indent=2) + "\n").encode()


def _qir_inputs(work, count):
    names = ["host.c", *(f"part{i}.qir" for i in range(count))]
    return names, [(work/name).with_suffix(".bc") for name in names]


def qir_commands(work, count, stages, tool, target):
    """One plan for -### and the actual version 1 driver."""
    names, modules = _qir_inputs(work, count)
    report("host-lto", "full", target.os, target.cpu, *names)
    cc = [tool("clang"), *target.clang_flags]
    for name, path in zip(names, modules, strict=True):
        language = ["-std=c11", "-x", "c"] if name == "host.c" else ["-x", "ir"]
        yield [*cc, *_FULL, *language, "-emit-llvm", "-c", "-", "-o", path], name
    # Keep the usual aggregate for verification, IR inspection and assembly.
    # The target linker consumes the individual modules directly.
    linked = work/"linked.bc"
    yield [tool("llvm-link"), *modules, "-o", linked], None
    flags = ["-S", "-o", work/"linked.ll"] if "llvm" in stages else ["-disable-output"]
    yield [tool("opt"), "-passes=verify", *flags, linked], None
    if "asm" in stages:
        yield [*cc, "-O2", "-S", linked, "-o", work/"program.s"], None
    yield _link(work, target, cc, modules, ["-lm"]), None


def finish_qir(work, count, target, keep):
    try:
        _record(work, target, *_qir_inputs(work, count), keep)
    except (Error, OSError) as exc:
        raise failure(exc, target) from exc


def _control_commands(work, target, compiler, names, modules, libraries, flags):
    report("host-lto", "full", target.os, target.cpu, *names)
    for path in modules:
        yield [*compiler, *_FULL, "-ffp-contract=off", "-emit-llvm", "-c", "-x", "c", "-", "-o", path]
    yield _link(work, target, compiler, modules, [*libraries, *flags])


def link_control(work, names, code, compiler, libraries, flags, env, *, target, keep):
    """Compile the selected Lean units only. Static SDK archives stay native."""
    try:
        modules = [work/f"unit{i}.bc" for i in range(len(names))]
        *compile_commands, link = _control_commands(work, target, compiler, names, modules, libraries, flags)
        invoke_parallel(((cmd, src.decode("utf-8"))
                         for cmd, src in zip(compile_commands, code, strict=True)), env)
        invoke(link, env=env)
        _record(work, target, names, modules, keep)
    except (Error, OSError, UnicodeError) as exc:
        raise failure(exc, target) from exc


def preview_units(inputs, entry):
    """Return [] for portable entries, None when direct indexes are insufficient."""
    from .objects import _indexed_object
    if len(inputs) == 1 and inputs[0].suffix in (".llcir", ".llqir"):
        return []
    indices = {}
    for path in inputs:
        if path.suffix != ".oq" or not path.is_file() or not (obj := _indexed_object(path)):
            return None
        indices[tuple(obj.index["module"])] = obj.index
    if entry is None:
        targets = [e["target"] for idx in indices.values() for e in idx["entries"] if e.get("target")]
        if len(targets) != 1:
            return None
        entry, = targets
    controls = {c["name"]: (key, c) for key, idx in indices.items() for c in idx["controls"]}
    todo, seen, units = [entry.strip().split()[0]], set(), {}
    hosts = False
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        if name not in controls:
            return None
        seen.add(name)
        key, control = controls[name]
        hosts |= bool(control["hosts"])
        units[key] = None
        todo.extend(reversed(control["calls"]))
    if not hosts:
        return []
    # Match the initializer traversal in standalone._units for direct inputs.
    # Names supplied via -I or -l can also be known through the ABI inventory
    # even when the dependency itself must stay unopened during the dry run.
    pending, inventory = list(units), {}
    while pending:
        key = pending.pop()
        if key not in indices:
            continue
        imports = indices[key]["abi"].get("imports")
        if not isinstance(imports, list):
            return None
        for row in imports:
            if not isinstance(row, dict) or row.get("kind") != "oq":
                continue
            module = row.get("module")
            if not isinstance(module, list) or not all(isinstance(x, str) for x in module):
                return None
            inventory[tuple(module)] = None
        for dep in map(tuple, indices[key]["imports"]):
            if dep not in units and dep in inventory:
                units[dep] = None
                pending.append(dep)
    units.update(inventory)
    return [".".join(key) for key in units]


def preview_control(work, target, units):
    if units is None:
        units = ["<selected user units, if any>"]
    names = [*units, host_aot.RUNNER]
    cc = ["leanc"]
    flags = ["-Wl,-fatal_warnings"] if target.os == "macos" else []
    libraries = [host_aot.ARCHIVE.name]
    if target.sdk:
        from .macos import commands
        cc, flags = commands(target.sdk, target.cpu, target.minimum)
        libraries.append("<target Lean SDK archives>")
    modules = [work/f"unit{i}.bc" for i in range(len(names))]
    for command in _control_commands(work, target, cc, names, modules, libraries, flags):
        report(*command)
