"""Read indexed artifacts offline. Never use a source, linker or program as a reader."""
import argparse
from contextlib import ExitStack, contextmanager
import json
from pathlib import Path
import shutil
import tempfile

from . import archive, executable, objects
from .core import Error, load
from .debug_info import _previous_map, publish, sidecar
from .diagnostics import diagnostic_input
from .metrics import static_size
from .source import bit_value


_IR = (".llqir", ".llcir", ".ir", ".json")


def _kind(path):
    if not path.is_file():
        raise Error("expected a regular file")
    if path.suffix in (".oq", ".aq"):
        return path.suffix
    with path.open("rb") as f:
        if f.read(4) in (b"\xcf\xfa\xed\xfe", b"\x7fELF"):
            return "executable"
    if path.suffix in _IR:
        return "ir"
    raise Error("unsupported artifact, expected .oq, .aq, saved LLVQM IR or an indexed executable")


def _symbols(index):
    """One row per public definition or indexed use, keeping the caller explicit."""
    module = index["module"]
    for decl in index["declarations"]:
        yield dict(kind="definition", module=module, name=decl["name"], type=decl["type"])
        for ref in decl["references"]:
            if ref["module"] != module:
                yield dict(kind="reference", caller=decl["name"], name=ref["name"], module=ref["module"])
    local = {f["name"] for f in index["controls"]}
    for fn in index["controls"]:
        yield dict(kind="control", module=module, name=fn["name"], type=fn["type"])
        for name in fn["calls"]:
            if name not in local:
                yield dict(kind="reference", caller=fn["name"], name=name)
        for host in fn["hosts"]:
            yield dict(kind="host", caller=fn["name"], name=host["name"], module=host["module"], type=host["type"])


def _object(obj, command):
    if command == "qnm":
        return dict(symbols=list(_symbols(obj.index)))
    info = dict(module=obj.index["module"], **obj.sizes())
    if command == "qobjdump":
        info.update(index=obj.index, digest=obj.digest, linkDigest=obj.link_digest)
    return info


def _inspect(path, command):
    kind = _kind(path)
    doc = dict(file=str(path), bytes=path.stat().st_size)
    if kind == ".oq":
        doc.update(format=objects.SCHEMA, **_object(objects.Object.read(path), command))
    elif kind == ".aq":
        with ExitStack() as stack:
            library = archive.Archive(path, stack)
            members = [_object(obj, command) for _, obj in library.objects()]
        doc.update(format=archive.SCHEMA)
        if command == "qnm":
            doc["symbols"] = [row for member in members for row in member["symbols"]]
        else:
            doc.update(members=members, generatedCBytes=sum(m["generatedCBytes"] for m in members))
    elif kind == "ir":
        if command == "qnm":
            raise Error("qnm requires .oq, .aq or an indexed executable. Use qobjdump for saved IR.")
        # Only the independent data checker sees the IR. No source language,
        # importer, optional debug file or feedback loop enters this path.
        ir = load(path, verify_only=True)
        doc.update(format=ir["format"], staticInstructions=static_size(ir))
        if command == "qobjdump":
            doc["ir"] = ir
    else:
        index = executable.read_index(path)
        doc.update(format=index["schema"], staticInstructions=index["staticInstructions"])
        if command == "qnm":
            doc["symbols"] = [dict(kind="entry", name=index["entry"])]
        if command == "qobjdump":
            doc["index"] = index
    return doc


def _operand(value):
    if "ref" in value:
        return "%" + value["ref"]
    return value["nat"] if "nat" in value else str(value["bool"]).lower()


def _operation(op):
    name = op.get("name") or op["op"]
    result = ""
    if "out" in op:
        result = "%" + op["out"] + " = "
    elif name == "measure":
        result = bit_value(op["slot"]) + " = "
    if "args" in op:
        args = map(_operand, op["args"])
    else:
        wires = [op["wire"]] if "wire" in op else op["wires"]
        args = [f"q[{w}]" for w in wires]
        if op.get("angles"):
            name += "(" + ", ".join(op["angles"]) + ")"
    return result + name + " " + ", ".join(args)


def _terminator(block):
    def edge(e):
        return f"block {e['target']}(" + ", ".join(map(_operand, e["args"])) + ")"

    if "term" in block:
        t = block["term"]
        if t["op"] == "jump":
            return "jump " + edge(t["edge"])
        if t["op"] == "br":
            return f"br {_operand(t['cond'])} one {edge(t['one'])} zero {edge(t['zero'])}"
        if t["op"] == "fail":
            return "fail " + json.dumps(t["message"], ensure_ascii=False)
        bits = map(_operand, t["bits"])
    elif block["test"] == -1:
        bits = map(bit_value, block["output"])
    elif block["test"] == -2:
        return f"jump block {block['one']}"
    else:
        return f"br m{block['test']} one block {block['one']} zero block {block['zero']}"
    return "return [" + ", ".join(bits) + "]"


def _listing(ir):
    """Show each block once, including cyclic or sparsely labelled control programs."""
    entry = ir.get("entry", len(ir["blocks"])-1)
    yield f"  entry block {entry}, qubits {ir['qubits']}"
    for key in ("inputs", "params", "registers", "coefficients"):
        if ir.get(key):
            yield "  " + key + " " + json.dumps(ir[key], ensure_ascii=False)
    for i, block in enumerate(ir["blocks"]):
        args = ", ".join("%" + p["name"] + " : " + p["type"] for p in block.get("params", []))
        yield f"  block {block.get('id', i)}" + (f"({args})" if args else "")
        for j, op in enumerate(block["ops"]):
            yield f"    {j:4}  {_operation(op)}"
        yield f"    {len(block['ops']):4}  {_terminator(block)}"


def _describe(doc, command):
    path = doc["file"]
    if command == "qsize":
        for row in [doc, *doc.get("members", [])]:
            name = path if row is doc else "  " + ".".join(row["module"])
            yield (f"{row['bytes']:12} {row.get('generatedCBytes', '-'):>12} "
                   f"{row.get('staticInstructions', '-'):>12}  {name}")
        return
    yield f"{path}  {doc['format']}"
    if command == "qnm":
        tags = dict(definition="D", control="C", entry="E", reference="U", host="H")
        for sym in doc["symbols"]:
            module = ".".join(sym.get("module", []))
            text = f"  {tags[sym['kind']]} {sym['name']}"
            if "type" in sym:
                text += " : " + sym["type"]
            if module:
                text += f"  [{module}]"
            if "caller" in sym:
                text += "  used by " + sym["caller"]
            yield text
    elif "ir" in doc:
        yield from _listing(doc["ir"])
    else:
        for row in doc.get("members", [doc]):
            yield json.dumps(row["index"], ensure_ascii=False, indent=2)


def _conflict(path, other):
    return (path.resolve() == other.resolve() or
            (path.exists() and other.exists() and path.samefile(other)))


def _strip(path, output):
    kind = _kind(path)
    if any(_conflict(a, b) for a in (path, sidecar(path)) for b in (output, sidecar(output))):
        raise Error("qstrip requires a separate output. Keep the input and its debug information.")
    if str(output) == "-" or output.is_symlink() or output.exists() and not output.is_file():
        raise Error(f"expected a regular output file: {output}")
    if kind != "executable" and output.suffix != path.suffix:
        raise Error(f"keep the {path.suffix} suffix on the output copy")
    if kind == "executable" and output.suffix.lower() in (".llq", ".llc", ".lean", ".olean", ".oq", ".aq", *_IR):
        raise Error("expected an executable output name")
    companion = sidecar(output)
    if companion.is_symlink() or companion.exists() and not _previous_map(output, companion):
        raise Error(f"unrelated debug file at destination: {companion}")

    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        staged = Path(tmp)/path.name
        if kind == ".oq":
            staged.write_bytes(objects.Object.read(path).core)
        elif kind == ".aq":
            with ExitStack() as stack:
                library = archive.Archive(path, stack)
                archive.write_archive(staged, ((key, obj.core) for key, obj in library.objects()))
        else:
            # Sidecars are separate. Validate the exact bytes being published
            # and leave the program's signature and read-only index intact.
            shutil.copyfile(path, staged)
            if kind == "ir":
                load(staged, verify_only=True)
            else:
                executable.read_index(staged)
                staged.chmod(path.stat().st_mode & 0o777)
        publish(staged, output)


_HELP = {
    "qnm": "List public definitions (D), controls (C), external references (U), host uses (H) and executable entries (E).",
    "qobjdump": "Read object and executable indices or list instructions and control flow from saved IR.",
    "qsize": "Report file sizes, generated C bytes and known static instruction counts.",
    "qstrip": "Write a separate distribution copy without optional LLVQM debug paths or sidecars.",
}


@contextmanager
def _input(path):
    diagnostic_input(path)
    try:
        yield
    except Error as exc:
        if str(exc).startswith((f"{path}:", f"{path}!")):
            raise
        raise Error(f"{path}: {exc}") from exc


def command(name, argv):
    parser = argparse.ArgumentParser(prog=name, description=_HELP[name], allow_abbrev=False)
    if name == "qstrip":
        parser.add_argument("-g", "--strip-debug", action="store_true", help="remove optional debug data (default)")
        parser.add_argument("-o", dest="output", type=Path, required=True, metavar="OUTPUT")
        parser.add_argument("input", type=Path, metavar="INPUT")
        args = parser.parse_args(argv)
        with _input(args.input):
            _strip(args.input, args.output)
        return 0
    parser.add_argument("--json", action="store_true", help="emit a versioned JSON report")
    parser.add_argument("inputs", type=Path, nargs="+", metavar="FILE")
    args = parser.parse_intermixed_args(argv)
    docs = []
    for path in args.inputs:
        with _input(path):
            docs.append(_inspect(path, name))
    if args.json:
        print(json.dumps(dict(schema=f"llvqm.{name}/1", files=docs), ensure_ascii=False, indent=2))
    else:
        if name == "qsize":
            print(f"{'bytes':>12} {'generated C':>12} {'static insns':>12}  file")
        for doc in docs:
            for line in _describe(doc, name):
                print(line)
    return 0
