"""Independent reader for the emitted H2 QIR subset. Imported bytes never reach ORC."""
import copy
from importlib import metadata
from pathlib import Path
from fractions import Fraction
import re

from . import qir
from .artifacts import Codec, compare, radians
from .core import Error, block, check as kernel_check, flow, instruction, kernel, width
from .native import require_checked, rows
from .profiles import UnknownCapability, inspect, profile


def _llvm(tool, arg):
    try:
        return tool(arg)
    except (FileNotFoundError, PermissionError) as exc:
        raise UnknownCapability(f"LLVM tool unavailable: {exc}") from exc


def write(program):
    return _llvm(qir.assemble, qir.render_h2(program))


def expected(program, rounding):
    if (program.get("revision") != profile("h2")["revision"]
            or program.get("angleUnit") != "radian"):
        raise UnknownCapability("unrecognized H2 revision or angle unit")
    graph = program["flow"]
    blocks = copy.deepcopy(graph["blocks"])
    results = 0
    for b in blocks:
        for op in b["ops"]:
            op["angles"] = [rounding(a, "radian") for a in op["angles"]]
            results += op["name"] == "measure"
    return dict(blocks=blocks, qubits=graph["qubits"], results=results, width=width(graph))


# These names are a decoder contract, independent of qir.ALIASES.
_GATES = {name+"__body": name for name in "x y z h s t rx ry rz cz rzz reset".split()}
_GATES.update(cnot__body="cx", mz__body="measure", s__adj="sdg", t__adj="tdg")
_FLAGS = [
    '!llvm.module.flags = !{!0, !1, !2, !3, !4, !5}',
    '!0 = !{i32 1, !"qir_major_version", i32 2}',
    '!1 = !{i32 7, !"qir_minor_version", i32 0}',
    '!2 = !{i32 1, !"dynamic_qubit_management", i1 false}',
    '!3 = !{i32 1, !"dynamic_result_management", i1 false}',
    '!4 = !{i32 1, !"backwards_branching", i2 0}',
    '!5 = !{i32 1, !"multiple_return_points", i1 false}',
]


class _Reader:
    """Require the complete module, including globals, declarations and attributes."""
    def __init__(self, text):
        self.lines = [line for raw in text.splitlines() if (line := raw.partition(";")[0].strip())]
        self.pos = 0
        self.decls = set()
        self.globals = set()
        self.width = None
        self.results = 0

    @property
    def line(self):
        return self.lines[self.pos] if self.pos < len(self.lines) else ""

    def take(self, pattern):
        match = re.fullmatch(pattern, self.line)
        if not match:
            raise Error(f"unexpected H2 QIR at statement {self.pos+1}: {self.line!r}")
        self.pos += 1
        return match.groups()

    def expect(self, line):
        self.take(re.escape(line))

    def call(self, key, dest=None):
        result = "i1" if dest else "void"
        start = re.escape(dest)+" = " if dest else ""
        name, args = self.take(start + rf"call {result} @__quantum__({key})\((.*)\)")
        args = args.split(", ") if args else []
        signature = ", ".join(a.split(" ")[0] for a in args)
        decl = f"declare {result} @__quantum__{name}({signature})"
        if name in ("qis__mz__body", "qis__reset__body"):
            decl += " #1"
        self.decls.add(decl)
        return name, args

    def gate(self):
        key, args = self.call(r"qis__\w+")
        suffix = key.removeprefix("qis__")
        barrier = re.fullmatch(r"barrier(\d+)__body", suffix)
        if barrier and int(barrier[1]) == len(args) and args:
            return instruction("barrier", *map(qir.pointer, args))
        if suffix not in _GATES:
            raise Error(f"unexpected H2 intrinsic {key}")
        name = _GATES[suffix]
        angles = []
        if name in ("rx", "ry", "rz", "rzz"):
            if not args or not args[0].startswith("double "):
                raise Error("expected an H2 double angle")
            angles.append(float(qir._double_angle(args.pop(0)[7:])))
        wires = list(map(qir.pointer, args))
        count = 2 if name in ("measure", "cx", "cz", "rzz") else 1
        if len(wires) != count:
            raise Error(f"wrong H2 operand count for {key}")
        if name == "measure":
            self.results += 1
            return instruction(name, wires[0], slot=wires[1])
        return instruction(name, *wires, angles=angles)

    def label(self, key):
        self.globals.add(f'@{key} = internal constant [{len(key)+1} x i8] c"{key}\\00"')
        return "ptr @"+key

    def output(self, i):
        _, args = self.call("rt__array_record_output")
        if len(args) != 2 or not re.fullmatch(r"i64 \d+", args[0]) or args[1] != self.label(f"exit{i}"):
            raise Error("invalid H2 output array")
        count = int(args[0][4:])
        if self.width is not None and count != self.width:
            raise Error("inconsistent H2 output widths")
        self.width = count
        bits = []
        for j in range(count):
            key, args = self.call("rt__(?:result|bool)_record_output")
            if len(args) != 2 or args[1] != self.label(f"exit{i}_{j}"):
                raise Error("changed H2 output label")
            if key == "rt__result_record_output":
                bits.append(qir.pointer(args[0]))
            elif args[0] in ("i1 false", "i1 true"):
                bits.append(-2 if args[0] == "i1 true" else -1)
            else:
                raise Error("invalid H2 output bit")
        self.expect("br label %exit")
        return bits

    def region(self, i):
        self.expect(f"b{i}:")
        ops = []
        while self.line.startswith("call void @__quantum__qis__"):
            ops.append(self.gate())
        if self.line.startswith("br label"):
            target, = self.take(r"br label %b(\d+)")
            return block(ops, test=-2, one=int(target), zero=int(target))
        if self.line.startswith("%"):
            _, args = self.call("rt__read_result", f"%m{i}")
            if len(args) != 1:
                raise Error("invalid H2 read_result")
            yes, no = self.take(rf"br i1 %m{i}, label %b(\d+), label %b(\d+)")
            return block(ops, test=qir.pointer(args[0]), one=int(yes), zero=int(no))
        return block(ops, self.output(i))

    def series(self, prefix):
        lines = set()
        while self.line.startswith(prefix):
            if self.line in lines:
                raise Error(f"duplicate H2 definition {self.line!r}")
            lines.add(self.line)
            self.pos += 1
        return lines

    def module(self):
        # The path in llvm-dis's ModuleID is irrelevant. No source annotations
        # or LLVQM metadata participate in the reconstruction.
        if self.line.startswith("source_filename"):
            self.take(r'source_filename = "[^"]*"')
        labels = self.series("@")
        self.expect("define i64 @main() #0 {")
        self.expect("entry:")
        _, args = self.call("rt__initialize")
        if args != ["ptr null"]:
            raise Error("invalid H2 initialization")
        entry, = self.take(r"br label %b(\d+)")
        regions = [self.region(i) for i in range(int(entry), -1, -1)]
        self.expect("exit:")
        self.expect("ret i64 0")
        self.expect("}")
        if labels != self.globals or self.width is None:
            raise Error("unexpected H2 globals or missing output")
        if self.series("declare ") != self.decls:
            raise Error("unexpected H2 declaration or signature")
        qubits, results = self.take(
            r'attributes #0 = \{ "entry_point" "output_labeling_schema"="llvqm" '
            r'"qir_profiles"="adaptive_profile" "required_num_qubits"="(\d+)" '
            r'"required_num_results"="(\d+)" \}')
        if any(decl.endswith(" #1") for decl in self.decls):
            self.expect('attributes #1 = { "irreversible" }')
        if self.lines[self.pos:] != _FLAGS:
            raise Error("expected H2 QIR 2.0 module flags and no other definitions")
        if int(results) != self.results:
            raise Error("incorrect H2 static result count")
        return dict(blocks=regions[::-1], qubits=int(qubits), results=self.results, width=self.width)


def read(data):
    try:
        text = _llvm(qir.disassemble, data)
    except UnknownCapability:
        raise
    except Error as exc:
        raise Error(f"LLVM verification failed: {exc}") from exc
    return _Reader(text).module()


def _validator():
    try:
        import quantinuum_qircheck as module
        dist = metadata.distribution("quantinuum-qircheck")
    except ImportError as exc:
        raise UnknownCapability("install python/requirements-h2.txt for H2 validation") from exc
    pin = profile("h2")["format"].split("/quantinuum-qircheck ")[-1]
    version = getattr(module, "__version__", dist.version)
    location = getattr(module, "__file__", None)
    if dist.version != pin or version != pin:
        raise UnknownCapability(f"H2 requires quantinuum-qircheck {pin}, found {version} "
                                f"(installed distribution {dist.version})")
    if not location or Path(location).resolve() != Path(dist.locate_file("quantinuum_qircheck/__init__.py")).resolve():
        raise UnknownCapability(f"cannot associate imported quantinuum-qircheck with distribution {pin}")
    return version


def versions():
    result = {"quantinuum-qircheck": _validator()}
    for tool in ("llvm-as", "opt", "llvm-dis"):
        output = qir.llvm_run([qir.llvm(tool), "--version"])
        version = re.search(r"\bLLVM version (\S+)", output)
        if not version:
            raise UnknownCapability(f"cannot determine {tool} version")
        result[tool] = version[1]
    return result


def check(data, observed):
    _validator()
    try:
        from quantinuum_qircheck import qircheck
        from quantinuum_qircheck.qircheck import ValidationError
    except ImportError as exc:
        raise UnknownCapability("install python/requirements-h2.txt for H2 validation") from exc
    hardware = profile("h2")
    if observed["qubits"] > hardware["qubits"]:
        raise Error("H2 qubit capacity exceeded")
    graph = flow(observed["qubits"], observed["blocks"], observed["width"])
    for b in graph["blocks"]:
        for op in b["ops"]:
            op["angles"] = [str(Fraction.from_float(v)) for v in op["angles"]]
            if op["name"] == "measure" and op["slot"] >= observed["results"]:
                raise Error("H2 result address out of range")
    kernel(graph)  # definite assignment on every incoming edge
    require_checked(inspect(hardware, rows(graph), "radian"))
    try:
        qircheck(data)
    except ValidationError as exc:
        raise Error(f"H2 QIR validation failed: {exc}") from exc
    return dict(llvm="checked", qirVersion="checked", h2="checked", isa="checked")


def exact(program, data, observed):
    """Connect the published bytes with a text that the Lean checker rebuilds.

    Lean compares every character of the module with the exact target. The
    decimals are only proposals. The same text is then assembled again and has
    to give the published bytes, so llvm-dis is not needed for this check.
    """
    text = qir.render_h2(program)
    angles = {t: format(radians(t), ".17e") for b in program["flow"]["blocks"] for op in b["ops"] for t in op["angles"]}
    request = dict(program=program, angles=list(angles.items()), text=text)
    compare(observed["results"], kernel_check(request, "--h2"))
    if _llvm(qir.assemble, text) != data:
        raise UnknownCapability("the H2 bitcode differs from what this llvm-as writes for the checked text")


CODEC = Codec("h2", ".bc", write, expected, read, check, tools=versions, exact=exact)
