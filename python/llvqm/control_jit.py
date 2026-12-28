"""Live LLVM ORC execution of a checked, finite-width control graph."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from . import qir
from .control_export import prepare_plan
from .control_qir import render_qir
from .core import ROOT, Error, LocalLimit, ToolUnavailable, width

_MASK = (1 << 64) - 1


class Worker:
    """One private LLVM module, with one active shot on its ORC stack."""

    def __init__(self, directory, program, inputs, bindings, limit, trace, classical_only, runtimes):
        plan, inputs = prepare_plan(program, "qir", bindings, inputs)
        self.blocks = plan["blocks"]
        self.classical = plan["classical"]
        if classical_only and not self.classical:
            raise Error("LLCIR 2: expected a classical program")
        self.trace = trace
        self.width = width(plan)
        n = plan["qubits"]
        ops = [op for b in self.blocks for op in b["ops"]]
        slots = sum(op["op"] == "measure" for op in ops)
        if n > min(limit, 24):
            raise LocalLimit(f"qJIT capacity exceeded: {n} qubits (--max-qubits {limit}, hard limit 24)")
        if slots > 1000000:
            raise LocalLimit(f"qJIT capacity exceeded: {slots} result slots (limit 1000000)")
        self.size = 1 << n
        self.header = f"{n} {slots} {min(trace, _MASK)}\n"
        # Never accept executable text or bitcode from a request. llvm-as
        # verifies the actual instrumented module before ORC loads it.
        module = render_qir(plan, inputs, interactive=True) + qir._DRIVER
        bitcode = Path(directory)/"control.bc"
        qir.llvm_run([qir.llvm("llvm-as"), "-", "-o", bitcode], module)
        self.emission = dict(engine="llvm-orc", entry="llvqm_batch",
                             moduleSha256=hashlib.sha256(module.encode()).hexdigest(),
                             bitcodeSha256=hashlib.sha256(bitcode.read_bytes()).hexdigest())
        barriers = {len(op["wires"]) for op in ops if op["op"] == "barrier"}
        code = "#define LLVQM_CONTROL 1\n" + (ROOT/"native/runtime.c").read_text()
        lib = qir._compile_runtime(code + "\n" + (ROOT/"native/control.c").read_text(),
                                   runtimes or directory, barriers)
        cmd = [qir.llvm("lli"), "--jit-kind=orc", "--entry-function=llvqm_batch",
               f"--dlopen={lib}", bitcode]
        try:
            self.child = subprocess.Popen(cmd, env=qir._llvm_env(), text=True, encoding="utf-8",
                                          stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                          stderr=subprocess.STDOUT)
        except (PermissionError, FileNotFoundError) as exc:
            raise ToolUnavailable(f"LLVM tool unavailable: {exc}") from exc

    def row(self, row):
        self.events = []
        self.shot = row["shot"]
        samples = row["samples"]
        mode = int(samples is not None)
        values = samples or []
        # Preserve lazy validation. An unused suffix can be outside [0,1).
        data = " ".join(str(x) if 0 <= x < 1 else "-1" for x in values)
        return f'r {row["seed"] & _MASK} {self.shot & _MASK} {mode} {len(values)} {data}'

    def window(self, offset, limit):
        if self.classical:
            raise Error("no quantum state in a classical shot")
        if offset >= self.size:
            raise Error("amplitude offset outside state")
        return f"s {offset} {min(limit, self.size)}"

    def _event(self, row):
        if row[0] == "draw":
            self.events[-1].update(sample=row[1], p1=row[2], bit=row[3])
            return
        if row[0] == "branch":
            event = self.events[-1]
            event.update(bit=row[1], next=event["one" if row[1] else "zero"])
            return
        _, block, i, draws = row
        b = self.blocks[block]
        e = dict(index=len(self.events), shot=self.shot, block=b["id"], instruction=i, draws=draws)
        self.events.append(e)
        if i == len(b["ops"]):
            t = b["term"]
            if t["op"] == "br":
                e.update(kind="branch", one=t["one"]["target"], zero=t["zero"]["target"])
                if "ref" in t["cond"]:
                    e["cond"] = t["cond"]["ref"]
            elif t["op"] == "jump":
                e.update(kind="jump", next=t["edge"]["target"])
            else:
                e["kind"] = t["op"]
            return
        op = b["ops"][i]
        kind = op["op"]
        if kind in ("measure", "reset"):
            e.update(kind=kind, wire=op["wire"], wires=[op["wire"]], out=op.get("out"))
        elif kind in ("gate", "barrier"):
            e.update(kind=kind, name=op.get("name", kind), wires=op["wires"], angles=op.get("angles", []))
        else:
            prim = {"xorTrue": "not", "minSub": "sub", "mux": "select"}.get(kind, kind)
            e.update(kind="compute", op=prim, out=op["out"])

    def read(self):
        for line in self.child.stdout:
            try:
                result = json.loads(line)
            except ValueError as exc:
                raise Error(line.strip()) from exc
            if isinstance(result, dict):
                break
            self._event(result)
        else:
            raise Error("qJIT stopped without a reply")
        if "amplitudes" in result:
            return result
        status = result["status"]
        if status == "returned":
            if len(result["bits"]) != self.width:
                raise Error("qJIT result width mismatch")
            if result["steps"] <= self.trace:
                self.events[-1]["bits"] = result["bits"]
        else:
            b = self.blocks[result["block"]]
            result["block"] = block = b["id"]
            if status == "failed":
                result["message"] = b["term"]["message"]
            elif status == "invalid":
                i, draws = result["instruction"], result["draws"]
                need = draws + sum(op["op"] in ("measure", "reset") for op in b["ops"][i:])
                result.update(status="failed", message=(
                    f"invalid draw {draws} in block {block}, instruction {i}: "
                    f"need at least {need} draws on this path, got {draws} valid draws"))
            if result["status"] == "failed" and result["steps"] <= self.trace:
                e = self.events[-1]
                self.events[-1] = dict(index=e["index"], shot=self.shot, block=block,
                                       instruction=e["instruction"], draws=e["draws"],
                                       kind="fail", message=result["message"])
        if self.classical:
            del result["draws"]
        else:
            result["shot"] = self.shot
        if self.trace:
            result.update(events=self.events, truncated=result["steps"] > self.trace)
        return result


class ControlRequests:
    """Read the portable graph once, then specialize its ports per request."""

    def __init__(self, path, paths, max_qubits, bindings, max_steps):
        from .core import load
        from .debug_info import SourceMap, saved_map
        locations = {}
        self.program = load(path, paths=paths, verify_only=True, locations=locations)
        if self.program["format"] != "llvqm.ir/2":
            raise Error("qjit requires a version 2 program or a version 1 Lean host")
        self.info = (saved_map(path, self.program) if Path(path).suffix in (".llqir", ".llcir", ".ir", ".json")
                     else SourceMap.start(self.program, locations))
        self.limit = max_qubits
        self.bindings = bindings
        self.steps = max_steps

    def __enter__(self):
        self._runtimes = tempfile.TemporaryDirectory()
        return self

    def __exit__(self, *_):
        self._runtimes.cleanup()

    def run(self, request, *, samples=None, seed=None, shots=None):
        from .control import ControlSession
        from .core import digest
        from .diagnostics import control_diagnostics
        if not isinstance(request, dict):
            raise Error("a version 2 request must be an object of control inputs")
        s = ControlSession(self.program, request, jit=True, samples=samples, seed=seed,
                           bindings=self.bindings, max_qubits=self.limit)
        # Only the runtime library is shared. Each set of inputs has its
        # own range certificate, verified module and ORC process.
        s._runtimes = self._runtimes.name
        with control_diagnostics(self.program, self.info), s:
            base = dict(schema="llvqm.qjit/2", request=request, bindings=self.bindings,
                        checkedSha256=digest(self.program), orc=s._worker.emission)
            if not s._worker.classical:
                if samples is None:
                    base["seed"] = s._key
                else:
                    base["samples"] = samples
            elif samples is not None or seed is not None or shots is not None:
                raise Error("classical IR takes inputs and no sampling options")
            records = []
            for i in range(shots or 1):
                if i:
                    s.restart()
                result = s.run() if self.steps is None else s.advance(self.steps)
                if result["status"] != "returned":
                    reason = result.get("message", "step_limit")
                    raise Error(f"{reason} at block {result['block']}, instruction {result['instruction']} "
                                f"after {result['steps']} steps")
                records.append(dict(result=result, decoded=result["bits"]))
            return dict(base, **(records[0] if shots is None else dict(shots=records)))
