"""Keep a trusted Lean type environment open across classical requests."""
from __future__ import annotations

import hashlib
import json
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from . import qir
from .core import DRIVER, Error, _draw_count, digest, invoke, kernel, lean_source, samples_for, width
from .diagnostics import Diagnostic, LocatedError, operation_site, position

_PROTOCOL = "llvqm.qjit/1"


def _checked(message):
    """Accept a concrete, independently revalidated instance from the selector."""
    fields = ("stage", "dataQubits", "workspace", "width")
    if any(type(message.get(k)) is not int or message[k] < 0 for k in fields):
        raise Error("invalid qJIT allocation or stage")
    k, model = message["stage"], message.get("model")
    if k < 3 or not isinstance(model, str) or (model != "Rinf" and
            (not re.fullmatch(r"R[1-9][0-9]*", model) or int(model[1:]) < k)):
        raise Error("qJIT stage is outside the selected model")
    ir = kernel(message["ir"])
    if (ir != message["ir"] or ir["params"] or ir["coefficients"]["name"] != f"llvqm.dyadic/{k}"
            or ir["qubits"] != message["dataQubits"] + message["workspace"]
            or width(ir) != message["width"]):
        raise Error("qJIT instance disagrees with the selected stage, allocation or readout")
    return ir


class FamilySession:
    """Run one trusted .llq producer and its dependent decoder until context exit.

    Each call generates fresh QIR. No specialization, bitcode or entry point
    is looked up by the erased Lean type or shared between requests. Only the
    compiled C runtime stays in the session's temporary directory.
    """

    def __init__(self, path, *, paths=(), max_qubits=20):
        self.path = Path(path)
        self.paths = paths
        self.max_qubits = max_qubits
        self._host = None
        self._broken = False

    def __enter__(self):
        if self._host is not None:
            raise Error("qJIT session is already running")
        source = self.path.read_bytes()
        self._source_hash = hashlib.sha256(source).hexdigest()
        body, env = lean_source(source.decode(), self.path, self.paths)
        env["LLVQM_OVERRIDE"] = "1"
        body += "\n#llvqm_host qjit\n"
        invoke([DRIVER, "--check-imports", self.path], body, env)
        self._directory = tempfile.TemporaryDirectory()
        self._driver = Path(self._directory.name)/"Host.lean"
        try:
            self._driver.write_text(body, encoding="utf-8")
            self._broken = True
            self._host = subprocess.Popen(["lean", "--run", self._driver], env=env,
                                          stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                          stderr=subprocess.STDOUT, text=True, encoding="utf-8")
            if self._read() != {"ready": True}:
                raise Error("expected a qJIT host with a definition named qjit")
            self._broken = False
            return self
        except BaseException:
            self.close()
            raise

    def close(self):
        if self._host is not None:
            child, self._host = self._host, None
            if self._broken:
                child.kill()
            try:
                child.communicate(timeout=5)
            except subprocess.TimeoutExpired:
                child.kill()
                child.communicate()
        if hasattr(self, "_directory"):
            self._directory.cleanup()

    def __exit__(self, *_):
        self.close()

    def _named(self, text):
        """The temporary driver keeps the line numbers of the source file."""
        return text.replace(str(self._driver), str(self.path))

    def _read(self):
        messages = []
        for line in self._host.stdout:
            if line.startswith(_PROTOCOL + " "):
                message = json.loads(line[len(_PROTOCOL)+1:])
                if not isinstance(message, dict):
                    raise Error("invalid qJIT host reply")
                if messages:
                    print(self._named("".join(messages)), end="", file=sys.stderr, flush=True)
                return message
            messages.append(line)
        # A recursion error in the interpreter lists every nested call.
        reason = self._named("".join(messages)).partition("\ninterpreter stacktrace:\n")[0].strip()
        raise Error(reason or "qJIT host stopped without a reply")

    def _send(self, wire):
        try:
            self._host.stdin.write(wire + "\n")
            self._host.stdin.flush()
        except BrokenPipeError:
            pass  # The next read reports why the host has stopped.

    def _ask(self, data):
        """Exchange one line each way. The session stays broken unless both arrive."""
        wire = json.dumps(data, allow_nan=False, ensure_ascii=False)
        wire.encode()  # Reject a lone surrogate before the host sees part of the line.
        self._broken = True
        self._send(wire)
        reply = self._read()
        self._broken = False
        if "error" in reply:
            message = self._named(str(reply["error"]))
            if site := operation_site(message):
                # The JSON-lines protocol uses a compact file:line:column prefix.
                file, span, reason = site
                issue = Diagnostic(reason, "llvqm.source", points=[position(file, *span)])
                raise LocatedError(issue, show_level=False)
            raise Error(message)
        return wire, reply

    def run(self, request, *, samples=None, seed=None, shots=None, rows=None):
        """Specialize, check, assemble, invoke and decode one classical request.

        One shot is the default. Give shots, optionally with a seed, or explicit
        sample rows to run several shots of the same checked instance. The record
        then lists the samples, result and decoded value of each under shots.
        """
        if self._host is None:
            raise Error("use FamilySession inside a with block")
        if self._broken:
            raise Error("the qJIT host has stopped or was interrupted, open a new session")
        if sum(x is not None for x in (samples, shots, rows)) > 1:
            raise Error("choose one of samples, shots or rows")
        if rows is not None:
            rows = list(rows)
        if shots is not None and shots < 1 or rows == []:
            raise Error("shots must be positive")
        wire, instance = self._ask(request)
        try:
            ir = _checked(instance)
            if shots is not None:
                rng = random.Random(seed)
                draws = [[rng.random() for _ in range(_draw_count(ir))] for _ in range(shots)]
            else:
                draws = [samples_for(ir, row, seed) for row in ([samples] if rows is None else rows)]
            numeric = kernel(ir, "lower")
            emission = {}
            results = list(qir.execute_batches(numeric, [draws], self.max_qubits, emission=emission,
                                               runtimes=self._directory.name))
        except BaseException:
            # No bits to decode. Let the same host accept the next request.
            self._broken = True
            self._send("null")
            self._broken = False
            raise
        _, reply = self._ask([result["bits"] for result in results])
        traces = [dict(samples=row, result=result, decoded=decoded)
                  for row, result, decoded in zip(draws, results, reply["decoded"], strict=True)]
        return dict(schema=_PROTOCOL, sourceSha256=self._source_hash, request=json.loads(wire),
                    **instance, reference="checked", checkedSha256=digest(ir),
                    numericSha256=digest(numeric), orc=emission,
                    **(traces[0] if shots is None and rows is None else dict(shots=traces)))
