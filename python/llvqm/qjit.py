"""Keep a trusted Lean type environment open across classical requests."""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path

from . import qir
from .core import DRIVER, Error, digest, invoke, kernel, lean_source, samples_for, width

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
    is looked up by the erased Lean type or shared between requests.
    """

    def __init__(self, path, *, paths=(), max_qubits=20):
        self.path = Path(path)
        self.paths = paths
        self.max_qubits = max_qubits
        self._host = None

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
            self._host = subprocess.Popen(["lean", "--run", self._driver], env=env,
                                          stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                          stderr=subprocess.STDOUT, text=True, encoding="utf-8")
            if self._read() != {"ready": True}:
                raise Error("expected a qJIT host with a definition named qjit")
            return self
        except BaseException:
            self.close()
            raise

    def close(self):
        if self._host is not None:
            child, self._host = self._host, None
            try:
                child.communicate(timeout=5)
            except subprocess.TimeoutExpired:
                child.kill()
                child.communicate()
        if hasattr(self, "_directory"):
            self._directory.cleanup()

    def __exit__(self, *_):
        self.close()

    def _read(self):
        messages = []
        for line in self._host.stdout:
            if line.startswith(_PROTOCOL + " "):
                message = json.loads(line[len(_PROTOCOL)+1:])
                if not isinstance(message, dict):
                    raise Error("invalid qJIT host reply")
                if "error" in message:
                    raise Error(str(message["error"]))
                return message
            messages.append(line)
        reason = "".join(messages).strip().replace(str(self._driver), str(self.path))
        raise Error(reason or "qJIT host stopped without a reply")

    def _send(self, data):
        if self._host is None:
            raise Error("use FamilySession inside a with block")
        wire = json.dumps(data, allow_nan=False, ensure_ascii=False)
        self._host.stdin.write(wire + "\n")
        self._host.stdin.flush()
        return wire

    def run(self, request, *, samples=None, seed=None):
        """Specialize, check, assemble, invoke and decode one classical request."""
        wire = self._send(request)
        instance = self._read()
        try:
            ir = _checked(instance)
            draws = samples_for(ir, samples, seed)
            numeric = kernel(ir, "lower")
            emission = {}
            result, = qir.execute_batches(numeric, [[draws]], self.max_qubits, emission=emission)
        except BaseException:
            # No bits to decode. Let the same host accept the next request.
            self._send(None)
            raise
        self._send(result["bits"])
        decoded = self._read()["decoded"]
        return dict(schema=_PROTOCOL, sourceSha256=self._source_hash, request=json.loads(wire),
                    **instance, reference="checked", checkedSha256=digest(ir),
                    numericSha256=digest(numeric), samples=draws, orc=emission,
                    result=result, decoded=decoded)
