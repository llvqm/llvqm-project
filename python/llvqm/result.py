"""Checked entry into the versioned device representation and typed diagnostics."""
from dataclasses import asdict, dataclass
from typing import Literal

from .core import Error, digest, kernel


@dataclass(frozen=True)
class Diagnostic:
    code: str
    message: str
    suggestion: str
    severity: Literal["violation", "unverified", "error"]
    block: int | None = None
    instruction: int | None = None
    line: int | None = None

    def json(self):
        return {k: v for k, v in asdict(self).items() if v is not None}


def target_ir(ir, device, revision):
    """Annotate a validated input. This is prior to physical placement."""
    return kernel(ir, "targetIR", device=device, revision=revision)


def read_identity(ir, document, device, revision):
    """Check a transferred identity envelope against the original, including provenance."""
    expected = target_ir(ir, device, revision)
    if not isinstance(document, dict) or document.keys() != expected.keys():
        raise Error("invalid target envelope")
    received = document["flow"]
    # Give the Lean verifier the first chance to pinpoint invalid references.
    kernel(received)
    if digest(received) != digest(expected["flow"]):
        for i, (before, after) in enumerate(zip(expected["flow"]["blocks"], received["blocks"])):
            if before.get("output") != after.get("output"):
                raise Error(f"block {i}: public output order changed")
            if before != after:
                raise Error(f"block {i}: instruction or control flow changed")
        raise Error("target input differs from checked circuit")
    for key in expected.keys() - {"flow"}:
        if digest(document[key]) != digest(expected[key]):
            raise Error(f"target {key} changed")
    return received
