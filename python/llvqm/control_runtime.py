"""Load the SDK's compiled stepper in the Lean process owning a host call."""
import sys

from .core import BUILD


def runtime_options():
    # Keep older SDKs usable. Never search the current directory, source
    # imports or user-supplied library paths for an interpreter extension.
    suffix = {"darwin": "dylib", "linux": "so"}.get(sys.platform)
    if not suffix:
        return []
    path = BUILD/"lib"/f"libllvqm_LLVQM.{suffix}"
    return [f"--load-dynlib={path}"] if path.is_file() else []
