"""Build real offline inputs for the optional Chromium report tests."""
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"python"))
import llvqm
from llvqm.core import ROOT, block, flow, instruction as op


def examples(folder):
    folder.mkdir(exist_ok=True, parents=True)

    def build(name, source, status, **kwargs):
        result = llvqm.build(source, budget=2, output_dir=folder, report=folder/(name+".html"), **kwargs)
        if result["status"] != status or "report" not in result:
            raise ValueError((name, result["diagnostics"]))

    adaptive = ROOT/"examples"/"adaptive.llq"
    build("adaptive", adaptive, 1, samples=[.25, .25, .25], jit=True,
          report_paths=[[.75, .25, .75, .25], [.25, .75, .25, .75]])
    registers = [dict(name="Bell", width=2), dict(name="XX", width=2)]
    gates = [op("h", q) for q in range(4)] + [op("measure", q, slot=q) for q in range(4)]
    named = flow(4, [block(gates, [0, 1, 2, 3])], 4, registers=registers)
    build("grouped", named, 0, targets="forte", samples=[.25]*4,
          report_paths=[[.75, .25, .25, .75]])
    build("failed", adaptive, 1, targets="forte")
    identity = flow(1, [block([op("id", 0), op("measure", 0)], [0])], 1)
    build("identity", identity, 0, targets="h2", samples=[.5])
    folds = [op("t", 0), op("t", 0), op("rx", 1, angles=["pi/3"]), op("rx", 1, angles=["-pi/3"]),
             op("h", 2), op("h", 2)] + [op("measure", q, slot=q) for q in range(3)]
    build("folded", flow(3, [block(folds, [0, 1, 2])], 3), 0, targets="forte")
    build("simulation-only-error", named, 3, targets="forte", simulate=True, max_qubits=0)
    with patch("llvqm.h2._validator", side_effect=llvqm.core.UnknownCapability(
            "install python/requirements-h2.txt for H2 validation")):
        build("validator", named, 3, targets="h2")
    build("simulation", adaptive, 1, targets=["forte", "h2"], simulate=True, max_qubits=0)
    with patch("llvqm.metrics._memory_reader", side_effect=ImportError("No module named 'psutil'")), \
            patch("llvqm.search._check", side_effect=ImportError("No module named 'openqasm3'")):
        build("unverified", named, 3, targets="kingston")


if __name__ == "__main__":
    examples(Path(sys.argv[1]))
