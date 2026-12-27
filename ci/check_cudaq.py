"""Compile exported CUDA-Q C++ against an optional local simulator SDK."""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE/"python"))
import llvqm
from llvqm.core import block, flow, instruction as op

TARGETS = ("qpp-cpu", "nvidia")
ATOL = 1e-10
SHOTS = 1024
QFT = (0.5, 0.5j, -0.5, -0.5j)
FAMILY = BASE/"examples"/"phase-family.llq"


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def measured(ops, *, reverse=False):
    reads = [op("measure", 0, slot=5), op("measure", 1, slot=3)]
    return flow(2, [block([*ops, *reads], [3, 5] if reverse else [5, 3])], 2)


def basis(n, index, factor=1):
    return tuple(factor if i == index else 0 for i in range(1 << n))


def vocabulary():
    ops = [op(g, 0) for g in "id x y z h s sdg t tdg sx".split()]
    ops += [op(g, 0, angles=["pi/4"]) for g in "rx ry rz p".split()]
    ops += [op(g, 0, angles=["pi/4", "-pi/2", "pi"]) for g in ("U", "u3")]
    ops += [op("gphase", angles=["pi/2"])]
    ops += [op(g, 0, 1) for g in "cx cy cz ch swap".split()]
    ops += [op(g, 1, 0, angles=["pi/4"]) for g in "crx cry crz cp".split()]
    ops += [op("cu", 0, 1, angles=["pi/2", "pi/4", "pi/8", "pi/16"]),
            op("ccx", 0, 1, 2), op("cswap", 1, 2, 0)]
    return flow(3, [block([op("h", 1), op("h", 2), *ops])], 0)


def fixtures():
    for i, key in enumerate(("00", "10", "01", "11")):
        gates = [op("x", k) for k in range(2) if i & (1 << k)]
        yield "basis-"+key, measured(gates), basis(2, i), {key: key}
    x = op("x", 0)
    yield "reversed", measured([x], reverse=True), basis(2, 1), {"10": "01"}
    for i, j in ((0, 1), (1, 0)):
        gates = [x, op("cx", i, j)]
        key = "11" if i == 0 else "10"
        yield f"cx-{i}-{j}", measured(gates), basis(2, 3 if i == 0 else 1), {key: key}
    # Two adversarial circuits have the same probabilities as the positive QFT.
    for name, angle, permute in (("qft", "pi/2", True), ("wrong-sign", "-pi/2", True),
                                 ("missing-swap", "pi/2", False)):
        gates = [x, op("h", 1), op("cp", 0, 1, angles=[angle]), op("h", 0)]
        if permute:
            gates.append(op("swap", 0, 1))
        expected = QFT
        if name == "wrong-sign":
            expected = tuple(z.conjugate() for z in QFT)
        elif not permute:
            expected = (QFT[0], QFT[2], QFT[1], QFT[3])
        yield name, measured(gates), expected, {k: k for k in ("00", "10", "01", "11")}
    for n in (1, 4, 8):
        bits = ",".join(["true"] + ["false"]*(n-1))
        ir = llvqm.load(FAMILY, f"measured {n} #v[{bits}] with stage 3 {n}")
        key = "1" + "0"*(n-1)
        z = {1: complex(1, 1)/math.sqrt(2), 4: -1, 8: 1}[n]
        yield f"phase-{n}", ir, basis(n, 1, z), {key: key}
    yield "controlled-4", llvqm.load(FAMILY, "controlled 4"), basis(5, 1), {"10000": "1"}
    # Include every source gate in a single asymmetric, coherent experiment.
    # Compare against the pre-optimization state from the Lean executor.
    ir = vocabulary()
    ref = llvqm.kernel(ir, "observe", cursor=len(ir["blocks"][0]["ops"]), maxAmplitudes=8)
    amplitudes = tuple(complex(*pair) for pair in ref["state"]["amplitudes"])
    yield "vocabulary", ir, amplitudes, {format(i, "03b"): "-" for i in range(8)}


def compare(actual, expected):
    require(len(actual) == len(expected), "incomplete state")
    require(all(math.isfinite(abs(z)) for z in actual), "nonfinite amplitude")
    error = max(abs(x-y) for x, y in zip(actual, expected, strict=True))
    require(error <= ATOL, f"ordered amplitude error {error} exceeds {ATOL}")
    return error


def validate(name, text, expected, keys):
    state, counts = {}, {}
    for row in text.splitlines():
        kind, a, b, c = row.split()
        if kind == "amplitude":
            index, value = int(a), complex(float(b), float(c))
            require(index not in state and math.isfinite(abs(value)), "duplicate or nonfinite amplitude")
            state[index] = value
        elif kind == "sample":
            require(a in keys and b == keys[a] and a not in counts and int(c) > 0, "invalid sample mapping")
            counts[a] = int(c)
        else:
            raise ValueError(f"unexpected output {kind}")
    require(set(state) == set(range(len(expected))), "incorrect state indices")
    actual = tuple(state[i] for i in range(len(expected)))
    error = compare(actual, expected)
    require(sum(counts.values()) == SHOTS, "incorrect sample total")
    if name != "vocabulary":
        require(counts.keys() == keys.keys(), "incorrect sampled keys")
    if len(keys) == 4:
        require(all(abs(c / SHOTS - 0.25) < 0.125 for c in counts.values()), "unexpected QFT frequencies")
    result = dict(name=name, maximumError=error, samples=counts, public=keys)
    if name in ("wrong-sign", "missing-swap"):
        require(all(abs(abs(z)**2 - 0.25) <= ATOL for z in actual), "mutation changed probabilities")
        try:
            compare(actual, QFT)
        except ValueError:
            result["rejectedAsPositiveQFT"] = True
        else:
            raise ValueError("positive QFT check accepted a mutation")
    return result


# Independently place the generated coherent kernel under quantum control.
# Also check the runtime state, so an unintended CPU fallback cannot pass a GPU run.
CONTROL = r"""
#define LLVQM_CUDAQ_LIBRARY
#include "coherent.cpp"
__qpu__ void interfere() {
  cudaq::qvector q(5);
  h(q[0]);
  cudaq::control(llvqm_apply, q[0], q.back(4));
  h(q[0]);
}
int main() {
  auto state = cudaq::get_state(interfere);
  std::cout << (state.get_precision() == cudaq::SimulationState::precision::fp64)
            << " " << state.is_on_gpu() << "\n";
  std::cout << std::setprecision(17);
  for (int i = 0; i < 32; ++i) {
    std::vector<int> bits(5);
    for (int k = 0; k < 5; ++k) bits[k] = (i >> k) & 1;
    auto z = state.amplitude(bits);
    std::cout << z.real() << " " << z.imag() << "\n";
  }
}
"""


def invoke(cmd, *, cwd=None):
    run = subprocess.run(cmd, capture_output=True, text=True, cwd=cwd, timeout=300)
    if run.returncode:
        raise ValueError(f"{Path(cmd[0]).name} failed ({run.returncode})\n{(run.stderr + run.stdout)[-2400:]}")
    return run.stdout


def execute(compiler, target, folder, name, source):
    flags = ["--target", target]
    if target == "nvidia":
        flags.extend(["--target-option", "fp64"])
    if sys.platform == "darwin" and os.environ.get("SDKROOT"):
        flags.append("-isysroot" + os.environ["SDKROOT"])
    cpp = folder/(name+".cpp")
    cpp.write_bytes(source)
    exe = folder/name
    invoke([compiler, *flags, cpp, "-o", exe], cwd=folder)
    return invoke([exe], cwd=folder)


def validate_control(text, expected):
    counts = {}
    for line in text.splitlines():
        tag, bits, count = line.split()
        require(tag == "sample" and bits in expected and bits not in counts, "unexpected control output")
        counts[bits] = int(count)
    require(sum(counts.values()) == SHOTS, "incorrect control sample total")
    for bits, probability in expected.items():
        require(abs(counts.get(bits, 0)/SHOTS - probability) < 0.125,
                f"unexpected control frequency for {bits}")
    return counts


def check_target(target, compiler, report):
    if compiler is None:
        return dict(status="unavailable", reason="nvq++ is not on PATH")
    report["compiler"] = invoke([compiler, "--version"]).strip()
    targets = invoke([compiler, "--list-targets"]).split()
    if target not in targets:
        return dict(status="unavailable", reason=f"nvq++ does not list {target} on this host")
    with tempfile.TemporaryDirectory(prefix="llvqm-cudaq-") as tmp:
        folder = Path(tmp)
        reusable = llvqm.load(FAMILY, "coherent 4")
        cpp = llvqm.export(reusable, "cudaq")
        (folder/"coherent.cpp").write_bytes(cpp)
        probe = execute(compiler, target, folder, "control", CONTROL.encode()).splitlines()
        require(probe and probe[0] == ("1 1" if target == "nvidia" else "1 0"),
                "unexpected simulator precision or processor")
        values = [complex(*map(float, line.split())) for line in probe[1:]]
        report.update(precision="fp64", gpu=target == "nvidia",
                      coherentSHA256=hashlib.sha256(cpp).hexdigest(),
                      externalControlError=compare(values, basis(5, 1)))
        for name, ir, expected, keys in fixtures():
            source = llvqm.export(ir, "cudaq")
            output = execute(compiler, target, folder, name, source)
            row = validate(name, output, expected, keys)
            row["sourceSHA256"] = hashlib.sha256(source).hexdigest()
            report["cases"].append(row)
            print(f"{target} {name} passed", file=sys.stderr, flush=True)
        # The retry returns parity of a geometric count. The feedback
        # program flips a spectator on every one and returns both parities.
        for name, inputs, expected in [
            ("first-hit-v2", {"want": True}, {"0": 1/3, "1": 2/3}),
            ("feedback-v2", {"rounds": "3"}, {"00": 0.5, "11": 0.5}),
        ]:
            ir = llvqm.load(BASE/"examples"/(name+".llq"), verify_only=True)
            source = llvqm.export(ir, "cudaq", inputs=inputs)
            output = execute(compiler, target, folder, name, source)
            counts = validate_control(output, expected)
            report["cases"].append(dict(name=name, samples=counts,
                                        sourceSHA256=hashlib.sha256(source).hexdigest()))
            print(f"{target} {name} passed", file=sys.stderr, flush=True)
    return dict(status="passed")


def assess(target):
    report = dict(target=target, llvqm=llvqm.__version__, system=platform.system(), machine=platform.machine(),
                  tolerance=ATOL, shots=SHOTS, cases=[])
    try:
        report.update(check_target(target, shutil.which("nvq++"), report))
    except (ValueError, OSError, subprocess.SubprocessError) as exc:
        report.update(status="failed", reason=str(exc))
    return report


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--target", choices=TARGETS, required=True)
    args = cli.parse_args()
    result = assess(args.target)
    print(json.dumps(result, indent=2, allow_nan=False))
    return {"passed": 0, "failed": 1, "unavailable": 3}[result["status"]]


if __name__ == "__main__":
    raise SystemExit(main())
