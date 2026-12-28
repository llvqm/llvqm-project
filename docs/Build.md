# Build and recheck device files

From a built LLVQM checkout, choose all three offline profiles or repeat
`--target` for a subset. The native CLI handles Kingston and Forte directly.
H2 adds LLVM and uses the built-in [H2 reader](Artifacts.md#h2-bitcode).
The independent Python API uses `openqasm3` from `python/requirements.txt`
for Kingston and Quantinuum's validator from `python/requirements-h2.txt`
for H2.
Set `LLVM_BIN` to the directory containing the matching LLVM tools.
An explicit directory is authoritative. Otherwise LLVQM checks Homebrew,
versioned Linux installations such as `/usr/lib/llvm-18/bin`, then PATH.
The search skips Lean's private clang. A checkout uses Lean 4.36.0 on
PATH to elaborate source. Native bundles include the pinned frontend.
A built compiler can process `.llqir` without a source frontend.

Both LLQ 1 and [acyclic LLQ 2](ControlDevices.md) support offline build
and readback. For reproducible comparisons using measured branch counts
and versioned calibration and noise data, see [profile-guided placement](ProfileCost.md).

```sh
bin/llvqm build examples/bell.llq --target all --json > bell.json
bin/llvqm verify-build bell.json
bin/llvqm build examples/rotations.llq --target forte --bind theta=pi/3 --simulate
bin/llvqm build examples/adaptive.llq --target h2 --jit --samples .25,.75,.25,.75
```

```python
import llvqm

result = llvqm.build("examples/bell.llq", targets="all", output_dir="runs")
print(result["directory"], result["files"])
for name, device in result["devices"].items():
    print(name, device["verdict"], device["diagnostics"])
print(llvqm.recheck_build(result))
```

## Choose the operator contract

`--global-phase exact` is the default. It keeps the scalar, including the
existing `u3` convention. Use this for reusable or controlled circuits.
`--global-phase projective` is an explicit choice for a standalone artifact
with terminal measurements. A single static block, no reset and at least
one public measurement result are required. A failed request produces a
diagnostic. Search and correction limits never change the chosen mode.

```sh
bin/llvqm build examples/phase-family.llq --target all --global-phase projective \
  --report measured.html --json > measured.json
bin/llvqm verify-build measured.json
```

In Python pass `global_phase="projective"` to `llvqm.build`. Projective names
contain `.projective` before the device suffix. The manifest records
`globalPhase` and each checked candidate's `equivalence` object, including
the requested and effective modes, theorem, proof scope, correction counts
and residual. Its factor is ζ₈ raised to `zeta8Exponent` times exp(i a),
where `nativeAngle` encodes a in exact radians. The evidence binds these
fields to the selected file and its readback. Verification reconstructs
the witness from the original input and refuses changes to the contract,
measurement mapping, bound values or file. Keep the original input for
coherent reuse and rebuild it in exact mode. See the
[proof and cost comparison](Phase.md#standalone-measured-output).

## Search and verification

A build validates the source, optimizes it, replays the rewrite record,
then runs [verified search](Metrics.md) for every requested device.
Choose `--objective two-qubit`, `depth` or `total`, set `--budget` (1–64)
and set `--seed` to reproduce the search. Bind exact angles with a Python
mapping such as `bindings={"theta": "pi/3"}`. Use `--simulate` for a single
local comparison, `--samples` for explicit draws or `--jit` to compare
with LLVM too. This numerical check is separate from the Lean proof.

Each invocation creates a fresh directory below `-o` (default
`llvqm-build`). The JSON document's `directory` and `files` are the
authoritative list for this run. Only the selected, already checked files
are moved into place. If no file qualifies the empty directory is removed
and `directory` is null. Earlier runs remain in their own directories. The
result includes the checked source, profile revisions and sources, trials,
selected transformations, angle rounding bounds, [receipts](Artifacts.md)
and hashes. The published directory uses mode 0755 subject to the process
umask. Candidate files stay in a private staging directory until verified.
Keep this JSON with the files. It can contain the complete
circuit and parameter values.

An independent `verify-build` reconstructs each winning proposal from
the recorded IR and checks the existing bytes, without regenerating
the files or executing the original DSL. It also rebuilds the other
candidates that passed and compares their recorded costs, because the
choice of the winner depends on them. This takes up to about as long as the
build. Use `--directory` or the `directory` argument if the files have
moved. Rechecking a partial result keeps its original failure status.
It does not retest rejected candidates or devices, and it does not check
the recorded status of a [circuit family](Guide.md). A missing capability
of one device does not hide a definite failure of another one.
For older projective builds, replay retains the prefix kept by the
original compiler. The kernel checks every omitted scalar word even when
the current compiler could shorten a larger part of the circuit.

| Code | Meaning |
| --- | --- |
| 0 | Every selected device passed, including requested local checks |
| 1 | A violation, execution mismatch or processing error occurred |
| 2 | The CLI arguments were invalid |
| 3 | A required capability could not be verified and no definite failure occurred |

Top-level `diagnostics` includes the reasons for each unsuccessful device
tagged with its `device` name, alongside input, execution or report errors.
The full list of attempted plans remains in each device's search record.
A binding error is an input error. A missing adapter, unavailable JIT tool
or local capacity limit returns 3 when there is no definite failure. This
keeps files that passed their own checks. An observed simulation mismatch
or a circuit wider than the selected hardware still returns 1.

The local executors default to 20 qubits. See [the limits](Guide.md#follow-a-measurement-path)
before increasing `--max-qubits`. Kingston shares joined continuations.
Its structured representation has a safety limit of 100,000 block visits.
Exceeding this internal limit leaves the check unverified.

With all profiles selected, `adaptive.llq` demonstrates partial success.
The pinned Kingston subset forbids measurement within a conditional.
Forte accepts terminal readout without feedback. H2 can keep this circuit's
branches. The run writes only `h2.bc`, reports both diagnostics and exits
with status 1. No build command submits a job.

Use [offline reports](Reports.md) to inspect per-device decisions, compare candidates and trace a sampled path back to the circuit. The [debugger](Debugging.md) also accepts explicit comparison stages.
