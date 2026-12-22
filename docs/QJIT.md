# Specialize an open family on a running host

Use a source build with Lean and LLVM from the [setup guide](../README.md).
The [example](../examples/runtime-family.llq) loads one trusted Lean
producer. The host stays alive while each JSON line selects a type,
its dependent payload and a coefficient model. From the project root run

```sh
printf '%s\n' '{"model":"R3"}' '{"model":"Rinf"}' '{"model":"R3"}' |
  bin/llvqm qjit examples/runtime-family.llq --samples .25 > runs.jsonl
python3 - <<'PY'
import json
for line in open("runs.jsonl"):
    r = json.loads(line)
    print(r["model"], r["stage"], int(r["decoded"][0]))
PY
```

The three lines give `R3 3 0`, `Rinf 4 1` and `R3 3 0`. To pass several
requests on the command line, repeat `--request` in the same invocation.

```sh
bin/llvqm qjit examples/runtime-family.llq --samples .75 \
  --request '{"model":"Rinf","gate":"T"}' \
  --request '{"model":"Rinf","gate":"pi/16"}'
```

The example starts in |0⟩, applies H, eight copies of D and a final H,
then measures in the Z basis. Write Aₖ = ℤ[1/2, ζ₂ᵏ] for the ring generated
by one half and a primitive root of order 2ᵏ. R3 is A₃. Rinf is the union
of the Aₖ for k ≥ 3. A request uses one finite stage inside its model.

| Request | D | Stage | Exact operator | Ideal bit |
| --- | --- | --- | --- | --- |
| `{"model":"R3"}` | T | 3 | I | 0 |
| `{"model":"Rinf"}` | P(π/8) | 4 | X | 1 |
| `{"model":"Rinf","gate":"T"}` | T | 3 | I | 0 |
| `{"model":"Rinf","gate":"pi/16"}` | P(π/16) | 5 | H S H | 0 or 1, equally likely |

`{"model":"R3","gate":"pi/8"}` fails before QIR generation. The
stage check applies to each gate, even when the entire product has a
smaller realization. An error produces a JSON line with an `error` field.
The host accepts subsequent requests and the CLI exits with status 1 if
any request failed. `--samples` supplies the same row to each request.
Use `--seed` for reproducible draws or omit both flags for random draws.

## Use a type with no runtime representation

Run this from the project root with `PYTHONPATH=python`.

```python
from llvqm import Error, FamilySession

with FamilySession("examples/runtime-family.llq") as session:
    print(session.run({"model": "fixed"}, samples=[.75])["decoded"])
    try:
        session.run({"model": "choice"})
    except Error as exc:
        print(exc)
    request = {"model": "sized", "width": 2, "bits": [True, False]}
    print(session.run(request, samples=[.25, .75])["decoded"])
```

All three requests use the same Lean index `Hidden = Fin chosen`, where
`chosen` comes from classical choice with a proof that it is 2. The
first builds a single H without inspecting the index. The second supplies
only an existence proof, so `Evidence.require` rejects the missing
executable width. The third supplies an integer, checks an equality
`Hidden = Fin width` and checks the payload length before constructing
a `Vector Bool width`. It returns `[True, False]`. Neither enumeration
nor decidable equality on the index is required.

## Write a producer

Define `qjit : LLVQM.QJIT.Host sig` in a trusted `llq 1` file.
See the [typed interface](../LLVQM/RuntimeFamily.lean) and the
[generator, providers and selector](../LLVQM/Interference.lean).
Use `-I` or `FamilySession(..., paths=[...])` for built Lean imports.

1. `Host.select` converts classical JSON to a `Request sig`. Keep the
   index `T`, width `n` and `sig.Args T n` together. Supply executable
   values for every datum the generator needs. Lean erases proof fields.
2. `RuntimeFamily.generator` supplies a [FamilyV1](Guide.md#select-a-circuit-family)
   with an ordered measured reference for each admitted request. Declare
   extra allocation in `workspace`. `RuntimeFamily.realization` supplies
   a model and a finite stage with proofs of both bounds. Specialization
   checks the actual flow, allocation, coefficients and public bit order.
3. `Prepared.complete` checks the native bit count and runs the original
   dependent decoder. `Host.encode` serializes that result. Types, proofs,
   functions and the decoder stay in Lean. Only concrete data enters the IR.

Source and imported modules must be trusted. They execute with the user's
permissions. Lean checks executable definitions after erasure. The host
also rejects reachable partial, unsafe, foreign and `implemented_by`
producer definitions outside trusted runtime and compiler infrastructure.
These checks do not sandbox elaboration or bound resources. The local
backend defaults to 20 qubits with a hard limit of 24.

## What the record establishes

Each successful `llvqm.qjit/1` record includes the original request, the
SHA-256 of the top-level source, selected model, stage, data and workspace
sizes, public width, checked `ir`, exact and lowered IR hashes, samples,
native result and decoded value. `orc` contains the emitted QIR text,
entry point and hashes of the QIR and assembled bitcode. The source hash
covers the file alone. The record is a trace of this run and assumes a
trusted host. Each call rechecks the instance, lowers its numeric angles,
verifies fresh QIR, assembles it and invokes `lli --jit-kind=orc`. No
cross-request code cache is used.

The [generic proofs](../proofs/LLVQMProofs/RuntimeFamily.lean) connect
successful specialization to the reference, widths, allocation and decoder.
Covered calls lift exactly to the chosen model, preserving relative phase
including the controlled C₄ = −I regression. The [experiment proofs](../proofs/LLVQMProofs/Interference.lean)
establish individual gate coverage, the operator of the actual word and
the first two ideal readouts. Optimization transport assumes coverage of
the optimized calls as well. `accepted_instances` checks concrete positive
and negative cases by Lean reduction. A new producer still needs its own
semantic theorem about its reference and any promise to restore workspace.

Exact reasoning ends at the checked circuit and its mathematical
interpretation. Numeric lowering and LLVM ORC use binary64. Native
rounding, the runtime, code generation and JSON transport are tested
separately. Run `ci/check.sh proofs`, `ci/check.sh python` and
`ci/check.sh native` for the audit and [integration tests](../tests/test_qjit.py).
