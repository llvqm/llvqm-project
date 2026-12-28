# qJIT with LLVM ORC

For measurement feedback, runtime loops and live sessions, see
[version 2 control](#version-2-control). For a typed Lean producer,
use the version 1 interface below. See the [setup guide](../README.md)
for the LLVM tools.

## Specialize a version 1 family on a running host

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
any request failed. If the host itself stops, each remaining request gets
an `error` line too. `--samples` supplies the same row to each request.
Use `--seed` for reproducible draws or omit both flags for random draws.

To sample one instance several times, add `--shots`. The host specializes
the family once, LLVM runs all shots in one batch, and the host decodes
each of them. `--counts` groups the shots by decoded value.

```sh
bin/llvqm qjit examples/runtime-family.llq --shots 1000 --seed 1 --counts \
  --request '{"model":"Rinf","gate":"pi/16"}'
```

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

`session.run(request, shots=1000, seed=1)` runs several shots of one
instance, and `rows=[[.25], [.75]]` supplies the draws of each shot. If an
exception such as Ctrl-C interrupts the exchange with the host, or if the
host stops, later calls raise an `Error`. Open a new session then.

## Write a producer

Define `qjit : LLVQM.QJIT.Host sig` in a trusted `llq 1` file.
See the [typed interface](../LLVQM/RuntimeFamily.lean) and the
[generator, providers and selector](../LLVQM/Interference.lean).
Use `-I` or `FamilySession(..., paths=[...])` for built Lean imports.

1. `Host.select` converts classical JSON to a `Request sig`. Keep the
   index `T`, width `n` and `sig.Args T n` together. Supply executable
   values for every datum the generator needs. Lean erases proof fields.
   Work in two steps, as in the sketch below.
2. `RuntimeFamily.generator` supplies a [FamilyV1](Guide.md#select-a-circuit-family)
   with an ordered measured reference for each admitted request. Declare
   extra allocation in `workspace`. `RuntimeFamily.realization` supplies
   a model and a finite stage with proofs of both bounds. Specialization
   checks the actual flow, allocation, coefficients and public bit order.
3. `Prepared.complete` checks the native bit count and runs the original
   dependent decoder. `Host.encode` serializes that result. Types, proofs,
   functions and the decoder stay in Lean. Only concrete data enters the IR.

A `Request sig` contains a type, so it lives one universe above ordinary
data. One `do` block cannot both read JSON fields and return the request.
Parse the JSON into an ordinary value first, then build the request from
it with `match`.

```lean
def parse (input : Lean.Json) : Except String Bool :=
  input.getObjValAs? Bool "swapped"

def select (input : Lean.Json) : Except String (Request sig) :=
  match parse input with
  | .error e => .error e
  | .ok swapped => .ok ⟨Unit, 2, swapped⟩
```

If the compiled circuit differs from the reference, the error names the
first difference, for example `block 0, operation 1: compiled cx [0, 1],
declared cx [1, 0]`. Write angles as the body does. The comparison treats
`2*pi/8` and `pi/4` as different.

Source and imported modules must be trusted. They execute with the user's
permissions. Lean checks executable definitions after erasure. The host
also rejects reachable partial, unsafe, foreign, `initialize` and `implemented_by`
producer definitions outside trusted runtime and compiler infrastructure.
It follows `@[csimp]` replacements for the producer and for the generated
call to `Host.serve`. Local rules can disappear from the attribute map,
so it treats every declaration of type `@f = @g` outside `Init`, `Lean`
and `Std` as a possible replacement of `f` by `g`. The proofs of the producer may
depend on `propext`, `Classical.choice` and `Quot.sound` only. This rules
out `sorry`, `native_decide` and axioms of your own. Lean's warnings about
the source go to standard error. These checks do not sandbox elaboration
or bound resources. The local backend defaults to 20 qubits with a hard
limit of 24.

## What the record establishes

Each successful `llvqm.qjit/1` record includes the original request, the
SHA-256 of the top-level source, selected model, stage, data and workspace
sizes, public width, checked `ir`, exact and lowered IR hashes, samples,
native result and decoded value. With `shots` or `rows` the last three are
listed per shot under `shots`. `--counts` replaces this list by `counts`.
`orc` contains the emitted QIR text, entry point and hashes of the QIR, the
batch driver and the assembled bitcode. `bitcodeSha256` covers the output
of `llvm-as` for the QIR followed by the driver (`_DRIVER` in
[qir.py](../python/llvqm/qir.py)), read from standard input. The same LLVM
build gives the same hash for the same QIR and driver. The source hash
covers the file alone. The record is a trace of this run and assumes a
trusted host. Each call rechecks the instance, lowers its numeric angles,
verifies fresh QIR, assembles it and invokes `lli --jit-kind=orc`. Only the
compiled C runtime is shared between the requests of a session. It contains
no circuit.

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

## Version 2 control

For a portable LLC 2 or LLQ 2 program, each request supplies the named
classical inputs to the same graph. Use JSON Booleans for `Bool` and
canonical decimal strings for `Nat`. Source is elaborated once. Requests share the compiled
C runtime and each request gets its own checked module. Data-only LLCIR 2 and
LLQIR 2 files go straight to the checker.

```sh
bin/llvqm qjit examples/parity-v2.llcir --request '{"n":"6"}' --request '{"n":"7"}'
bin/llvqm qjit examples/first-hit-v2.llq --samples .75,.25 --request '{"want":true}'
printf '3\n8\n1\n' | bin/llvqm run examples/first-hit-v2.llqir \
  --inputs '{"want":true}' --samples .75,.25 --session --jit
```

The first two decoded vectors are `[false]` and `[true]`. The retry takes
two draws and returns `[false]` after 12 steps. A `llvqm.qjit/2` record
includes the input, checked graph digest, hashes of the private LLVM
module and bitcode, and the returned bits as `decoded`. For quantum
shots it records the draw row or seed. The command accepts `--shots`,
`--counts`, `--bind` and a per-shot `--max-steps`. A failed request
produces an error line and leaves the next request independent.

For a single input use `run --jit` or the Python API.

```python
from llvqm import ControlSession

with ControlSession("examples/first-hit-v2.llqir", {"want": True},
                    samples=[.75, .25], jit=True, trace_limit=12) as shot:
    assert shot.advance(3)["draws"] == 1
    print(shot.snapshot())
    assert shot.run()["bits"] == [False]
    shot.restart(samples=[.25])
    assert shot.run()["bits"] == [True]
```

The checker applies the [QIR range and angle checks](ClassicalControl.md#direct-export)
before LLVM sees the program. Every port needs a value. If a natural
operation cannot be certified within 64 bits, use the default Lean
interpreter for arbitrary precision. Explicit Lean callbacks require
source execution there. The default state limit is 20 qubits. The local
runtime allows at most 24 qubits and one million static measurement
sites. Repeated visits to one site reuse its slot.

The [worker](../python/llvqm/control_jit.py) generates fresh LLVM from
the checked graph. It uses [LLVM ORC](https://llvm.org/docs/ORCv2.html)
to compile one function containing all blocks.
A conditional branch chooses its successor when executed. This requires
no path enumeration, loop unrolling or per-branch compilation.
The [private runtime](../native/control.c) suspends the live call before
each requested instruction boundary, preserving SSA values, amplitudes
and draw position. A terminator takes one step. Extra LLVM instructions
for a transfer or arithmetic expansion take no additional steps. These
probes appear only in the local module. The exported QIR stays independent
of the LLVQM session protocol.

Use `jit=True` with `run`, `run_shots`, `run_samples`, `ClassicalSession`
or `ControlSession`. One live session reuses its ORC module across shots.
Each restart clears quantum state, output and trace and advances the
shot index. A running shot can resume only in its open session. The
seeded stream and explicit draw consumption follow the
[Lean shot protocol](ClassicalControl.md#run-and-resume-a-quantum-shot).
