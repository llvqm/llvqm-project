# LLQ 1 and LLVQM user guide

## Migration to 0.1.0

Check `bin/llvqm --version` after `lake build` and `llvqm.__version__` in Python. The previous development tree displayed `1.0.0`. Install the source candidate in a fresh directory, recreate its Python environment, and point `PYTHONPATH` at that directory's `python/`. Clear an old `LLVQM_ROOT` or `LLVQM_PYTHON` override. Compile and verify again for a release decision. Keep older manifests with their own binaries and output files.

- The standalone IR still uses `llvqm.ir/1`. Validate existing data with `bin/llvqm verify input.llqir`. A legacy line-oriented LLQ program must be rewritten as a Lean DSL file with `llq 1` and an entry point. See [the first example](../examples/choose.llq).
- Keep `verify` for source or data validation and `check-isa` for a supplied physical circuit. `export --target ibm-kingston-composer-v1` remains the logical Composer route. For physical placement, constraints and per-file checks, use `build --target kingston`, `forte`, `h2` or `all`.
- Preserve the existing `u3` scalar phase in imported or hand-written gates. See [phase corrections](Phase.md). Bind all free parameters before a device build. The compiler can use one initially zero auxiliary wire for exact phase correction. If both strategies are available, `--objective` ranks them by cost and ties favor fewer wires. Use `--budget 1` to keep the baseline that allocates a wire only for a determinant obstruction.
- For older Lean or Python integrations, migrate to the [typed linking example](../examples/Linked.lean) or the [public build API](Build.md). A successful simulator run alone gives no verdict on physical files.

## LLC 1 classical control

Use LLC 1 to test control logic before connecting it to quantum measurements.
An LLC program uses the LLQ version with the same number. In the
[XOR example](../examples/parity.llc), changing only the header to `llq 1`
makes the file an LLQ 1 program with the same public bits.

```lean
llc 1

def parity (a b : Bool) : Circuit Bool := do
  return a ^^ b

#run parity true false
```

After `lake build`, run these commands from the project root.

```sh
bin/llvqm run examples/parity.llc
bin/llvqm run examples/parity.llc --json
bin/llvqm verify examples/parity.llc
bin/llvqm compile examples/parity.llc -o parity.llcir
bin/llvqm verify parity.llcir
bin/llvqm verify parity.llcir --from llqir
```

The first run prints `1`. JSON output contains `{"bits":[true]}`.
Use `--from llc` to read source from standard input. A file has one
`#run` expression of type `Circuit α` with a [readout](#define-a-readout).
Use `#run (pure true : Circuit Bool)` to return a constant. Supply inputs in
the expression itself. LLC 1 does not use `--entry`, angle bindings, samples,
shots or the simulator.

### Evaluate in Lean

In a `.lean` file, import `LLVQM` and reuse the definition directly.

```lean
import LLVQM

def parity (a b : Bool) : Circuit Bool := do
  return a ^^ b

#eval LLVQM.runClassical (parity true false)  -- Except.ok true
#eval LLVQM.runClassical (parity true true)   -- Except.ok false
```

The `LLVQM.runClassical` term checks the argument and its dependencies before
evaluation. It returns a typed `Result α`, propagating `Circuit.fail`.
The [selection example](../examples/select.llc) takes the Boolean argument
that [dependent.llq](../examples/dependent.llq) obtains by measuring a qubit.
With the example's index and rule, `false` returns `Flag.on` (bit 1) and
`true` returns `Flag.off` (bit 0).

### Source checks

The `.llc` frontend checks the whole file, including unused declarations,
unselected branches, referenced instances and declarations after `#run`.
It follows dependencies into imported helpers. An unrelated quantum
definition in an imported module is fine. Quantum allocation, gates
(including zero-wire `gphase`), measurement, reset, barriers and direct
quantum circuit constructors are forbidden. The selected entry is held
until all checks succeed. An error leaves the output file untouched.

Use definitions, abbreviations, inductive types, structures, instances,
theorems, namespaces, sections, variables, `open` and `deriving`.
Other top-level commands, including `#eval` and `#circuit`, are rejected
in `.llc` files. Keep interactive evaluation in a `.lean` file.
Only use trusted Lean code and imports. The checks concern the circuit DSL
and do not sandbox elaboration or module initialization.

### LLCIR 1

A `.llcir` file stores the result for one set of inputs. To change the result,
edit the source and evaluate it again. The data is a strict subset of
[LLQIR 1](#standalone-ir). Existing LLQIR readers can read the same JSON.
`LLVQM.LLC.readIR` additionally checks the classical restrictions.

| Field | LLCIR 1 requirement |
| --- | --- |
| `format` | `llvqm.ir/1` |
| `qubits`, `params`, `coefficients` | Zero qubits, no parameters, default LLQIR coefficients |
| `blocks` | One return block with empty `ops`, `test = -1` and both targets zero |
| `output` | Constants only, with `-1` for false and `-2` for true |
| `registers` | LLQIR register order and widths, default name `out` |

The example returns `[-2]`. With both arguments true it returns `[-1]`.
`Unit` has width zero and returns `[]`. Use the original `Readout α` to
recover a custom type. IR validation alone cannot certify unused declarations
in the source. Use `verify` for `.llcir` and `run` for `.llc`.

## From build to diagnosis

With the [full dependencies](../README.md#compile-for-three-devices), use the same draws to compare the original and optimized circuit with LLVM. These commands also exercise a feedback circuit that H2 accepts.

```sh
bin/llvqm build examples/adaptive.llq --target h2 --samples .25,.75,.25,.75 \
  --jit --report adaptive.html --json > adaptive.json
bin/llvqm verify-build adaptive.json
bin/llvqm debug examples/adaptive.llq --samples .25,.75,.25,.75 --break measure --occurrence 3
bin/llvqm debug examples/adaptive.llq --samples .25,.75,.25,.75 --diff --jit
bin/llvqm report adaptive.json --path-samples .25,.25,.25 -o paths.html
```

Select a measurement in [the HTML report](Reports.md) to see the mapped source and draw. To compare all devices, replace `--target h2` with `--target all`. Expect exit 1 for this example. The H2 file remains available even when Kingston and Forte reject features. Keep the original exit code in CI.

Use [build and recheck](Build.md) for status handling and Python, [constraint profiles](../profiles/README.md) for the supported subsets, [metrics](Metrics.md) for candidate selection and [debugging](Debugging.md) for replay, stepping, comparison and reduction.

## How compilation works

LLVQM replaces the first line, `llq 1`, with `import LLVQM` and passes the remaining lines to Lean unchanged. Lean looks for modules in the project's `.lake/build/lib/lean` directory, directories supplied with `-I`, and `LEAN_PATH`. LLVQM follows the dependencies of compiled `.olean` files and reports the import chain if it reaches `Mathlib`.

**Only compile trusted source.** The dependency check does not sandbox Lean commands.

### Choose an entry point

Use `#run expression` to select one circuit in a file. To specify output registers or a coefficient theory, use `#circuit expression with { ... }`. See the [rotation example](../examples/rotations.llq) for a complete configuration.

Passing `--entry 'expression'` overrides the file's selection and uses the default compiler settings. Include a configuration in the same argument to declare parameters, register names, coefficients or the branch limit. In Lean, use `LLVQM.compile body cfg`.

```sh
bin/llvqm run examples/rotations.llq --entry 'interference with { params := ["theta"] }' \
  --bind theta=pi --samples .75
```

### Choose a finite coefficient stage

Use `with { coefficients := LLVQM.Coefficients.dyadic 3 }` to select
A₃. For any natural k ≥ 3, the declaration denotes Aₖ = ℤ[1/2, ζ₂ᵏ]
inside ℂ with complex conjugation. The reserved theory name
`llvqm.dyadic/<k>`, the feature list and both Hadamard equations survive
source and IR round trips. In the existing data format the equations
specify that h is self-adjoint and 2 h² = 1. The half feature supplies
the inverse of two. A coefficient map must also preserve the involution.

An exponential with a rational number of turns belongs to the selected
phase domain when its reduced denominator divides 2ᵏ. The phase gate
`p(pi/4)` uses 1/8 turn. A rotation `rz(pi/4)` uses ±1/16 turn, so it
needs at least A₄. The validator checks the half angles used by rotations
and the residual phase in `u3`. For `u3(θ,φ,λ)` it checks θ/2, φ, λ
and the combined scalar angle −(θ+φ+λ)/2. This admits
`u3(pi/2,pi/4,7*pi/4)` in A₃, while `u3(pi/2,pi/4,0)` needs A₄.
Bindings are checked again before
simulation or target lowering. Nonzero rational radians and odd factors in
the reduced denominator of a turn are outside this domain.

The numerical backend uses the complex embedding before rounding. Its
machine literals no longer carry a finite stage assertion. Finite-field
realizations support algebraic comparisons only. Sampling requires a
separate probability interpretation.

The [stage operators](../proofs/LLVQMProofs/StageOperators.lean) use
`Instruction k n θ` to pair each addressed call with evidence that the
entries of its complex matrix lie in Aₖ. The embedding determines that
lift uniquely. The proofs cover wire controls, products, adjoints and
algebraic sums of squared amplitudes for a specified output event.
The typed lift is an additional proof obligation. Passing the executable
angle checks alone does not construct a Lean proof for a new gate.

The [finite-field test](../proofs/LLVQMProofs/FiniteField.lean) builds an
actual ring map from A₃ by evaluating integer polynomials and clearing
powers of two. The cyclotomic minimal polynomial makes the result
independent of the expression. In F₇[i] with i² = −1, conjugation is
x ↦ x⁷, h maps to 2, 1/2 to 4 and ζ₈ to 2(1+i). The image has order 8
and norm one. The identity involution fails the same test. Every norm-one
element satisfies x⁸ = 1 here, ruling out a primitive sixteenth root with
this involution. The same tensor identity is checked over ℂ and F₄₉ for
every N. Only the complex model is used to simulate measurements.

### Select a circuit family

A trusted `llq 1` producer can expose a [`QJIT.FamilyV1 sig`](../LLVQM/Family.lean).
The suffix versions the Lean interface. The source retains the generator.
An ordinary `#run` or `#circuit` can provide a default instance in the same file.
For example, use [family.llq](../examples/family.llq) unchanged for both requests.

```sh
bin/llvqm compile examples/family.llq \
  --entry 'loadV1.measured (request 4 #v[true,false,false,true]) with outputConfig 4' \
  -o four.llqir
bin/llvqm opt four.llqir -o short.llqir
bin/llvqm run short.llqir --samples .25,.25,.25,.25
bin/llvqm run examples/family.llq \
  --entry 'loadV1.measured (request 8 #v[false,true,true,false,false,true,false,false]) with outputConfig 8' \
  --seed 1
```

The public bits are `1001` and `01100100`. The Lean `Request` carries a type,
the natural number N and a payload indexed by N. The example uses
`Vector Bool N`, allocates `Vector Qubit N` and returns `Vector Bool N`.
The signature determines the public width and decoder. The producer declares
the additional allocation with `workspace` and can reject unsupported requests
with `admitRequest` before building the circuit. The compiler checks the actual
allocation, register widths and concrete flow. Pass `with` at each selection
to keep the intended coefficient declaration and register names.

Lean callers use `(loadV1.measured r).compile cfg` to obtain a checked program,
or `loadV1.prepare r cfg` for typed decoding. For reuse, select
`loadV1.coherent (request 2 #v[true,false])` with zero public bits. This
entry omits the readout and rejects internal measurements, resets and
classical branches. Quantum controls remain ordinary gates. If the body
uses workspace, the producer must show that for **every** input on the
data wires it returns all initially zero workspace wires to |0⟩, with no
remaining entanglement, before reuse. Without that guarantee the operator
acts on the data and workspace together. Checking the allocation and
absence of measurements does not establish this property.

A proof-carrying producer supplies a generator, a reference graph for each
supported request and a theorem about that graph. Set `FamilyV1.reference`
for measured instances and `FamilyV1.coherentReference` for the body alone.
Each returns `some (fun _ => blocks)` or `none`. The compiler compares the
full declared graph against each successful specialization. A mismatch
rejects the request, including a difference in readout order. See the
[phase generator](../LLVQM/PhaseFamily.lean) for both forms.

A source build records `input.family.status` in its manifest and HTML report.
`unproved` means the entry had no reference. `reference-checked` means that
the graphs agreed for this request. A semantic theorem about the reference
is a separate obligation. Neither label changes the device verdict.
The status is recorded at build time. `verify-build` checks the recorded
IR and does not rerun trusted Lean source, so it does not confirm the
status, and the report shows it as recorded. A plain `.llqir` carries no producer claim.

Length and type mismatches fail during Lean elaboration. The empty request
`request 0 #v[]` produces zero wires and an empty result. A physical format
such as Forte still requires positive width. Execution limits, including
`--max-qubits`, apply to each concrete instance. Only the checked instance
is serialized to data-only `.llqir`. Source and selection expressions must
both be trusted.

For selection after startup, use [a live qJIT family](QJIT.md).
The same host accepts one JSON request per line, checks each selected
instance, invokes LLVM ORC and applies its typed decoder.

### Check the operator before reading it out

[phase-family.llq](../examples/phase-family.llq) prepares a Boolean vector
with X gates, applies C_N and reads wire i into bit i. Its coherent entry
contains just C_N. The source applies T, T, H three times per wire, giving
the product (HT²)³ in matrix order. The empty product is the identity.

```sh
bin/llvqm compile examples/phase-family.llq --entry 'coherent 1' -o scalar.llqir
bin/llvqm run examples/phase-family.llq \
  --entry 'measured 4 #v[true,false,true,false] with stage 3 4' --seed 1
bin/llvqm run examples/phase-family.llq --entry 'controlled 4' --seed 1
```

An `EntryV1` can provide a reference graph in addition to its generator.
The compiler compares all of the actual blocks, classical edges, allocation,
coefficient declaration, register order and output slots before returning.
The [specialization theorems](../proofs/LLVQMProofs/PhaseFamily.lean) use
this check to relate a successful compilation to the generator's declared
program. For every N, the body multiplies the incoming operator by ζ₈^N.
The result of the second example is `1010`. In the third, the controlled
minus sign produces `1` in the X basis. The unmeasured operator theorem
distinguishes phases that sampling the second example alone cannot detect.

### Control branch expansion

A Lean function that builds a `Circuit α` can take types, values, dependent types, functions, and proofs as arguments. Computations performed during compilation must be executable and terminate.

The compiler compares the two continuations of each `measure` before assigning global measurement IDs. A result that is unused or returned directly adds no conditional. A conditional with gate-only arms can rejoin before a common measurement. For example, [feedback.llq](../examples/feedback.llq) measures the second wire once after a conditional X. Run `bin/llvqm build examples/feedback.llq --target kingston` to check that layout.

A block that only collects measurements compiles without enumerating their
values, in time proportional to its length. Start with an empty `Array Bool`,
append every measured value in order and read the array only in the vector
that you return. Loops can be nested or follow each other. Gates, resets, new
qubits, conditions on loop indices and calls to helper functions can stand
between the observations.

```lean
def parity (a b s : Qubit) : Circuit Unit := do
  cx a s
  cx b s

def syndrome (rounds d : Nat) : Circuit (Vector Bool (rounds*(d-1))) := do
  let qs ← (Vector.range d).mapM fun _ => qubit
  let s ← qubit
  let mut bits : Array Bool := #[]
  for _ in [:rounds] do
    for i in [:d-1] do
      if h : i + 1 < d then
        parity qs[i] qs[i+1] s
        bits := bits.push (← measure s)
        reset s
  return Vector.ofFn fun i => bits.getD i.val false
```

Lean checks this by leaving the type of a measured bit open in the elaborated
block. A block that uses a measured value in a gate, an operand, an angle, a
condition or a computation such as `!b` keeps a continuation for each outcome,
also if a helper function does so. A helper can itself return measured bits as
a `Bool` or a `Vector Bool n`. The returned vector has to list consecutive
measurements in the order of their execution, and can end with a constant, as
from `getD`. Another order, an omitted measurement in between, a pair of
vectors and a function that calls itself still enumerate the values. Discarded
results consume draws in either case.

An arbitrary Lean function on a measured `Bool` still requires examining both outcomes. The number of cases can be exponential even when their final IR is compact. By default `maxBranches` allows 65,536 distinct conditional blocks. The separate continuation visit limit is the greater of 1,048,575 and 16 times `maxBranches`. Set the budget with `#circuit body with { maxBranches := 128 }`. For a large final readout, prefer the direct vector forms below.

End a circuit with `measureAll qs` to return each measurement in wire order. Use `measureWith qs Vector.reverse` to return the results in reverse order while consuming samples in the original order. Both forms compile without enumerating the possible bit strings.

The function passed to `measureWith` selects references to measurements. It can repeat or omit results and insert known bits with `.fixed`. The following circuit measures all three wires in order, keeps the second result private, and returns four bits.

```lean
def selected : Circuit (Vector Bool 4) := do
  let qs ← (Vector.range 3).mapM fun _ => qubit
  measureWith qs fun bits => #v[bits[2], bits[0], bits[2], .fixed true]
```

Exporting to `.llq` preserves this distinction between measurement order and public output order. Binding the returned vector with `←` and passing its Boolean values to a continuation can still require branch expansion.

## Operations and output

| Expression | Effect |
| --- | --- |
| `qubit` | Allocate a qubit in the computational basis state &#124;0⟩. |
| `gate .h a` | Apply a Hadamard gate to `a`. |
| `cx a b` | Use `a` as the control and `b` as the target. |
| `applyGate .ccx [a,b,c]` | Use `a` and `b` as controls and `c` as the target. |
| `applyGate .rz [a] ["theta/2+pi/4"]` | Rotate `a` about the Z axis by the specified angle. |
| `measure q` | Return a classical bit and continue with the post-measurement state. |
| `reset q` | Measure once and apply X if needed to restore the qubit to zero. The measurement result stays private. |
| `barrier [a,b]` | Prevent the optimizer from cancelling gates across this point. |

Use the dotted gate names, including `gate .id q`, even when a parameter
or a proof is named `x` or `h`. For compatibility the terms `h x y z s t sx sdg tdg`
remain available as abbreviations. You can define a helper with any of
these names at the top level. The names can also be bound in patterns such
as `(s, t)`. A local `if h : i < n` proof hides the bare term `h`, so
`gate h qs[i]` there would pass a proof where Lean expects a gate.

### Define a readout

The `Readout α` type class defines how a circuit exposes a result of type `α` as a fixed number of bits. An instance provides three fields.

- `width` gives the number of public bits.
- `encode : α → Vector Bool width` converts a value to bits.
- `decode : Vector Bool width → Option α` returns the value or rejects the encoding.

LLVQM provides instances for `Unit`, `Bool`, `Vector Bool n`, products, and `Option`. For `Option α`, the first bit indicates whether a value is present. When the value is absent, all remaining bits must be zero.

A source file can also declare its own instance for `Vector Bool n`, for example to publish inverted bits. `measureAll`, `measureWith` and readout loops then pass every outcome to `encode`, exactly as if each bit had been bound with `←`. This enumerates the outcomes, so a circuit with more outcomes than the continuation visit limit is rejected. A readout loop may record further results that are not part of the returned vector. They are not enumerated. The optional field `direct` avoids the enumeration when `encode` returns the vector unchanged. It holds a proof of that, `some ⟨rfl, fun _ => rfl⟩` for `encode := id`.

For a custom type, check that `decode (encode a) = some a`. The function `LLVQM.Readout.restore` distinguishes a width mismatch from an invalid encoding.

In a `.llq` file, qualify dotted names such as `LLVQM.Qubit.index` and `LLVQM.Circuit.fail`. To select a computed wire, check the bound locally. This avoids needing a default value for an invalid index.

```lean
def pick (i : Nat) : Circuit (Vector Bool 3) := do
  let qs ← (Vector.range 3).mapM fun _ => qubit
  if hi : i < 3 then
    gate .x qs[i]
  else
    LLVQM.Circuit.fail "index must be below three"
  measureAll qs
```

### Follow a measurement path

In the [adaptive circuit](../examples/adaptive.llq), the first two measurements determine whether to measure `c`. The last public bit is the measured value of the check qubit `d`.

| First two bits | Measurement of `c` | Gate on `d` | Return value | Public bits | Measurements |
| --- | --- | --- | --- | --- | --- |
| Equal | Skipped | None | `(none, false)` | `000` | 3 |
| Different | 0 | None | `(some false, false)` | `100` | 4 |
| Different | 1 | X | `(some true, true)` | `111` | 4 |

Each sample must be at least 0 and less than 1. A measurement returns 1 when the sample is below the probability of observing 1. Measurements and resets consume the values from `--samples` in execution order along the selected path. Explicit samples are valid for one shot only. For reproducible repeated runs, use `--shots N --seed S`. One generator seeded with `S` supplies the entire run in order. Each shot starts with a fresh state and consumes one row of draws, including reserved draws for untaken branches. The first shot matches a single shot with the same seed. Later shots differ from v0.1.0's overlapping streams. For exact replay across compiler versions, keep the checked IR and explicit sample rows.

Use `run --shots 1000 --seed 7 --counts` for a sorted table of bitstrings, counts and fractions. Add `--json` for an array with `bits`, `count` and `fraction`. Without `--counts`, each shot still occupies one line.

For a batch of Lean shots, the simulator computes the entry block up to
the first measurement or reset once. In a single block with a terminal
measurement sequence, shots with the same measurement outcomes share
the corresponding state. This preserves the order of draws and the
per-wire probability sums used for a single shot.

Both local executors default to `--max-qubits 20`. Memory use grows exponentially with the qubit count. For a 21-qubit JIT run use `--jit --max-qubits 21`. qJIT always enforces a maximum of 24 qubits and 1,000,000 result slots.

## Standalone IR

A `.llqir` file is a JSON document with `format` set to `"llvqm.ir/1"`. On success, `Flow.validate` returns a `Checked` value.

| Field or condition | Meaning |
| --- | --- |
| `qubits` | Number of qubits. Wire indices start at zero. |
| `params`, `coefficients` | Symbolic angles, coefficient theory name, required features, operation symbols, equations, and Hadamard coefficient. |
| `registers` | Register names and widths in public output order. |
| `blocks` | The last block is the entry point. Each successor has a lower index than the current block. |
| `ops` | Instructions with a gate name, ordered wires, angle expressions, and a measurement ID where applicable. |
| `test ≥ 0` | Read the measurement with that ID. Follow `one` if true and `zero` if false. |
| `test = -2` | Jump unconditionally to the common target specified by `one = zero`. |
| `test = -1` | Return the entries of `output` in order. The constants `-1` and `-2` mean false and true, respectively. Nonnegative entries refer to measurement IDs. |

Each measurement ID has a single writer. At a join, the circuit can read only IDs defined on every incoming path. Validation rejects unreachable blocks, cycles, repeated operands, undefined references, inconsistent output widths, and missing coefficient assumptions.

### Angles and coefficients

Angle expressions combine rational numbers, `pi` or `π`, and declared parameters with rational coefficients. Write a scalar on either side of a generator, for example `2/3*pi`, `pi*2/3`, `0.5*theta` or `theta*0.5`. A terminating decimal in a sum or a binding is exact, including signed exponents such as `1e+3+pi`. For example, `0.5+pi/2` and `1/2+pi/2` have the same value. A coefficient in parentheses is a number or a fraction such as `(1e+0/2)*pi` or `-(1/3)*theta`. A decimal can be divided by an integer, as in `1.5/3`. Without a leading digit `e` is a parameter name, so `e+3` adds 3 to `e`. To subtract a term, use `+-` as in `2*theta/3+-pi/4`. Bind a parameter to a closed expression with `--bind theta=pi/2`. The numerical backend accounts for the period of each gate parameter before rounding.

For `llqir` and `llq` output, each `--bind` substitutes the named parameter exactly. Other parameters remain symbolic. The result must still satisfy its coefficient theory, so a phase containing `pi` needs the `cyclotomic` feature when a theory is specified. All formats reject undeclared names. `opt` and `replay` check the bindings against the input circuit before rewriting it, even when a rewrite would remove the bound gate.

The supported coefficient `features` are `hadamard`, `phase`, `cyclotomic`, and `half`. LLVQM can store and validate circuits with custom equations. Numerical execution requires the compiler to recognize a realization of those equations in the standard complex model.

## Command-line interface

Start with `bin/llvqm --help` or `bin/llvqm build --help`. Run `bin/llvqm COMMAND INPUT` from the project root. Put command options after the command name. For example, `build --target kingston,forte` also accepts `--target kingston --target forte`. For circuit import and conversion LLVQM infers the input format from the filename extension. To read standard input, use `-` with `--from FORMAT`. Supply `-o PATH` to write a file and `--to FORMAT` to select the output format explicitly. Otherwise the extension of `PATH` selects it, in upper or lower case. An unknown extension stops the command before it reads the input. By default, output goes to standard output.

| Command | Purpose |
| --- | --- |
| `build` | Choose checked device files. Use `--target all`, `--report PATH` and `--json` to keep the report and manifest. |
| `verify-build` | Reconstruct the selected proposals and recheck a manifest's actual files. |
| `report` | Render a saved build with additional `--path-samples` or `--debug` records. |
| `debug` | Inspect a sampled state, stop at a source event or compare runs with `--diff --jit`. |
| `reduce` | Shrink a failing input while preserving its symptom. Write a separate investigation record. |
| `reproduce` | Recheck a reduced circuit against its investigation record. |
| `verify` | Validate a circuit. With `--target` or `--isa`, perform the same checks as `check-isa`. |
| `compile` | Emit the specialized IR. |
| `inspect` | Report block, gate, measurement and result slot counts and an upper bound on depth. |
| `run` | Execute a circuit. Use `--json` for public bits, measurement history, and sample count. Use `--jit` for LLVM ORC execution. |
| `export` | Write `llq`, `llqir`, `ll`, `qasm`, `qpy`, or explicitly request [CUDA-Q C++](Cudaq.md) with `--to cudaq`. |
| `opt` | The standard order is `--passes fold-phase,fold-rotations,x,cx,ccx,h,y,z,cy,cz,ch,swap,cswap,s,t,merge-rz,fold-nested`. The default skips unavailable rules. Consecutive cancellation passes share one stack and remove nested pairs within a block. Save the trace with `--trace PATH`. |
| `replay` | Check the input, edit locations, original and replacement instructions, and result against the trace at `--trace PATH`. |
| `check-isa` | Check the circuit against `--isa FILE` or `--target ibm-kingston-composer-v1`. |

Exit codes are 0 for success, 1 for failure, and 2 for invalid arguments. An ISA check can return 3 if the available constraints or angle bounds are insufficient. A build, recheck or report preserves an unverified result as 3 unless there is a definite failure. See [status handling](Build.md).

## External formats

### QIR and LLVM

LLVQM emits QIR as LLVM text. It uses the Base Profile for eligible static circuits with terminal measurements and the Adaptive Profile for other circuits. The supported subset includes constant handles, branches, joins, result reads, and ordered output arrays.

The QIR reader charges up to 100,000 units for blocks, operations,
result reads and output entries after resolving reused result addresses.
A second budget charges each operation one unit plus one for each wire and
each character of its angles, up to 4,000,000 units plus twice the source length. Shared blocks count once. The QIR, OpenQASM and QPY readers traverse
sequential feedback rounds with an explicit stack.

On import, LLVQM rounds decimal `double` literals to binary64 and reads hexadecimal literals as 64-bit IEEE 754 bit patterns. It rejects nonfinite angles. The IR stores the exact value of each resulting number, so a decimal angle may gain digits. Lowering an already numeric circuit preserves those values, including when typed qJIT passes the circuit to the CLI.

LLVQM translates imported QIR into the common IR. qJIT generates fresh QIR from the validated circuit, compares its control flow and outputs with the IR, and compiles the C runtime and assembles the module once per run. Each batch uses one `lli --jit-kind=orc` process. The Lean simulator also executes a batch in one kernel process.

For many shots with all measurements at the end, both executors prepare the state once per batch. The JIT groups shots with the same measurement history and samples the remaining wires from their common state. Its fast path also accepts barriers and unconditional jumps. Resets, feedback, gates after a measurement and debugger observations use separate JIT executions of the entry point per shot. The default executor avoids LLVM startup costs on small circuits. Try `--jit` on longer feedback programs.

Typed Lean callers of `QJIT.invoke` and `Prepared.run` locate the executable relative to the compiled LLVQM module. Set `LLVQM_BIN` to the absolute path of the built `llvqm` executable to override discovery or when using a standalone executable without a Lean module search path.

### OpenQASM and device checks

For Kingston, call `kingston.qiskit_bits(program, key)` on each Qiskit
counts key. For example, `"01"` means bit 0 is one on a single two-bit
register. When the caller already has ascending classical bits, use
`kingston.logical_bits(program, raw, order="classical")`. See
[register order and public projection](Native.md#physical-openqasm-30).

OpenQASM import allows up to 100,000 declared qubits and classical bits combined. The 100,000-unit expansion budget charges statements, iterations, generated operations and the individual wires of register-wide measurements, resets and barriers. A second 100,000-unit budget limits the
materialized graph, including branch visits, copied operations and output
entries. A third budget limits its size. Each materialized operation costs one unit plus one for each
wire and each character of its angles. The limit is 4,000,000 units plus twice the source length and 40 for
each unit used in the first budget, so it mainly stops wide operations copied across many branches.
OpenQASM and QPY share the same control-flow builder. Decimal literals allow up to 2,048 mantissa digits and a signed exponent of at most four digits with magnitude at most 2,048.

IR limits qubits, output width and measurement storage to 100,000 each.
Measurement IDs range from 0 through 99,999. OpenQASM export rejects
an angle when its constant part or a coefficient is outside the finite
binary64 range. It writes a very small value as an exact decimal such as
`1e-320`, with at most 2,048 digits. When a coefficient theory restricts the domain, supply all bindings with `--bind` so Lean can
check them before export. OpenQASM has no equivalent stage restriction.

OpenQASM export keeps symbolic angle names where possible. The exporter writes `πtheta+π/4` as `πtheta+pi/4`, so `πtheta` and `pitheta` remain distinct. Names outside the supported identifier grammar, keywords, built-ins and gate names such as `input`, `U` and `x` receive unused names such as `llvqm_param_0`. LLVQM restores the original names on import using the `// llvqm.params` comment. If a tool strips the comment, bind the exported names instead.

In LLVQM IR, `U(θ,φ,λ) = P(φ) Ry(θ) P(λ)` and `u3(θ,φ,λ) = exp(−i(θ+φ+λ)/2) U(θ,φ,λ)`. LLVQM retains this phase for compatibility with existing circuits. For example, `u3(π,0,0) = −i U(π,0,0)`. The extra factor leaves standalone measurement probabilities unchanged and becomes a relative phase under control. Use `U` for the Qiskit `UGate` matrix. These conventions describe LLVQM operations. The importer interprets OpenQASM gates according to their source definitions.

LLVQM exports `U`, `u3`, and `cu` as sequences of rotations and phase gates. For `u3`, the Z rotations include the phase contributions from φ and λ. A final `rz(θ)` followed by `p(-θ)` supplies the global phase exp(−iθ/2). This keeps the three angles separate even when a reader combines global phase instructions.

If a parameter uses `q`, `llvqm_internal`, or `llvqm_out`, the exporter adds a numeric suffix to the generated register. For example, when both `q` and `q_1` are parameters, the quantum register becomes `q_2`.

The first command below exports a Bell circuit using the default OpenQASM 3.0 declaration. The second selects OpenQASM 3.1. The final command deliberately checks a physical circuit with an out-of-range angle and returns exit code 1.

```sh
bin/llvqm export examples/bell.llq --target ibm-kingston-composer-v1 -o /tmp/bell.qasm
bin/llvqm export examples/adaptive.llq --qasm-version 3.1 --consumer standard -o /tmp/adaptive31.qasm
bin/llvqm check-isa --target ibm-kingston-composer-v1 examples/physical.qasm
```

When exporting, `--target` decomposes the logical circuit into gates supported by the target. To keep synthesized CX steps separated during subsequent optimization, the Kingston profile places a barrier on just the control and target of each synthesized CX. Other wires can be scheduled independently. Explicit barriers keep their original operands. The `--consumer ibm-composer-v1` option uses ordinary bit arrays. For a static circuit with a one-to-one mapping between measurements and public bits, it stores results directly in the output array.

The exporter emits a shared continuation once after a pair of branches. The pinned Qiskit OpenQASM importer lacks support for `output` declarations and classical assignments. For simple static circuits use `--consumer ibm-composer-v1`. For general readout or feedback use QPY.

Use `check-isa` to check physical wires such as `$0` against device constraints. The `llvqm_isa` version 1 JSON format describes each entry in `instructions` using `name`, `arity`, `parameters`, `operands`, and `bounds`. For a simple logical placement check, you can also use a description such as `{"qubits":2,"gates":{"h":"*","cx":[[0,1]],"measure":"*"}}`.

The physical subset accepts declared, constant-indexed bit destinations and conditions on one previously measured bit. Gate definitions, gate calls named `if_else`, unknown addresses and out-of-bounds indices are rejected. Conditions are checked against the intersection of initialized bits after the two arms.

With a physical target, a logical circuit without placement is unverified (exit 3).
Use `--from qasm` when piping physical OpenQASM to `verify`. A physical check
reports the same JSON on both commands. Plain `verify` still validates only the input.

### Qiskit and QPY

A QPY file must contain one Qiskit circuit with all parameters bound. Import checks the top-level circuit header before loading. Both directions limit the top-level circuit to 100,000 qubits and classical bits combined.

On Linux, Qiskit loads and converts QPY in a separate process with an address-space limit of 1 GiB or the inherited limit if lower. This includes allocation for nested circuits. A large valid file can also reach this limit. On other platforms only the top-level header is checked before loading. Nested QPY data from an untrusted source can exhaust memory there. Use a memory-limited environment for such files.

The writer assigns private bits densely, even when the IR measurement IDs have gaps. A single block that returns each measurement exactly once measures directly into the requested output order, so Aer can sample terminal measurements in a batch. LLVQM uses `llvqm_internal` for private measurements and `llvqm_out` for public bits. Qiskit displays the highest bit index first within each register. To recover LLVQM order from a counts key, extract the public register and reverse its bit string.

For QPY export, LLVQM decomposes `U`, `u3`, and `cu` into phase gates and Y rotations. Each of the three angles in `u3` contributes a separate global phase of minus half that angle. This keeps small rotations intact and avoids overflow when the sum of finite angles exceeds the binary64 range. Import preserves the exact binary64 value of each QPY angle.

LLVQM stores output names and widths in QASM and QIR comments or QPY metadata. If another tool strips that information, the public bits remain available, but the original register names and boundaries may be lost.

## Python and pass ordering

Start Python from the repository root with `PYTHONPATH=python .venv/bin/python`. The following example merges adjacent Rz rotations, checks that replay produces the same IR, and takes one step in a Gymnasium environment.

```python
from llvqm import load, run, trace, replay
from llvqm.env import PassOrderEnv

ir = load("examples/rotations.llq")
optimized, steps = trace(ir, ["merge-rz"])
assert replay(ir, steps) == optimized
print(run(optimized, [.75], bindings=[("theta", "pi")])["bits"])
env = PassOrderEnv([ir], budget=4)
obs, info = env.reset(seed=38)
obs, reward, stopped, truncated, info = env.step(env.actions.index("merge-rz"))
```

The cost is the total gate count across all blocks, plus twice the number of gates acting on at least two qubits (`multi_qubit`), plus an upper bound on the depth of the longest path. The `two_qubit` field still counts exactly two wires. Within each block, LLVQM tracks time per wire. Barriers synchronize the affected wires. At a branch, the depth calculation uses the larger of the two successor depths.

The reward is the drop in cost for that step. The `stop` action ends the episode. Exhausting the budget truncates it.
Across a mixed corpus, action indices stay fixed. Use
`env.action_space.sample(mask=np.asarray(info["action_mask"], dtype=np.int8))`
with NumPy to sample available actions. An unavailable action consumes a step,
leaves the circuit and trace unchanged, and returns zero reward with the pass
name in `info["unavailable"]`.

The kernel selects rules from the coefficient declaration. For a named
model, `h` and `ch` require a normalized Hadamard witness. Its equation
2h² = 1 suffices for cancellation. The `y`, `cy`, `s`, `t` and `merge-rz`
rules use the phase character, supplied by `phase` or `cyclotomic`.
The other inverse rules use only ring operations. The checks for using a
gate in the source still apply. For example, a T gate also requires
the stated cyclotomic root. Requesting an unavailable pass explicitly
fails even when there is no matching window. Use `p.defaultPasses` in Lean
or `llvqm.kernel(ir, "passes")` in Python to see the available subset.

`fold-phase` uses `cyclotomic` and `phase`. It sums adjacent `z`, `s`, `sdg`,
`t`, `tdg` and `p` angles on the same wire. It emits a named gate when
available, an exact `p` for other sums, and nothing for a full period.
It handles `cp` with `cz` on the same ordered pair, and combines `gphase`
only with `gphase`. It drops `id`. For example, `t` followed by `t` becomes
`s` and a following `sdg` cancels it.

`fold-rotations` also requires `hadamard` and `half`. It combines rotations
about the same axis with identical wires and controls, including `crx`,
`cry` and `crz`. The period is 4π. A 2π rotation contributes a sign which
can be observed on a controlled branch. Both passes reparse the proposed
gate and check all rational, π and free-parameter terms. The debugger
lists the original instructions for every merged or erased word.

`fold-nested` needs the same laws as `fold-rotations`. It applies both
folding rules and all inverse rules on one stack, so that removing a pair
exposes the gates around it to the next step. One run removes a whole
`U; U⁻¹` whose pairs are nested, such as a QFT followed by its inverse.
Only gates that are adjacent in the instruction list are considered.

Each environment action runs one pass. In a pipeline, a trace records a group of adjacent cancellation passes as one step, with a list in the `pass` field. A single pass still uses a string. Replay accepts both forms. An explicit `merge-rz` ends a group. It adds adjacent Z rotations on each wire and drops exact zero angles, including symbolic sums that cancel. It retains a rotation of 2π because its global phase is −1. If a removal exposes another pair, the preceding cancellation group and rotation pass run again. Each retry appears in the trace.

The `s` and `t` passes recognize a gate and its dagger in either order. The other cancellation passes recognize adjacent identical self-inverse gates. SWAP also accepts reversed operands. Controls retain their order, and no rule crosses a barrier, measurement, reset, other gate or block boundary.

### Mine and replay rewrites across a corpus

```sh
export PYTHONPATH=python
python3 -m llvqm.corpus mine examples/rotations.llq
python3 -m llvqm.corpus rewrite examples/rotations.llq --output /tmp/rewrites.json
python3 -m llvqm.corpus replay examples/rotations.llq --record /tmp/rewrites.json
```

The `mine` command counts adjacent instruction pairs within a block and preserves the order of control and target wires. The `validate-rule` command checks the structure, coefficient requirements, angles, and variable bindings of a proposed JSON rule. Neither mining nor structural validation establishes that a rewrite is sound. Only passes registered in the core can rewrite circuits.
