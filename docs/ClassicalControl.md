# General classical control in LLVQM

LLVQM [compiles LLC 2 and LLQ 2](#source-and-host-interface),
[verifies LLQIR 2 and LLCIR 2](#verify-version-2-data) and
runs both [classical controllers](#run-and-resume-classical-ir) and
[quantum shots with measurement feedback](#run-and-resume-a-quantum-shot).
Both can call [trusted Lean functions](#the-host-boundary) and pause
between instructions.
The [Lean model](ClassicalControl.lean) illustrates the execution rules independently.

Compile a controller once, supply different inputs at run time and let it
decide how long to run. The LLQ 2 graph can also use a fresh
measurement to choose the next operation on the live quantum state. Neither
the compiler nor the programmer needs to bound the number of attempts.

## Compatibility

| Source | Portable data | What the artifact retains |
| --- | --- | --- |
| [LLC 1](Guide.md#llc-1-classical-control) | LLCIR 1 | The output of a closed Lean computation |
| [LLQ 1](Guide.md#control-branch-expansion) | LLQIR 1 | A finite acyclic flow with specialized measurement branches |
| LLC 2 | LLCIR 2 | A typed classical program with inputs, joins and loops |
| LLQ 2 | LLQIR 2 | The same program model with quantum instructions and measurement feedback |

Keep the existing extensions. Dispatch source by the `llc 2` or `llq 2`
header and data by the required `format` value `llvqm.ir/2`. An explicit
classical reader or the `.llcir` extension adds the classical checks.
Reject unknown versions and conflicting source headers. Never retry a failed
version 2 parse as version 1.

* **LLC 2 ⊂ LLQ 2.** Changing just the header of a valid LLC 2 file preserves
  its inputs, execution mode and behavior, including failure and divergence.
  Portable entries produce the same graph in both languages.
* **LLCIR 2 ⊂ LLQIR 2.** The same bytes pass the common checker first.
  A classical refinement then requires zero wires, no angle parameters,
  default coefficients and exclusively classical instructions. This also
  excludes zero-wire phase gates. A measurement witnesses strict inclusion.
* Keep `Circuit α`, `runClassical`, `#run`, [LLCIR 1](../LLVQM/ClassicalIR.lean),
  [Flow.validate](../LLVQM/Flow.lean) and the version 1 proofs unchanged.
  No implicit upgrade, including for a closed program. Version 1 `.llcir`
  remains a result file. Version 2 `.llcir` is directly executable.

## Verify version 2 data

After `lake build`, validate the [classical parity loop](../examples/parity-v2.llcir)
and the [measurement retry](../examples/first-hit-v2.llqir) without executing
either one.

```sh
bin/llvqm verify examples/parity-v2.llcir
bin/llvqm verify examples/first-hit-v2.llqir
bin/llvqm verify - --from llqir < examples/parity-v2.llcir
```

The first two commands report four and three blocks respectively. Use
`--from llcir` to require classical data on stdin. A version 2 file named
`.llcir` always gets the classical check, even with `--from llqir`. The
measurement retry fails that check. Python callers can use
`llvqm.load(path, verify_only=True)` to obtain the checked JSON object.
Use `run` for either version. Both support [export](#direct-export) to
OpenQASM, QIR, QPY and CUDA-Q C++. Both support [qJIT](QJIT.md).
Both versions support circuit optimization. For [device builds](ControlDevices.md),
version 2 supports acyclic control with fixed inputs and live measurements.

The standalone checker reads one raw document and returns its checked JSON.
Each of these flags requires version 2.

```sh
.lake/build/bin/llvqm-checker --llcir2 < examples/parity-v2.llcir
.lake/build/bin/llvqm-checker --llqir2 < examples/first-hit-v2.llqir
```

In Lean, import `LLVQM.Control`. Construct a [`Program`](../LLVQM/Control/IR.lean)
and call [`Program.validate`](../LLVQM/Control/Check.lean), or use
[`readIR`](../LLVQM/Control.lean) for text. Each returns `Result Checked`
in the `LLVQM.Control` namespace. `Checked.valid` witnesses a successful
structural check of the stored program. `Checked.classical` and
`readClassical` refine it with evidence of `Program.isClassical`.

```lean
import LLVQM.Control

open LLVQM.Control

def spin : Program :=
  { entry := 5, blocks := #[{ id := 5, term := .jump ⟨5, []⟩ }] }

#eval spin.validate.isOk  -- true
```

## Optimize a control graph

The portable version 2 graph passes are opt-in. Keep the usual level
policy for existing pipelines, version 1 programs and host calls.

```sh
bin/llvqm opt examples/first-hit-v2.llqir \
  --passes=control-const,control-dead,control-hoist --trace passes.json -o fast.llqir
bin/llvqm replay examples/first-hit-v2.llqir --trace passes.json
```

* `control-const` starts with unknown port values. It visits only executable
  edges. A slot keeps a literal until an incoming edge disagrees. Revisit
  affected blocks, including back edges, until stable. Replace constant
  tests by jumps and discard unreachable blocks. A shared destination
  alone does not imply identical arguments. Large arithmetic operands
  over 256 digits remain runtime computations.
* `control-dead` follows uses backwards from returns, branch conditions and
  input ports through pure primitives and incoming arguments. It filters
  parameters and every corresponding edge by the same ordered mask.
* `control-hoist` moves total invariant computations from a self loop to
  its single external, unconditional predecessor. The loop receives each
  result in a fresh parameter and forwards it unchanged on every self edge.
  This requires no iteration bound. In the two-attempt feedback regression
  moving two Boolean negations saves two executed instructions.

These passes retain every reachable measurement, reset, barrier and gate
in order, including unused measurement results. Reachable failures and
infinite loops stay observable. An explicit graph pass rejects source
programs with callbacks. Gate passes still support their existing fences.
The checker validates each transformed IR. Every finite backend must
derive a new range plan using the selected graph, actual inputs and target.
The Lean results under `Exact.Rewrite` prove the local merge, substitution,
branch, dead assignment and invariant conditions. The CLI and Python pass selectors
and their search for these conditions remain outside that proof boundary.

Stepping, budgets and execution events count the selected instructions
and terminators. Removed instructions have no stop. A moved instruction
keeps its source location. The rewrite trace contains block changes and
original addresses, including the terminators. Replay recomputes each
step and checks the complete record and program hashes. In Python use
`llvqm.trace(ir, ["control-const", "control-dead"])` and `llvqm.replay`.

## Run and resume classical IR

Run the same program with different inputs. Supply every port exactly once
in a JSON object. Map a `Bool` to `true` or `false`, and a `Nat` to a canonical
decimal **string** of up to 4,096 digits. Omit `--inputs` for an empty object.
The classical subset runs with either IR extension. LLC inputs reject
quantum operations, sampling options, angle bindings and JIT execution.

```sh
bin/llvqm run examples/parity-v2.llcir --inputs '{"n":"0"}'
bin/llvqm run examples/parity-v2.llcir --inputs '{"n":"6"}'
bin/llvqm run examples/parity-v2.llcir --inputs '{"n":"7"}' --json
```

The first two runs print `0`. The third returns
`{"bits":[true],"status":"returned","steps":39}`. Each operation and each
terminator costs one step. This file takes `5n + 4` steps, including the
initial jump into the test block. A jump binds its arguments simultaneously
in a fresh frame. Natural subtraction floors at zero.

### Choose a budget or a live session

```sh
bin/llvqm run examples/parity-v2.llcir --inputs '{"n":"7"}' --max-steps 38 --json
printf '5\n33\n1\n' | bin/llvqm run examples/parity-v2.llcir --inputs '{"n":"7"}' --session
```

The first command exits with code 3. It reports `step_limit` on stderr at
block 3, instruction 0, leaving stdout and any previous output file untouched.
A budget of 39 succeeds. Without a budget an infinite loop runs until cancelled.

The second command keeps a single Lean process alive. For interactive use
omit the pipe and enter one **additional** step count per line. A zero
observes the cursor without executing anything. Each line yields one JSON
observation on stdout. The three observations above are

```json
{"block":2,"instruction":2,"status":"running","steps":5}
{"block":3,"instruction":0,"status":"running","steps":38}
{"bits":[true],"status":"returned","steps":39}
```

The cursor is zero-based and names the next operation, including a terminator.
A `failed` observation gives the failing position, inclusive step count and
message, then exits with code 1. Only `returned` has public bits. Use a file
for the program in session mode because stdin supplies step counts.
End-of-input with work pending exits with code 3. Cancellation and closing
the process release the live state. For longer pauses use a
[checkpoint](#continue-a-shot-in-another-process).

### Python

With `PYTHONPATH=python`, use a context manager to retain the live frame.
The session accepts a version 2 source file, [compiled object](Objects.md),
IR file or IR dictionary.
For imported Lean modules use the optional keyword argument `paths=[...]`. Editing the file or the
returned observations cannot change a running program.

```python
import llvqm

with llvqm.ClassicalSession("examples/parity-v2.llcir", {"n": "7"}) as session:
    assert session.advance(38) == dict(status="running", steps=38, block=3, instruction=0)
    assert session.advance(0)["steps"] == 38
    assert session.run() == dict(status="returned", bits=[True], steps=39)
```

### Lean

The [interpreter](../LLVQM/Control/Interpreter.lean) accepts a value with
the classical validation witness. Pass typed values to `start` or use
`startJson` for a JSON input object. Reuse the returned status directly.

```lean
import LLVQM.Control.Interpreter

open LLVQM.Control

#eval show IO Unit from do
  let c ← IO.ofExcept (readClassical (← IO.FS.readFile "examples/parity-v2.llcir"))
  let initial ← IO.ofExcept (start c [("n", .nat 7)])
  let paused := advance 38 initial
  IO.println paused.json.compress
  IO.println (advance 1 paused).json.compress
```

`advance_add` proves that any two observations compose to an observation
of their combined length, including the complete local state. Theorems
`advance_returned` and `advance_failed` establish stability after termination.
The CLI and Python driver budget 16,777,216 bits for natural values in one
frame, counting each binding separately and zero as one bit. Exceeding that
budget reports `memory_limit` without wrapping arithmetic. Lean callers can
pass `maxFrameBits` to `start` or `startJson`. The default in Lean is unlimited.

## Run and resume a quantum shot

The [retry program](../examples/first-hit-v2.llq) returns the parity of the
number of attempts needed to measure the requested bit. Use the source or
the [checked data example](../examples/first-hit-v2.llqir). This run measures
0 and then 1, so the answer is 0. The last sample is unused.

```sh
bin/llvqm run examples/first-hit-v2.llq --inputs '{"want":true}' --samples .75,.25,.75 --json
printf '3\n8\n1\n' | bin/llvqm run examples/first-hit-v2.llqir --inputs '{"want":true}' --samples .75,.25,.75 --session
```

The session produces three observations. At step 3 the first measurement
has collapsed the wire. Step 11 has reached the return instruction.
Step 12 publishes the result.

```json
{"block":1,"draws":1,"instruction":2,"shot":0,"status":"running","steps":3}
{"block":2,"draws":2,"instruction":0,"shot":0,"status":"running","steps":11}
{"bits":[false],"draws":2,"shot":0,"status":"returned","steps":12}
```

A live session retains the local frame, next instruction, state vector,
sample source and draw position. Each gate, barrier, measurement, reset,
classical operation, host call or terminator is one step. A reset measures
privately and applies X if needed within that step. Even a deterministic
measurement consumes a draw. The frame changes on a loop edge while all
wires keep their state. A missing draw fails at the instruction that
requests it and leaves the draw position and state vector unchanged.

```sh
bin/llvqm run examples/first-hit-v2.llqir --inputs '{"want":true}' --seed 0 --shots 6 --counts
bin/llvqm run examples/first-hit-v2.llqir --inputs '{"want":true}' --seed 0 --trace-limit 12
```

The first command counts one `0` and five `1` words. `--max-steps N` applies
to **each** shot. If a shot fails or exceeds the budget, the CLI reports
that shot and publishes no results or partial counts for the batch.
`--trace-limit N` includes the first N events of each shot in JSON and sets
`truncated` if more instructions ran. Tracing is off by default. A trace
reports the zero-based step `index`, `shot`, `block`, `instruction` and number
of prior `draws`. A measurement or reset includes its `sample`, `p1` and
`bit`. Repeated visits to one site have distinct step and draw indices.
A trace can expose intermediate measurements, including private resets.

### Declare and bind angles

Declare each free angle with `qparam NAME` at the start of an LLQ 2
`control def`, before any other statements. Use the name in a gate's
angle string. For example, [turn-v2.llq](../examples/turn-v2.llq) uses
`qparam theta` and `applyGate .ry [q] ["theta"]`. A helper can declare its
own angles. Identical names in expanded definitions share one binding.
Duplicate declarations in a single definition and the constants `pi` and
`π` are rejected. Angles are separate from runtime inputs.

Compile once and vary the binding across runs, or bind at link time for a
standalone executable. The following runs print `1` and `0` respectively.

```sh
bin/llvqm compile examples/turn-v2.llq -o turn.llqir
bin/llvqm run turn.llqir --bind theta=pi/3 --samples .2
bin/llvqm run turn.llqir --bind theta=0 --samples .2
```

Use one `--bind NAME=ANGLE` per declared parameter. The
[execution plan](../LLVQM/Control/Plan.lean) checks the bindings and
coefficient assumptions of every gate before stepping, even on branches
that the shot skips. The state-vector limit defaults to 20 qubits.
The live interpreter accepts `--samples` for one explicit row or `--seed`
for generated draws. For portable version 2 programs, [`--jit`](QJIT.md#version-2-control)
uses the same live interface and draw stream with LLVM ORC. The
`--samples-file` format remains specific to ordinary version 1 runs.

### Use a measurement to control another wire

[feedback-v2.llq](../examples/feedback-v2.llq) extends
[feedback.llq](../examples/feedback.llq) with a runtime loop. In each round
a measured 1 flips a target wire and a classical parity bit. The program
returns the parity followed by a measurement of the target. With one round
the output matches the version 1 circuit for the same draws.

```sh
printf '5\n2\n100\n' | bin/llvqm run examples/feedback-v2.llq --inputs '{"rounds":"2"}' --samples .25,.75,.25 --session
```

The pauses bracket the branch and X gate after the first measurement.
The second measurement gives 0, so the program skips X and returns `11`
after reading the target. Setting `rounds` to `"0"` skips the body and
consumes just one draw for the target.

### Inspect a paused shot in Python

```python
import llvqm

program = "examples/first-hit-v2.llqir"
with llvqm.ControlSession(program, {"want": True}, samples=[.75, .25]) as shot:
    assert shot.advance(3)["draws"] == 1
    assert shot.snapshot()["amplitudes"] == [[1, 0], [0, 0]]
    assert shot.advance(8)["status"] == "running"
    assert shot.snapshot()["amplitudes"] == [[0, 0], [1, 0]]
    assert shot.advance(1)["bits"] == [False]
    shot.restart(samples=[.25])
    assert shot.run()["bits"] == [True]
```

`snapshot(offset=0, limit=256)` reads a window of real/imaginary pairs
without stepping. Wire 0 is the least significant basis bit. The final
state remains available after return or failure. `restart()` then starts a
fresh shot with the same inputs and prepared program, cleared trace and
zeroed wires. A replay session needs a new row on each restart. A seeded
session advances the shot index automatically. Closing the session releases
all state. A snapshot is for inspection and cannot restore a closed process.

For a single observation use `llvqm.run(program, inputs={"want": True},
seed=0, max_steps=11)`. A `running` result here describes a closed shot.
Use `ControlSession` to continue. `llvqm.run_samples` accepts an iterable of
rows of varying length. `llvqm.run_shots` takes a shot count and optional
seed. Both iterators yield completed shots and raise `llvqm.Error` at the
first failed one. Use `ClassicalSession` to require classical version 2 code.

### Run the same cursor in Lean

```lean
import LLVQM.Control.Interpreter

open LLVQM.Control

#eval show IO Unit from do
  let c ← IO.ofExcept (readIR (← IO.FS.readFile "examples/first-hit-v2.llqir"))
  let initial ← IO.ofExcept (startShot c [("want", .bool true)] (replay #[0.75, 0.25]))
  let paused := initial.advance 11
  IO.println (← IO.ofExcept paused.snapshot).compress
  IO.println (paused.advance 1).json.compress
```

`Shot.advance_add` proves equality of the **whole shot** after one combined
budget or two successive budgets, including the quantum state, sample
cursor and trace. Use `prepare`, `prepareHost` or `prepareLegacy` followed
by `Plan.start` to reuse a checked, numerically bound program across shots.

### Existing version 1 programs

```sh
printf '4\n100\n' | bin/llvqm run examples/adaptive.llq --samples .25,.75,.25,.75 --session
printf '0\n1\n' | bin/llvqm run examples/parity.llc --session
```

The same stepper executes version 1 flows, preserving measurement slots
across edges, path order, output constants and the original seeded rows.
Ordinary version 1 runs keep their previous result format. Live runs also
report steps and shot position. Version 1 source still evaluates static
Lean code and specializes branches before the first step. A version 1
`.llcir` contains just an evaluated result. An explicit `--session` or
`--max-steps` run can step through its single return. Neither flag pauses
Lean elaboration or recovers a loop from an already computed constant.

## Continue a shot in another process

Save a live version 2 interpreter shot at the next instruction boundary.
This example stops on the back edge after the first measurement. The
second invocation consumes the next draw and returns the same answer
as the uninterrupted run.

```sh
bin/llvqm run examples/first-hit-v2.llqir --inputs '{"want":true}' \
  --samples .75,.25 --max-steps 6 --save-checkpoint shot.json
bin/llvqm run examples/first-hit-v2.llqir --restore-checkpoint shot.json --json
```

A successful save prints a running cursor on stdout. Use `--max-steps 0`
to save the initial state. If the shot has already terminated the save
fails and leaves the destination unchanged. To continue in slices, supply
both checkpoint flags and a budget for the next slice. Use the same
checked program and optimization options. Inputs, angle bindings and
draws come from the checkpoint. Restore rejects conflicting options.
If the save used both `-O2` and `--bind theta=pi/2`, restore with `-O2`
alone. The CLI reapplies the saved angle before optimization and verifies
the resulting graph against the saved digest.

```python
from llvqm import ControlSession

program = "examples/first-hit-v2.llqir"
with ControlSession(program, {"want": True}, seed=0) as live:
    live.advance(3)
    live.save_checkpoint("shot.json")

with ControlSession.restore(program, "shot.json", trace_limit=12) as live:
    assert live.advance(0)["draws"] == 1
    assert live.run()["steps"] == 12
```

`ClassicalSession` provides the same methods. The Lean interpreter rebuilds
the pending instruction list from the checked block. It derives the types of
all preceding definitions without running them. It installs the frame and
state vector directly. Future events keep absolute step and draw indices.
The trace budget applies to the new suffix. Earlier events, profile counters
and executable continuations are excluded. A `snapshot()` amplitude window
cannot be used for restore. Version 1, qJIT, profiled sessions and programs
with host callbacks do not support checkpoints.

### Checkpoint format

`llvqm.checkpoint/1` is a closed JSON object. The file contains the SHA-256
digest of the checked program, `inputs`, ordered runtime `bindings`, and a `row`
with shot index, seed and optional explicit samples. When the optimizer has
already bound the angles, the optional `specialization` list holds those
bindings and runtime `bindings` is empty. The cursor contains
the block, instruction index, step and draw counts, qubit count and current
frame. Frame values use JSON Booleans and canonical decimal strings.
All structured lanes survive. A classical cursor has null qubits and state.
The replay row must contain only samples in [0,1). The next measurement or
reset uses the saved draw count in that row or in the seeded stream.

A quantum `state` is canonical base64 of all 2^n amplitudes in increasing
basis order. Encoding `complex128-le-wire0-lsb` stores real then imaginary
IEEE binary64 words in little endian, with wire 0 the least significant
bit. The transfer preserves every bit. Later floating-point operations
assume compatible math libraries and rounding. Restore requires finite
amplitudes and squared norm within 1e−7 of one.

The reader caps files at 64 MiB, quantum shots at 20 qubits or the lower
configured limit, counters at unsigned 64 bits, local naturals at 100000
decimal digits each and frames at the live 16777216-bit budget. A checksum
covers the other fields using the same canonical JSON digest as the program.
It detects accidental changes and provides no authentication or proof of
reachability. Save validates the payload and replaces the destination
atomically from a temporary file in the same directory.

## Source and host interface

| Code | Evaluation point | Portable artifact |
| --- | --- | --- |
| Ordinary Lean on static arguments, including types, functions and proofs | Construct the program | Only its concrete contribution |
| `control def` on inputs or measurement results | Execute checked blocks | Typed operations and control flow |
| `host f` on runtime values | Call trusted Lean in the same process | Entry is host-only |

Write `llc 2` or `llq 2` on line one. Use ordinary Lean imports and
definitions after the header, then define the controller and choose one
`#run`. Each argument is either a closed Lean expression or a named
`(input Nat "n")` or `(input Bool "flag")` port. Supply port values only
at execution. A compiled library can omit `#run`. Use `--entry` with a
public control application such as `'parity (input Nat "n")'` to select it.
`#circuit` is specific to LLQ 1.

The [frontend](../LLVQM/Control/Frontend.lean) uses Lean's parser for the
file and elaborates static expressions and explicit callbacks in their
original scope. The [lowerer](../LLVQM/Control/Lower.lean) turns structured
control into a finite graph. It compiles a runtime loop body once per call site,
passes live values on edges and removes unused block parameters. A runtime
branch always has two checked edges, even for a literal condition.

| In a `control def` | Accepted forms |
| --- | --- |
| Parameters | Explicit binders like `(x y : Nat) (b : Bool)` |
| Locals | `let x := e`, `let mut x := e`, optional type annotations, `x := e` |
| Classical expressions | `!`, `&&`, `\|\|`, `^^`, `+`, `-`, `*`, equality, inequality, ordering and `select cond x y` |
| Branches and loops | `if … then …` with optional `else if` and `else`, `while … do`, `repeat`, `break`, `continue` |
| Calls | `let y ← helper x`, `return helper x` or `let y ← host leanFn x` |
| Exits | `return value`, `return ()` or `fail "diagnostic"` |
| LLQ 2 only | `let q ← qubit`, `gate .h q`, `cx a b`, `applyGate .rz [q] ["pi/2"]`, `barrier [a, b]`, `reset q`, `let bit ← measure q` |
| LLQ 2 angle declarations | [`qparam theta`](#declare-and-bind-angles) at the start of a definition |
| LLQ 2 static expansion | [Helper parameters of type `Qubit` and `qfor static`](#reuse-wires-and-expand-a-finite-loop) |
| LLQ 2 runtime loops | [`qwhile condition using [a, b] do` and `qrepeat using [a]`](#restrict-the-wires-of-a-runtime-loop) |

Define helpers before calling them. The frontend looks for a helper in
the current namespace, then its enclosing namespaces. If the root and
an opened namespace both provide the same name, qualify the call, for
example `Lib.flag`. A dotted expression starting with a runtime local
always refers to that local. Only supported field projections are allowed.

The elaboration budget for a `control def` grows with its source size.
For very large bodies, split the work into smaller helpers. Calls inline
with a shared expansion budget.
Use loop edges for recurrence. Recursive control functions are rejected.
Place effects in statements and use branches to skip them. Primitive
operands, including those of `select`, are evaluated eagerly. Wires have
static names and are allocated at the top level of the entry block.

Public results use the standard bit layouts for `Unit`, `Bool`,
`Vector Bool n`, products and `Option`. For example,
`return (b, #v[b, !b], some false)` produces five bits. An absent option
has a zero flag and zero payload. Helpers may return `Nat`. Encode it
explicitly as bits before returning from the entry. For custom encodings
write a helper or a host function that produces the needed bits.
The controller has no implicit call to a Lean `Readout` instance.

### Integers and structured data

Both dialects use a fixed sequence of typed lanes per local. The compiler
checks helper arguments, returns, assignments and joins against the entire
layout. IR 2 stores only the resulting `Bool` and `Nat` lanes. The ordinary
checker checks each argument on every edge, including back edges. There
are no serialized functions, pointers, user-defined tags or field offsets.

| Source type | Lane order |
| --- | --- |
| `Int`, `Int8/16/32/64`, `UInt8/16/32/64` | Two naturals, positive and negative parts. At least one is zero. |
| `Vector T n`, local `Array T` initialized by a literal | The layouts of elements 0 through n−1, in order |
| Products, nondependent structures with concrete fields | Concatenation in declaration order |
| `Option T` | A presence bit and the payload |
| `Sum A B` | A right-arm bit, the A lanes and the B lanes |

Integer literals must fit their annotated type. Unannotated nonnegative
literals default to `Nat`. Use `widen n` to interpret a natural as an
`Int`. A signed or fixed-width operand promotes both operands of arithmetic
to exact `Int`. The operations `+`, `-`, `*`, unary minus, comparisons and
equality use the mathematical difference of the two lanes. Pure `Nat`
subtraction still saturates at zero. `narrow UInt8 x` returns `some` for
0 through 255 and `none` otherwise. For width w the bounds are 0 through
2^w−1 for unsigned values and −2^(w−1) through 2^(w−1)−1 for signed values.
Use explicit checks when assigning the result of arithmetic back to a
fixed-width local.

```lean
structure Sample where
  ok : Bool
  value : Int

control def readSample (x : Sample) (i : Nat) : Bool := do
  let xs : Array Int := #[x.value, -1]
  let valid := match xs[i]? with
    | none => false
    | some v => v < 0
  return x.ok && valid

control def probe (i : Nat) : Bool := do
  let x : Sample := { ok := true, value := -4 }
  return readSample x i

#run probe (input Nat "i")
```

Use `Vector T n` in signatures and `#[...]` or `#v[...]` for literals.
An empty array needs a type. `xs.size` is static and `xs[i]?` returns
`none` when i is out of range. Construct records in declaration order
and use `r.field`, `p.1` or `p.2` for projection. Use `.inl x` and
`.inr y` with a declared `Sum` type. Match both constructors with one
binder each, as for `some` above. Both expressions are pure and evaluated
eagerly. Inactive payloads are filled with zero lanes. A statement-level
`if` can use a measurement to choose which variant to assign.

Runtime input ports remain scalar. Assemble structured values inside
the entry from those ports. Signed and fixed-width entry arguments also
accept integer literals. Only all-bit layouts may be public results.
The interpreter and resumable sessions preserve arbitrary-precision lanes.
OpenQASM, adaptive QIR, QPY, CUDA-Q and qJIT use the same checked bounds
for every intermediate, including cross products and sums. An intermediate
that cannot be proved to fit the selected width prevents that export or
execution even if the final result fits. Device targets also retain their
existing control-flow restrictions. There is no automatic host conversion.

### Reuse wires and expand a finite loop

In [qfor-v2.llq](../examples/qfor-v2.llq), two calls measure adjacent
pairs using the same ancilla. The caller allocates all four wires.

```lean
control def parityOf (left right anc : Qubit) : Bool := do
  reset anc
  qfor static data in [left, right] do
    cx data anc
  let bit ← measure anc
  return bit
```

Pass distinct, already allocated wires by name. Each call operates on
the caller's wires. A helper can pass them on to another helper and
return a classical result. A wire cannot be returned, passed to a Lean
host callback or supplied as a runtime input. Select a wrapper that
allocates the wires for `#run` or `--entry`. As for other frontend
changes, rebuild older `.oq` files that import a different frontend.

```sh
bin/llvqm run examples/qfor-v2.llq --inputs '{"one":true}' --samples .25,.75,.25,.75
```

Expect `10`. Each reset and each measurement consumes one draw.

Use `qfor static q in [a, b] do` for an ordered list of wire names.
Use `qfor static i in [:3] do` for indices 0, 1, 2 or
`qfor static i in [2:5] do` for 2, 3, 4. Use `_` for an unused binder.
The bounds must be literal natural numbers in ascending or equal order.
For a count supplied at runtime, use `while`.

Each copy has fresh local bindings. Assignments to outer mutable
variables persist. An empty range or list still checks the body and
emits no operations. Nested expansions share the control expansion
budget. Allocate qubits before the loop. Neither `break` nor `continue`
can target a static expansion. Expansion adds no runtime back edge,
so [device builds](ControlDevices.md) can accept a repeated sequence
when its body satisfies the chosen device's restrictions.

### Restrict the wires of a runtime loop

In LLQ 2, `qwhile` tests a classical Boolean before each iteration.
`qrepeat` enters the body immediately. The [retry example](../examples/qrepeat-v2.llq)
uses a helper to reset and measure a coin. Only the outer loop can
operate on the data wire.

```lean
qwhile k < rounds using [coin, data] do
  qrepeat using [coin]
    let success ← toss coin
    if success then break
  gate .x data
  k := k + 1
```

List distinct, already allocated wires in `using`. An inner list may
only select wires available in the enclosing scope. The compiler checks
wire identities through helper arguments, static iteration and nested
ordinary loops, even for a branch that will never run. `using []`
allows no wire access. The restriction ends when the loop exits.

Fallthrough and `continue` recheck the condition of `qwhile` or restart
the body of `qrepeat`. Use `break` to leave the innermost loop.
As with Lean's `repeat`, the body of `qrepeat` may start on the next
line. An explicit `do` before the body is also accepted.
The compiler emits the same runtime graph as for `while` and `repeat`.
Existing loops retain their behavior and [device builds](ControlDevices.md)
still require an acyclic graph.

```sh
bin/llvqm run examples/qrepeat-v2.llq --inputs '{"rounds":"1"}' --samples .25,.75,.25,.25,.25
```

Expect `1` after two attempts. Each attempt uses two draws and the
final data measurement uses one.

### Reuse one compiled classical program

```text
llc 2

control def parity (n : Nat) : Bool := do
  let mut k := n
  let mut odd := false
  while k != 0 do
    k := k - 1
    odd := !odd
  return odd

#run parity (input Nat "n")
```

```sh
bin/llvqm compile examples/parity-v2.llc -o parity.llcir
bin/llvqm verify parity.llcir
bin/llvqm run parity.llcir --inputs '{"n":"6"}'  # 0
bin/llvqm run parity.llcir --inputs '{"n":"7"}'  # 1
```

The second run needs neither the source nor the original Lean definitions.
The graph carries `(k, odd)` around the loop. In the model, starting at its
test with `(n, p)` returns `p XOR (n mod 2 = 1)` after `5n + 3` steps.

### Retry inside one shot

```text
llq 2

control def firstHit (want : Bool) : Bool := do
  let q ← qubit
  let mut odd := false
  repeat
    gate .h q
    let bit ← measure q
    odd := !odd
    if bit == want then return odd

#run firstHit (input Bool "want")
```

Compile [this source](../examples/first-hit-v2.llq) and check the three
blocks without running a shot.

```sh
bin/llvqm compile examples/first-hit-v2.llq -o first-hit.llqir
bin/llvqm verify first-hit.llqir
```

The following is the whole graph in readable notation. Only the arguments
on an edge carry local classical values into the next block. The wire is
allocated once.

```text
entry(want : Bool)
  jump attempt(want, false)

attempt(w : Bool, prev : Bool)
  gate h [0]
  bit = measure 0
  now = not prev
  hit = eq bit w
  br hit done(now) attempt(w, now)

done(answer : Bool)
  return [answer]
```

In both the [model](ClassicalControl.lean) and the interpreter, for draws `[0.75, 0.25, 0.75]`, the first measurement gives 0. With
`want = false` this returns 1 in seven steps. With `want = true` the shot
revisits `attempt` with `prev = true`. Its next measurement gives 1 and the
shot returns 0 in twelve steps. The third draw stays unused. After eleven
steps this second run has consumed two draws but has yet to execute the
return. There are no public output bits at that point.

### The host boundary

Use [host-v2.llc](../examples/host-v2.llc) to run an ordinary Lean
remainder test inside a loop. `inspect` reports `host-only` with the chain
`hasFactor → checkFactor → divisible`. The three observations stop just
before the first host call, just after it and at the final return.

```sh
bin/llvqm inspect examples/host-v2.llc
bin/llvqm run examples/host-v2.llc --inputs '{"n":"29"}'  # 0
printf '4\n1\n100\n' | bin/llvqm run examples/host-v2.llc --inputs '{"n":"25"}' --session
```

```python
import llvqm

with llvqm.ClassicalSession("examples/host-v2.llc", {"n": "25"}) as session:
    assert session.advance(4)["instruction"] == 0
    assert session.advance(1)["instruction"] == 1
    assert session.run()["bits"] == [True]
```

A host call takes one step. Its work is synchronous and can exceed the
time or memory budget of a single ordinary instruction. The session holds
a live Lean process. A source `verify` checks the controller and signatures
without invoking the callback. A host-only entry can be saved in an
[object or library](Objects.md). Portable export and device builds refuse
it and report the call path. Portable source produces independently rechecked data
through `llvqm.compile_source(text)` or `llvqm.load(path, verify_only=True)`.

Use `llvqm` or `qlink` to [link the callback and interpreter](HostLink.md#link-a-version-2-program)
into a single executable. The process owns the live shot, including across
`--session` requests. `-g` records host call sites for
[offline debugging](Debugging.md#version-2-stops). The portable formats
stay unchanged.

An ordinary Lean function may implement a decision rule that the portable
operations cannot express directly. Replace the comparison above with
`let hit ← host decideHit want bit` followed by `if hit then return odd`.
The annotation requests a synchronous classical Lean call. Omitting it on a
runtime call to an ordinary Lean function is an error pointing to the call
site. A helper written as `control def` needs no host annotation.

* Use a named, executable Lean function with one or more explicit arguments
  and a result of type `Bool` or `Nat`. Its internals may use richer Lean
  types and higher-order functions. No wire, simulator,
  sample stream or implicit I/O is passed to it.
* Host requirements propagate through helpers and both arms, including
  a branch skipped by every input. An unused helper is checked but does
  not change the selected entry's mode. The data reader has no host opcode
  or symbol resolver.
* Keep [whole-file checking](../LLVQM/ClassicalFrontend.lean) in LLC 2.
  Check unused declarations, dead arms, instances and referenced imported
  definitions, including host functions. Reject forbidden or uninspectable
  dependencies. Unrelated imported definitions remain out of scope.
  Check the entire file before running an entry. Source and imports remain
  trusted Lean code. A structural check cannot sandbox a Lean call.

## Version 2 wire format

The [checker executable](../Checker.lean) requires all the fields below.
It rejects duplicate JSON keys, extra fields and unknown tags.

| Field | Contract |
| --- | --- |
| `format` | Exactly `llvqm.ir/2` |
| `inputs` | Ordered list of unique names and classical types, matching the entry parameters |
| `qubits`, `params`, `coefficients` | Static wire count and the existing angle and coefficient declarations |
| `registers` | Ordered public bit registers with fixed widths |
| `entry`, `blocks` | Explicit entry ID and a finite array of uniquely identified blocks |

IDs, wire indices and widths are nonnegative JSON integers with at most
20 digits. The checker rejects fractions and exponents in JSON numbers.
Natural literals and exact angles use strings and retain their own limits. A block has
`id`, `params`, `ops` and `term`. Each parameter in a block or in `inputs`
has `name` and `type` (`"Bool"` or `"Nat"`). Entry parameters match
the names, types and order of `inputs` exactly. Use an empty array for
an empty list. The complete version 1 coefficient record is required,
including a null `name` for the default model.

An operand is exactly one of `{"ref":"x"}`, `{"bool":true}`,
`{"bool":false}` or `{"nat":"123"}`. An edge has `target` and `args`.
Each instruction or terminator has a string `op` and the fields listed here.

| `op` | Other fields | Type rule |
| --- | --- | --- |
| `not`, `and`, `or`, `xor` | `out`, `args` | One Bool for `not`, two for the rest. Result Bool. |
| `add`, `sub`, `mul`, `lt` | `out`, `args` | Two Nat operands. Result Nat except Bool for `lt`. |
| `eq` | `out`, `args` | Two operands of the same type give Bool. |
| `select` | `out`, `args` | Bool, T, T give T. |
| `gate` | `name`, `wires`, `angles` | Existing gate name, wire array and angle strings. |
| `measure` | `out`, `wire` | One wire gives Bool. |
| `reset`, `barrier` | `wire` for reset, `wires` for barrier | No classical result. |
| `jump` | `edge` | Arguments match the destination parameters. |
| `br` | `cond`, `one`, `zero` | Bool operand and two independently checked edges. |
| `return` | `bits` | Ordered Bool operands matching total register width. |
| `fail` | `message` | Nonempty string. |

The final four rows are terminators. `out` names a fresh local. The first
profile accepts at most 16 MiB of JSON, 4,096 digits per natural literal,
100,000 blocks and instructions combined, and 1,000,000 parameters and
operands combined (including inputs, wires and angles). It limits each of
input count, qubit count and public bit width to 100,000. Angle parameters,
registers and coefficient symbols share a 4,096-declaration limit.
These limits concern the representation and impose no loop trip count.

Each block has typed parameters, an ordered list of instructions and one
terminator. Each operand is a tagged literal or a reference to a parameter
or earlier definition **in that block**. Use fresh local names for results.
An edge carries a destination and a vector of arguments. Evaluate them in
the old frame, then replace the frame simultaneously. This makes a swap
`jump loop(y, x)` well-defined and removes any need to infer which value
survives a join. No implicit initialization or retained measurement slots.

* Start with `Bool` and exact `Nat`. Use Boolean operations, natural
  addition, multiplication and truncated subtraction, equality, unsigned
  comparison and typed selection of already computed values. Lower products
  and fixed-length bit vectors into ordered components. Short-circuiting
  expressions with effects use branches. Represent natural inputs and
  literals as canonical decimal strings (`0` or a nonzero leading digit
  followed by digits), and booleans as JSON booleans. Bind each declared
  input exactly once. Reject extra names and type mismatches before starting.
* A return supplies exactly the declared sequence of bits. Start with the
  standard encodings of `Unit`, `Bool`, vectors, products and `Option`.
  Require an explicit bit encoding for a `Nat` result. For a custom
  [`Readout`](../LLVQM/DSL.lean), lower its encoding to portable operations
  or require an explicit host encoder. Preserve bit order, constants and
  duplicates. Elide encoding only with evidence of identity.
* LLQ 2 adds gates, barriers, measurement and reset on statically allocated
  wires. Reuse the existing operand, angle and coefficient checks. Bind
  angles before numerical execution. A measurement defines a local `Bool`.
  Reset produces no user value. Reject runtime allocation and dynamic wire
  indices in this first profile. Classical decisions may select different
  gate sequences on the same live register.
* Terminators are `jump`, `br` with a Boolean condition and two edges,
  `return` and `fail` with a diagnostic. A cycle with no return is valid.

Validate in two passes. First collect block signatures and check declarations
and structural limits. Then type-check every block locally, including both
edges of each branch. Check target existence, argument count, types, wire
ranges and output layouts. Traverse successors from the entry with a visited
set and reject unreachable blocks. Reject unknown fields and opcodes. Bound
input size, literal size and validation work independently of execution.
No pass follows a loop to completion. A successful `verify` establishes
structural validity, with no termination or device claim.

For example, if only one arm measures, the join cannot read its result by
name. Both arms must pass a value to the join. Use a presence flag and a
payload, with the canonical zero payload on the absent arm, to return
`Option Bool`. A missing argument is an error even if the chosen input
never takes that arm.

### Lowering structured control

Track a mapping from each in-scope variable to its current local value.
An assignment changes the mapping. At each block boundary pass the values
needed by the destination, in declaration order, including unchanged inputs.

| Source edge | Destination and arguments |
| --- | --- |
| End of an `if` arm | Join with that arm's current values. A missing `else` passes the original values. An arm that returned supplies no edge. |
| Entry to `while` or `qwhile` | Header with initial values. Evaluate the condition here, including on the first visit. A false result goes to the exit. |
| Entry to `repeat` or `qrepeat` | Body with initial values. Execute the body before any back edge. |
| Body fallthrough or `continue` | Pass current values to the innermost loop's condition if it has one, or back to its body otherwise. |
| `break` | Innermost loop's exit with current values. No further condition or measurement runs. |
| `return` or `fail` | End this invocation. When inlining a helper, route its returns to the caller's continuation. Failure ends the shot. |

Reject a read before assignment, a value escaping its lexical scope or a
loop transfer outside a loop. Keep a source site on each edge for diagnostics.
For example, incrementing a counter then taking `continue` must pass the
incremented value. Otherwise a loop can silently run forever.

## Execution, interruption and replay

A running shot holds the instruction position, local frame, live quantum
state when needed, and a draw cursor with its sample source. Keep the checked
program and bound inputs immutable. Count each instruction and terminator
as one step, including an unconditional self-jump. A jump replaces the
frame without growing the stack. Carry the quantum state unchanged across
all classical operations, including host calls. Only explicit quantum
operations change it.

The classical Lean observer `advance n state` recurses on the
number of steps to observe. It yields one of three results.

| Result | Meaning |
| --- | --- |
| `running s` | Observation stopped at the next instruction. The same session can continue from `s`. |
| `returned bits steps` | A return executed. Publish the ordered bits once. |
| `failed reason s` | Execution failed. Retain the location and counters for diagnosis. Publish no bits. |

Run successive finite slices until return, failure or cancellation. No
trip count appears in the program. An optional `--max-steps N` limits an
observation of one shot. On exhaustion with work pending, report
`step_limit` and the next instruction, with a non-success exit and no
output word. A return on step N succeeds. A limit of zero executes nothing.
Cancellation and memory exhaustion have separate diagnostics. Do not count
incomplete shots as samples or renormalize the completed subset. A host call
is one synchronous instruction. Step accounting cannot bound its internal
work or interrupt it midway.

### Seeded replay

Each executed measurement or reset consumes one draw in `[0,1)`. The
measurement returns 1 when the draw is below the probability of 1. Untaken
instructions consume none. For replay, keep the program, inputs, angle
bindings and explicit sample row together. A trace marks each host call.
Replaying such a program also needs its trusted Lean environment.

Version 1 uses [preallocated rows](../Driver/Sampling.lean) with the same
integer-seeded MT19937 sequence as Python's `random.Random(seed)`. The [version 2 stream](../LLVQM/Control/Interpreter.lean)
computes each draw on demand so the length of one shot cannot shift the
next. The seed, shot and draw are nonnegative integers. Use the low 64 bits
and unsigned arithmetic modulo 2⁶⁴. Shot and draw indices start at zero.
`mix` is the SplitMix64 finalizer. Shifts are logical.

```text
mix(x)
  x = (x XOR (x >> 30)) * 0xbf58476d1ce4e5b9
  x = (x XOR (x >> 27)) * 0x94d049bb133111eb
  return x XOR (x >> 31)

key  = mix(seed + shot * 0xd1342543de82ef95)
word = mix(key + (draw + 1) * 0x9e3779b97f4a7c15)
u    = (word >> 11) / 2^53
```

| Seed | Shot | Draw 0 | Draw 1 | Draw 2 |
| --- | --- | --- | --- | --- |
| 0 | 0 | 0.8833108082136426 | 0.43152799704850997 | 0.026433771592597743 |
| 0 | 1 | 0.3632318716765004 | 0.709589115738425 | 0.5496243776563204 |
| 18446744073709551615 | 2 | 0.06726886661839682 | 0.4871089909903149 | 0.18562658578425995 |

The [feedback tests](../tests/test_control_feedback.py) compare all nine
values exactly, including a pause between draws. Keep explicit samples
for comparisons across different numerical implementations.

## Import adaptive programs

Select the version 2 reader explicitly. The suffix `-ir2` names the target
control IR. The existing `--from qasm`, `qpy` and `qir` readers still use
version 1. For example, convert a retry loop and run the imported graph.

```sh
bin/llvqm export examples/first-hit-v2.llqir --to qasm -o retry.qasm
bin/llvqm compile retry.qasm --from qasm-ir2 -o retry.llqir
bin/llvqm run retry.llqir --inputs '{"want":true}' --samples .75,.25
```

In Python, `llvqm.import_control(data, "qasm")` takes text or bytes.
Use `"qpy"` for circuit bytes and `"qir"` for LLVM assembly text. For a
path, use `llvqm.load(path, fmt="qpy-ir2", verify_only=True)`. The readers
limit input to 16 MiB. Every resulting graph passes the common checker.
Use `--to llcir` to require the classical subset. Gate-free controllers
with no quantum resources run without a state vector.

* **OpenQASM 3.0 and 3.1** use a built-in parser in the native CLI.
  Python callers need the optional `openqasm3[parser]` package.
  Use top-level declarations, scalar Boolean and unsigned inputs of 1–64
  bits, `uint[64]` and Boolean locals, statically indexed bit and qubit
  registers, stores, comparisons, Boolean operations, `if`, `while`,
  supported gates, measurements, resets and barriers. Use explicit
  `output bit` declarations in public order. Without them, bit registers
  except `llvqm_internal` supply the output. Local cells start at zero.
  The only include is `stdgates.inc`. No user functions or dynamic indexing.
* **QPY** uses the native binary reader in the CLI and Qiskit in Python.
  Load one circuit with bound gate
  angles, top-level typed variables, captured wires, bit and variable
  stores, if/else and while blocks. The reader follows the capture maps and
  translates this subset into the same structured input language. Public
  bits follow circuit order, with `llvqm_internal` reserved for scratch.
  Custom instructions and open controls are unsupported.
* **Adaptive QIR 2** uses no LLVM runtime. Read a single no-argument entry,
  static handles, explicit labels, `i1` and unsigned `i64` values, phi nodes,
  branches, selects, QIS calls and immediate measurement/result reads.
  Output uses an array followed by Boolean records. Entry return code 1
  becomes a failure. QIR omits the original diagnostic string. The writer
  binds all ports before emission. Unknown calls and instructions fail
  during reading. Supplied assembly is never executed.

The readers recover register grouping and original input names from
writer metadata where available. They reconstruct the instructions from
the actual control flow. Scratch assignments and phi transfers preserve
simultaneous updates. Block numbers, temporaries, step counts and trace
addresses can change. Unsigned input widths become entry guards before
the first effect. Subtraction needs an explicit underflow guard or the
QIR minimum idiom. Addition and multiplication require a checked 64-bit
range plan. Unsupported wrapping, narrowing and unproved bounds fail
during import. The CLI stages output only after validation.

## Direct export

The [export checker](../LLVQM/Control/Export.lean) reads LLCIR 2 and LLQIR 2.
It validates the portable graph again, checks the inputs and ranges, and
prepares the gate angles. The writers preserve runtime decisions, including
back edges within one shot. Source input goes through the same portable
graph. Host calls require the Lean runtime and cannot be exported.

```sh
bin/llvqm export examples/first-hit-v2.llq --to qasm --qasm-version 3.1 -o retry.qasm
bin/llvqm export examples/first-hit-v2.llqir --to qir --inputs '{"want":true}' -o retry.ll
bin/llvqm export examples/feedback-v2.llq --to qpy --inputs '{"rounds":"2"}' -o feedback.qpy
bin/llvqm export examples/parity-v2.llcir --to qasm --input-bits 16 -o parity.qasm
bin/llvqm export examples/feedback-v2.llq --to cudaq --input-bits 16 -o feedback.cpp
```

```python
import llvqm

ir = llvqm.load("examples/first-hit-v2.llqir", verify_only=True)
qasm = llvqm.export(ir, "qasm").decode()
llvm = llvqm.export(ir, "qir", inputs={"want": True}).decode()
qpy_bytes = llvqm.export(ir, "qpy")
cpp = llvqm.export(ir, "cudaq").decode()
```

| Destination | Representation | Open inputs |
| --- | --- | --- |
| [OpenQASM 3.0 or 3.1](https://openqasm.com/versions/3.1/language/classical.html) | One `while` dispatches on the saved block number. Each arm saves the edge arguments before updating the destination frame. | `bool`, explicitly sized `uint`, unrestricted symbolic gate angles |
| [QPY](https://quantum.cloud.ibm.com/docs/en/api/qiskit/circuit_classical) | Qiskit `WhileLoopOp`, `IfElseOp`, typed variables and `Store` use the same [dispatch algorithm](../python/llvqm/control_export.py). | Boolean and explicitly sized unsigned input variables |
| [CUDA-Q C++](Cudaq.md#version-2-control) | A structured kernel reads intermediate measurements, stages edge transfers and returns the public bit vector via `cudaq::run`. | Boolean or explicitly bounded unsigned inputs in declaration order |
| [QIR 2 Adaptive Profile](https://github.com/qir-alliance/qir-spec/blob/main/specification/profiles/Adaptive_Profile.md) | [LLVM assembly](../python/llvqm/control_qir.py) with distinct predecessor labels, parallel `phi` values, immediate result reads and a static result handle per measurement site. | Bind every port with `--inputs` for the parameterless entry point. Both `--to qir` and `--to ll` produce text. |

Supply inputs by name as JSON Booleans or canonical decimal strings. In
OpenQASM, QPY and CUDA-Q, unbound inputs have names such as `port0`. The original
names appear in OpenQASM or C++ comments or QPY metadata. Bind numerical gate
parameters with `--bind`. OpenQASM keeps symbolic angles only when no binding
or named coefficient restriction requires numerical realization. Output
bits use the declared register order in each format.
The private measurement bit in OpenQASM and QPY is separate from this output.
QIR reports success with exit code 0 and an explicit `fail` with code 1.
OpenQASM, QPY and CUDA-Q reject any `fail` terminator at its block.

### Natural number bounds

Execution in Lean retains arbitrary precision. Export computes unsigned
64-bit results. A supplied input must fit. For an open natural port,
`--input-bits N` (Python `input_bits=N`) chooses a width between 1 and 64
for all remaining natural ports. This choice restricts the input domain.
The exporter never guesses a width or truncates an input.

The checker propagates upper bounds and order facts. A branch on the
most recent `lt i n` gives `i < n` on the true arm and `n ≤ i` on the false
arm. In particular, an unsigned 64-bit input can be incremented under a
strict comparison with `18446744073709551615`. The same increment without
a guard can overflow and is rejected before code generation.

For a counter starting at zero, `i ≤ n` holds initially. The guard `i < n`
implies `i + 1 ≤ n` on the back edge. At exit, `n ≤ i` also holds. Each edge
substitutes its whole argument list at once. Joins keep only common facts
and take the maximum of the incoming bounds. The certificate checker
verifies the initial frame and every transfer, including both arms of a
branch with a shared destination. Both outcomes of a measurement are possible.

The analysis bounds compilation work independently of the trip count.
It processes acyclic joins after all incoming arms. Only repeated changes
on back edges can widen bounds to the predecessor of the unsigned maximum
or the maximum itself. It tracks pairwise inequalities for blocks with
up to 12 parameters and retains up to 320 facts during increments. A new
local definition can discard the preceding comparison. Wider blocks still
use intervals and local guards. If these conservative rules cannot establish
safety, the diagnostic identifies the instruction or edge and its upper bound.
All writers use saturating subtraction. A measurement retry with Boolean
state needs no iteration bound.

### Consumer requirements

These are one-way exports. Keep the version 2 graph for resumption and
verification. The existing external readers continue to use version 1.
For acyclic control, [device builds](ControlDevices.md) start from the
checked version 2 graph. A device must support the emitted gates,
classical operations, storage and control flow. A successful export gives
no device verdict. In particular, QPY loading by Qiskit does not imply
that Aer can execute its typed variables and arithmetic. The pinned Aer
version fails on a Boolean local in the retry example.

## Proof and backend boundaries

The [audited Lean results](../proofs/LLVQMProofs/Control.lean) distinguish
three statements.

* `Prim.preservation` and `Prim.bound` relate inference and computed
  upper bounds to primitive evaluation. `Prim.uint64_exact` and
  `Export.arithmetic_exact` prove lossless storage, unsigned comparisons,
  guarded subtraction and safe addition and multiplication under those
  bounds. `Exact.instruction_preservation`
  preserves a typed and bounded local environment for any measurement
  outcome when the instruction checker succeeds. `Exact.edge_preservation`
  gives the fresh destination frame for a resolved, well-typed edge.
* `Source.portable_runtime` identifies the runtime graph recovered from a
  successful portable conversion with the lowered source graph.
  `Source.portable_prefix` gives equality of the live shots at every step
  budget for the same inputs, bindings, samples and successful preparation.
  The boundary starts after elaboration and lowering.
  The [interpreter](../LLVQM/Control/Interpreter.lean) results
  `advance_add` and `Shot.advance_add` show that two consecutive step
  budgets give the same state as their sum.
* `Exact.normalized` accounts for every finite observation of the exact
  semantics, starting from a density operator. Measurement splits the
  unnormalized state with the [existing quantum semantics](../proofs/LLVQMProofs/Dynamic.lean).
  Success and failure absorb further steps.

```text
returned mass(k) + failed mass(k) + still running mass(k) = 1
```

`Exact.word_mono` and `Exact.word_limit` give an increasing limit for the
returned mass of each bit string. Failure and nontermination can account
for missing output mass. These results do not establish termination,
numerical accuracy, or correctness of parsing and host callbacks.

### Correctness of control translation

[Source.export_sound](../proofs/LLVQMProofs/ControlPipeline.lean) composes
the following checks. Fix a portable entry, a successful preparation and
input values within its bounds. If the resolved source completes a finite
observation of `k` blocks, the generated control plan gives the same public
bits, failure status or pending block. At a pending block the destination
retains only the live arguments. The state at the observation is identical.
It can contain the quantum state, sample cursor and a log of every quantum
operation. The argument applies at any finite depth, including within a
nonterminating execution.

| Boundary | What the checker or proof establishes |
| --- | --- |
| [Guards and loop exits](../proofs/LLVQMProofs/Guards.lean) | `guard_sound` proves the branch swap for negation with stateful tests. `loop_sound` compares any finite number of iterations, including fallthrough, continue, break and return. It assumes distinct exit and entry/body labels and takes body execution as a parameter. |
| [Source frames](../proofs/LLVQMProofs/SourceControl.lean) | `resolveEntry` supplies the graph before parameter pruning. `Projection.valid` checks destination signatures, all reads and both outgoing arms. `lower_sound` shows that removing unused parameters preserves successful observations, including self-edges and permutations. |
| [Range certificate](../proofs/LLVQMProofs/Ranges.lean) | `ranges_sound` requires the initial bounds to fit the entry. `reachable_bound` propagates the certificate through instructions and simultaneous transfers. `no_overflow` bounds every operand and result of any reachable successful primitive. Both branch directions and all measurement outcomes are covered. |
| [Angle realization](../proofs/LLVQMProofs/ControlPipeline.lean) | `Angles.graph_image` preserves the graph and changes only gate arguments. `Angles.execution` uses the same realized angles in the source and target quantum steps. |
| [Control plans](../proofs/LLVQMProofs/Translation.lean) | `Backend.compile_sound` proves equality of finite block observations with unsigned word storage, staged transfers in OpenQASM, QPY and CUDA-Q and separate QIR predecessor labels. The checker returns these [typed plans](../LLVQM/Control/Backend.lean) through `--plan2`. |

The source reference begins after elaboration, name resolution, helper
expansion and construction of the full lexical graph. The local guard and
loop laws are separate from that construction. The output boundary is the
typed plan consumed by the writers. The proofs assume inputs in the declared
domain and the same quantum implementation on both sides. They do not verify
the source parser, the entire frontend, angle rounding error, JSON transport,
the Python renderers, C runtime, LLVM, CUDA-Q SDK, binary codecs or the consuming devices. One block
observation can include several interpreter steps. A block budget is
independent of the live session's instruction budget.

The QPY writer reads its own freshly generated bytes and checks circuit and
metadata equality before returning them. Separate [consumer tests](../tests/test_control_export.py)
parse OpenQASM, reload QPY and step its classical instructions with scripted
measurements. They also verify LLVM bitcode and compare fresh QIR executions
with the interpreter on fixed sample rows. [Native tests](../tests/test_control_native.py)
compare pauses, traces and snapshots with Lean and exercise the C++ control
flow with scripted outcomes. The optional [SDK checks](Cudaq.md#reproduce-the-simulator-checks)
test both adaptive examples on a selected simulator.

## Implementation sequence and acceptance tests

| Stage | Required evidence |
| --- | --- |
| 1. Data and checker (implemented) | [Lean](../Tests.lean) and [checker tests](../tests/test_control_ir.py) accept a self-edge and a typed swap. They reject stale locals, bad edge arity or types, duplicate IDs, bad outputs, unreachable blocks, host opcodes and quantum operations in LLCIR. |
| 2. Classical interpreter (implemented) | [Execution tests](../tests/test_control_execution.py) run the same bytes for 0, 6 and 7, obtaining 0, 0 and 1. They cover large naturals, parallel assignment, nested branches, break and continue edges, interruption and failure. A self-jump stays running at every tested budget. |
| 3. Source and host (implemented) | [Source tests](../tests/test_control_source.py) compare graphs across headers, reject hidden quantum dependencies and implicit Lean runtime calls, resume annotated callbacks and check that a refused export leaves an existing file untouched. |
| 4. Measurement feedback (implemented) | [Feedback tests](../tests/test_control_feedback.py) cover every pause in the two-attempt trace, reset on an entangled pair, skipped arms, spectator interference, missing draws, seeded replay, 1,001 attempts in three blocks and version 1 compatibility. |
| 5. Proofs and consumers (implemented) | [Lean proofs](../proofs/LLVQMProofs/Control.lean) cover local typing, bounds, execution prefixes and mass accounting. [Export tests](../tests/test_control_export.py) check cyclic programs, overflow diagnostics, device refusal and three direct writers. |
| 6. Control translation (implemented) | [Pipeline theorem](../proofs/LLVQMProofs/ControlPipeline.lean), inductive bounds, source-frame projection and typed control plans. [Lean tests](../Tests.lean) reject altered bounds and stale destination signatures. |
| 7. qJIT and CUDA-Q (implemented) | [ORC tests](../tests/test_control_native.py) exercise live shots spanning multiple step budgets, replay and restart. [CUDA-Q tests](../tests/test_cudaq.py) cover checked C++ output and input limits. |

### Check the design model now

```sh
lake build
lake env lean docs/ClassicalControl.lean
```

The [model](ClassicalControl.lean) specializes the two graphs by hand.
`resume` proves that observing `n` steps and then `m` gives the same state
as observing `n + m` steps with the same transition function. `stable`
preserves a returned result. `Parity.correct` proves the loop result for
every natural input. The executable checks use LLVQM's [state vector](../LLVQM/Amplitude.lean)
for the retry, including a pause between the second H and its measurement,
a live collapsed wire at the back edge and a hit on attempt 1,001.
The model does not implement parsing, IR validation, host dispatch or device
lowering. It makes no claim about the correctness of the source compiler.
