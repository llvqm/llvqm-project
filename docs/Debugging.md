# Debug an adaptive circuit

Use the same draws when comparing paths. From the repository root, stop before the third measurement.

```sh
bin/llvqm debug examples/adaptive.llq --samples .25,.25,.25 --break measure --occurrence 3
bin/llvqm debug examples/adaptive.llq --samples .25,.75,.25,.75 --break measure --occurrence 3
```

The first run returns `000`. Its third measurement is `d` on wire 3 at line 18.
The second returns `111`. It measures `c` on wire 2 at line 14 and then `d`.
In both runs the snapshot precedes the selected operation. The probability, bit,
branch destination and output are observations from a complete replay with the
supplied draws. A reset also consumes a draw. Missing draws stop the replay.

Use `--step N` to start at event N (zero based), `--break gate|barrier|measure|reset|branch|jump|return`
to find a kind of instruction, and `--wire` or `--line` to filter stops.
`--occurrence` counts matches from one, including the starting event.
`--back 1` moves one event earlier after the search. For parameters, supply
`--bind theta=pi/3`. Without explicit draws the seed defaults to 0.
`--json` writes a replay record with the checked IR, bindings, samples,
event list, result and one state window. It can contain source paths and lines.

## Debug a compiled output

```sh
bin/llvqm -S -g -O2 examples/levels.llq -o small.llqir
bin/llvqm debug small.llqir --line 13 --samples .25
bin/llvqm -g -O3 small.llqir -o app
./app --samples .25
bin/llvqm debug app --file examples/levels.llq --line 14 --samples .25
bin/llvqm debug app --step 0 --samples .25 --json
```

The first command creates `small.llqir` and `small.llqir.debug.json`. The
linker reads both and writes `app` and `app.debug.json`. It carries the
original locations through the additional optimizations. The executable
runs independently. To debug a copy, put its companion beside it using
the complete new filename followed by `.debug.json`.

In this example the two CX gates cancel after reordering. Step 0 is
the H from line 9. Step 1 is the Rz from **both** lines 13 and 14.
Either line stops at the same gate. Use `--file` with the recorded path
to disambiguate equal line numbers in different modules. Both filters
must match the same contributor. A removed gate has no step to stop at.
Use `--json` to inspect `input.changes` for cancellations, exact zero
rotations, fusions and moves. The changes refer to each rewrite at the
time it occurred. The final instruction positions are in `input.locations`.

### Separate compilation

```sh
bin/llvqm -c -g examples/qlink/Prepare.llq examples/qlink/Read.llq
bin/qlink -g -O3 Prepare.oq Read.oq --stage prep --entry outputPair -o pair
bin/llvqm debug pair --file examples/qlink/Prepare.llq --line 4 --samples .25,.75
bin/llvqm debug pair --break measure --samples .25,.75
```

Compile the defining modules with `-c -g` and request `-g` again at link
time. The [object](Objects.md) maps a stable module key in the source
positions to a relocatable path. This also works for modules packaged in an `.aq`. Object creation
type-checks entry commands without running them and produces no separate
debug file. A multi-source `llvqm -g` build applies the flag to its temporary
objects. For an unmarked object or IR without a companion the debugger
falls back to block and instruction numbers wherever positions are unknown.

### What the companion contains

The `llvqm.debug-info/1` JSON file contains a checked circuit, its hash,
the output's SHA-256 digest, source locations, optimization changes and
a checksum. Each mapped instruction has an `origins` array with original
instruction indices. LLQ ranges use one-based Unicode columns and exclusive
`endLine` and `endColumn` positions. Origins marked `candidate` are possible
sites of a shared continuation. The top-level position in such a row is a
display choice. See [source diagnostics](Inspection.md#read-a-diagnostic)
for how the terminal and SARIF distinguish candidates from contributing
instructions. A staged link records each origin's zero-based `part`.
With [logical LTO](LogicalLTO.md), one rewrite can refer to both the
end of a stage and the beginning of the next part. The independent
[host LTO](HostLTO.md) setting preserves these logical stops.
Files can contain paths, source lines and bound parameter values.
Review them before sharing them. Imported objects supply coordinates
even when the original text is unavailable.
Use [`qstrip -o COPY INPUT`](Binutils.md) to prepare a copy for distribution.

The debugger checks the output and companion and validates the saved
circuit in the kernel. A mismatch stops debugging. `-g` replaces only an
intact companion that belongs to the previous output. If a different file
occupies that path, move it aside or choose a new output name. A successful
rebuild without `-g`, including `replay -o`, retires an intact companion
belonging to the previous output. Checksums detect accidental
changes and provide no publisher authentication.

For executables, replay simulates the lowered logical circuit, including
coherent stages in link order. It never launches the executable or
opens paths from the source map. Use the same `--samples` values to
reproduce a path. This feature operates at quantum instruction boundaries.
It provides no DWARF, native program counters or live process attachment.
`--diff` starts a fresh comparison from the saved circuit.

## Version 2 stops

Use `-Og` to keep every stop from the checked IR, including all instructions
emitted by one source statement. Add `-g` to save the map. This works for
measurements expanded from `measureAll` in version 1, as well as repeated
visits to the same instruction in a version 2 loop. For an optimized build
at `-O2`, cancelled gates remain in `changes` and a fused Rz has both
original ranges in `origins`.

```sh
bin/llvqm -g -Og -S examples/first-hit-v2.llq -o retry.llqir
bin/llvqm debug retry.llqir --inputs '{"want":true}' --samples .75,.25 \
  --line 8 --occurrence 2 --max-steps 12 --json
```

This returns the state just before the second measurement, at cursor 7
after one draw. Add `--back 1` to see the preceding H. A portable debug
build uses the checked IR from the companion and advances a live shot.
Use `--max-steps` to bound the search in a loop. A step is one instruction
or terminator. The cursor in the `llvqm.control-stop/1` response is
zero-based. The event includes its block label and local instruction index.

For a program with Lean callbacks, record a trusted [standalone run](HostLink.md#link-a-version-2-program)
with `--trace-limit N`. Use `llvqm debug APP --events FILE --break host`
to locate a call. For a session transcript, the last nonempty line must
contain the cumulative observation. The debugger checks the recorded
instructions and control edges against the build, resolves calls from
the index, and returns `state: null`. Only the recorded prefix is available.
It does not start the executable or rerun arbitrary host code. Generate the
trace from the same build and keep the file with its debug companion.

## Python

```python
from llvqm import Debugger

session = Debugger("examples/adaptive.llq", [.25, .75, .25, .75])
before = session.until("measure", occurrence=3)
assert before["event"]["source"]["wireName"] == "c"
assert before["state"]["draws"] == 2
branch = session.step()
assert branch["event"]["kind"] == "branch"
assert session.back() == before
saved = session.record()
assert Debugger.replay(saved).result == session.result
```

`until` starts at the next event by default. Pass `include_current=True` to include
the cursor. `seek(0)` goes back to the start. Each move recomputes the same
trajectory from the input, skipping the need to invert a measurement or cache
all state vectors. `Debugger.replay` uses the stored IR and checks the events and
result again. It does not execute a stored source path.

The interpreter needs a full vector for the current simulation, limited to
20 qubits by default. Each snapshot returns up to 256 complex pairs by default.
Wire q is bit q of the array index. Use `--max-amplitudes 16 --offset 256`
or `session.seek(index, offset=256)` on a sufficiently wide circuit to inspect
another range. Text shows the nonzero entries in the requested window.
An amplitude limit of 0 is useful for inspecting only the control flow.

## Source positions and limits

Lean DSL calls and QIR instructions report one-based lines and columns.
A DSL branch points to the measurement that created the continuation. The
wire name is a display hint for a direct call such as `measure c`. The validated
wire number identifies the operation. Shared blocks with conflicting sites,
generated IR and inputs without positions use zero-based block and instruction
indices. The terminator follows the last operation in its block. Pass a dictionary
as `locations=` to `load` or `compile_source` to collect locations without changing
the portable IR. Rejected routing and device checks use these input positions
after tracing gate expansion and optimization. When several instructions
contribute to a gate, the message identifies the expanded position and the
report omits the input link.

This debugger observes a local floating-point simulation. A replay describes
one sampled path and cannot establish equivalence across all possible inputs.
No device job is submitted.

## Find the first change in behavior

```sh
bin/llvqm debug examples/rotations.llq --bind theta=pi/3 --samples .25 --diff --jit
bin/llvqm debug examples/rotations.llq --bind theta=pi/3 --samples .25 --diff --jit --json > trace.json
```

`--diff` compares the input and each successive optimization stage under
the same bindings and draws. `--jit` also checks each stage against an LLVM ORC
execution. This can be expensive. The local runtime records actual block entries,
conditional reads, measurements, reset results and consumed draws. Probes are
added only to regenerated, checked QIR in the temporary ORC session.
Exported QIR and ordinary shot JSON keep their original format.

To inspect an external transformation, use `--passes '' --against modified.ll`.
Repeat `--against` for successive stages with the same input conventions.
In Python call `session.compare(passes=[], stages=[("edited", other_ir)], jit=True)`.
Each supplied stage must be valid and have enough samples. The comparison
assumes stable block, wire and measurement identifiers. Renumbering can
produce an observable difference. Run separate comparisons for different
draw lists to avoid comparing unrelated branches.

The first mismatch reports the stage, observation, changed fields and available
source lines. The CLI exits 1 on a mismatch. For the built-in passes, each group
of cancellations shares a stack. The record identifies original instructions
even after a nested cancellation. A fused Rz carries all contributing positions.
Candidate changes and a possible floating-point boundary crossing are clues,
not a proof of causation. A probability difference greater than `1e-12` is
reported. Smaller differences can still change an outcome, which is always
reported. Equality here covers the sampled observations, not equality of
the full quantum states. See [Verification](Verification.md) for theorem scope.

`build --simulate` and `build --jit` include the comparison under
`execution.comparison`. A separate replay of explicit shots uses
`bin/llvqm run PATH --jit --samples-file samples.txt --json`. The first
line gives the qubit count, result slot count and shot count. Use `inspect`
to read `qubits` and `result_slots`. The latter is one plus the highest
measurement ID in any block, or zero without measurements. It can exceed
the public width and the number of draws on any one path. Each subsequent
line gives a draw count and the draws for one shot, separated by spaces.
Python callers can use `run_samples(ir, rows, jit=True)` with an iterable of
draw lists.

The amplitude display gives each array index and basis state with wire 0
as the least significant bit on the right. Public bitstrings use the
circuit's readout order. With `--against`, the input validates all bindings
and each comparison file receives only its own declared parameters.
This allows direct comparison with already bound QIR.

## Reduce a reproducer

```sh
bin/llvqm reduce examples/bell.llq --mode omit --gate cx --wire 1 --samples .25,.75
```

Here `omit` models a fault by dropping each matching CX that touches wire 1.
This example deliberately changes the circuit for investigation. The default
`jit` mode looks for a disagreement between Lean and the local ORC runtime.
`--mode passes` compares optimization stages with the given `--passes`.
The optional `ux` mode uses the common fixed [comparison predicate](UX.md).
A matching baseline is required. The original and final sizes both refer to parsed QIR, so folding a jump during serialization cannot count as a reduction. A missing draw, a different first discrepancy
or a parse error cannot establish the original condition.

Provide all bindings at the start. The search uses the concrete numeric QIR
after binding, with a fixed list of draws and a fixed qubit allocation. It tries
removing an arm, dropping blocks that become unreachable, and deleting groups
of instructions followed by individual deletions. After each improvement it
restarts with the smaller program. It validates references, regenerates QIR,
checks it with LLVM and replays the parsed candidate. The first different
observation, changed fields, affected wires and results, and public output
must reproduce. This greedy search makes no global minimality claim.

`--max-trials` limits the total number of trials including the baseline and
invalid attempts, up to 128. `--json` reports `stop` as `budget` or `exhausted`
and reports separately whether the search reduced the example. Size is
ordered by instruction count, then conditionals, then blocks. Each run saves
`reduced.ll` and `investigation.json` in a fresh directory under
`llvqm-investigations/`. Check the saved file with
`bin/llvqm reproduce PATH/TO/investigation.json`. Reproduction checks the
sibling file's hash and reevaluates the predicate. It never runs the command
recorded in the manifest. Python provides `reduce_circuit` and `reproduce`.

These files are for diagnosis only. The search leaves the input, build receipts
and device files alone. Its deletions have no equivalence guarantee.
