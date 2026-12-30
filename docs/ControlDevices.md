# Acyclic LLQ 2 on a pinned device

Build from a portable [LLQ 2 program](ClassicalControl.md), checked
`.llqir` or [compiled object](Objects.md). The compiler keeps measurements
live and checks the paths available on the chosen device. Input ports and
angle bindings must be fixed at build time. See [Build](Build.md) for the
offline tools and [Artifacts](Artifacts.md) for the file readers.

## Follow a measurement through the build

In [feedback.llq](../examples/device/feedback.llq) the first measurement
controls an X on the second wire. Both arms join before the last
measurement. Use the following commands from a built checkout.

```sh
work=$(mktemp -d)
src=examples/device/feedback.llq
bin/llvqm -march=h2 -save-temps "$src" -o "$work/feedback.bc"
bin/llvqm -S --stage device -march=kingston "$src" -o "$work/feedback.qasm"

bin/llvqm build "$src" --target h2 --target kingston --budget 1 \
  --samples .25,.9 --path-samples .75,.1 --report "$work/view.html" \
  -o "$work/checked" --json > "$work/build.json"
bin/llvqm verify-build "$work/build.json"
```

Open `view.html` to compare two local paths. The first row executes X
and returns `11`. The second skips X and returns `00`. The build checks
both branches even if you supply only one row or omit simulation.
`--simulate --seed N` uses the on-demand version 2 draw stream and
records the values actually consumed. `--jit` adds local ORC replay.
These samples exercise the logical program and its native schedule.
They make no prediction about a noisy processor.

```sh
bin/llvqm -c examples/device/bell.llq -o "$work/bell.oq"
bin/qlink "$work/bell.oq" -march=forte -mtune=h2 -o "$work/bell.json"
bin/llvqm build "$work/bell.oq" --target all --budget 1 \
  -o "$work/bell" --json > "$work/bell-build.json"
bin/llvqm verify-build "$work/bell-build.json"
```

The [Bell program](../examples/device/bell.llq) uses terminal measurements
and works on all three profiles. Compiled definitions can be linked
without their source. `-march` fixes the device and the file format.
`-mtune` selects a ranking criterion. For estimated costs, input matching
and offline replay, see [Profile-guided placement](ProfileCost.md).

| Device | Checked file | Control and output |
| --- | --- | --- |
| Quantinuum H2 | Adaptive QIR bitcode (`.bc`) | Acyclic branches, joins, intermediate measurement and reset under the pinned profile. The reader checks branch targets and ordered result slots. |
| IBM Kingston | Physical OpenQASM 3 (`.qasm`) | Gate-only conditional arms can rejoin. Nested conditionals and conditional measurement or reset are unavailable. Direct output requires the same ordered list of distinct result slots on every return. The pinned ISA leaves explicit classical stores unverified. |
| IonQ Forte | Native circuit (`.json`) | Only terminal, single readout per data wire. The receipt maps physical wire order to logical bits, including repeated slots and constants. Live conditional execution is unavailable. |

A computed output such as `return x ^^ y` can require conditional
execution even in a straight-line source program. On Forte or Kingston,
return the distinct measurement bits in order, for example
`return #v[x, y]` with result type `Vector Bool 2`, and compute the parity
of each pair after the shot.

For example, `bin/llvqm -march=forte examples/device/feedback.llq`
identifies the conditional at line 8. A failed driver request leaves the
destination untouched. A multi-device build retains checked files from
the other devices. Exit 1 reports a definite failure and exit 3 an
unverified capability in the absence of a definite failure.

## What the checker accepts

Supply `--inputs '{"enabled":true,"n":"3"}'` for a program declaring
Bool `enabled` and Nat `n`. Nat values use canonical decimal strings.
Supply exact angles such as `--bind theta=pi/3` where required.
The checker validates types, inputs, every edge and the finite-width
certificate before specializing the graph. All Nat operands and results
must have proven bounds at most `2^64 - 1`. A conservative upper bound can
reject an expression even if a path condition would make it safe. Errors
include the original block and instruction, with source ranges when known.

The following requests illustrate the boundary.

```sh
bin/llvqm -march=h2 examples/feedback-v2.llq --inputs '{"rounds":"1"}'
bin/llvqm -march=h2 examples/host-v2.llc --inputs '{"n":"13"}'
```

The first graph has a back edge even for that small input. The second
contains a Lean host call. Device output rejects both, as well as an
explicit `fail` on any arm. Use local execution for host calls. Loops
remain supported by the interpreter and eligible
[general exports](ClassicalControl.md#direct-export).

## What gets verified

[The Lean scheduler](../LLVQM/Control/Device.lean) builds a native block
schedule directly from the checked control graph. Exact gate expressions
survive until the device backend realizes them. Boolean and bounded Nat
operations become shared decision diagrams over measurement slots.
Known conditions can select a single edge. Profile counts never select
an edge. An incoming edge supplies all its arguments in parallel.
At a join the scheduler shares a continuation only when all slots it
reads are available on every incoming path. Otherwise it keeps distinct
continuations. A profile that cannot distinguish copies of a block
containing native operations cannot be used for a placement estimate.

The existing native checker reconstructs each candidate using that
schedule, including routing, compatible placements at joins, gate
templates and output order. A successful candidate also passes the
device constraints and file readback. The audited device theorem starts
at the checked schedule. The version 2 specialization is executable Lean
code whose result is validated and replayed. The theorem does not cover
this specialization, numerical rounding or processor behavior.

The `llvqm.device-control/1` record in `devices.DEVICE.control` contains
the hashes of the input, optimized graph and schedule, the fixed ports
and bindings, per-block bounds, source block labels and instruction indices.
`verify-build` reconstructs these from the saved input and compares them,
then rechecks selected files and the evidence used for their selection.
The driver saves its per-device record in `device.json` with `-save-temps`.
See [the tests](../tests/test_control_device.py) for sparse block labels,
arm-local measurements, unobserved paths, altered records and file changes.

Before scheduling, the driver checks that at least one selected device can
hold the data qubits. Each device still receives its own capacity check
during search. Compiler work limits bound decision-graph depth and node count.
The schedule allows 100,000 blocks and 2,000,000 units. Each block and output
entry costs one unit. Each copy of a quantum operation costs one unit plus
one for each wire and each character in its angle expressions.
An exhausted compilation budget yields an unverified result.
Increasing the number of simulated shots cannot change this limit.
