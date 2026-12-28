# Circuit and compilation costs

`llvqm inspect` and `llvqm.metrics.metrics(ir)` retain the whole-graph
counts. `two_qubit` counts gates with exactly two operands, once per
stored block. `path_two_qubit_max` is the maximum along a single
control-flow path. A block adds its own count to the larger of the
already computed successor costs. The same suffix may be used by many
predecessors but appears only once on a path. Measurements, resets,
barriers and three-wire gates do not count as two-wire gates.
`multi_qubit` and `path_multi_qubit_max` count gates with at least two
operands in the whole graph and on the most expensive path respectively.
The two path maxima are computed independently.

The metrics of a candidate for Kingston or Forte also have `pulses`, the
number of physical one-qubit pulses once per stored block. These are SX and
X on Kingston and GPi and GPi2 on Forte. An Rz on Kingston only changes the
frame of later pulses and does not count here, although it counts in
`gates`. The CLI and the report show the number as 1Q pulses. It does not
take part in the ranking.

`path_depth_bound` schedules each operation after the previous operations
on its wires and synchronizes the wires of a barrier without charging a
gate. Measurement and reset each cost one layer. A block boundary starts
a fresh schedule. These are structural bounds over the DAG. They include
all syntactic branches and make no prediction about device calibration,
latency, probability or subsequent vendor optimizations.

For an [acyclic LLQ 2 program](ControlDevices.md), the device metrics
apply to its checked schedule. Use [`llvqm profile`](ProfileCost.md)
to count actual block visits and outcomes, including for a local loop.
Measured visit counts and hypothetical per-operation costs are reported
separately from these structural bounds.

```python
from llvqm import load, trace
from llvqm.metrics import Compilation, metrics

with Compilation() as stats:
    source = load("examples/rotations.llq")
    result, records = trace(source, timings=stats.passes)
print(metrics(source), metrics(result))  # gates 4 → 3, depth bound 5 → 4
print(stats.report())
```

The elapsed times include kernel transport. Adjacent inverse-cancellation
rules share a stack and run as one pass. The timing list reflects those
actual runs, including repeated rotation passes. Replay records contain
no clock or memory readings.

With `python/requirements-metrics.txt` installed, the memory sampler
records the largest observed sum of resident bytes for the compiler
process and its descendants over the compilation interval. Samples are
20 ms apart by default. Short-lived peaks may fall between samples, and
shared pages can count in more than one process. A missing dependency
or denied access produces a null peak and an explanation. Neither the
sampling thread nor timing data participates in candidate selection.

## Verified search

With calibration, noise and frequency inputs, the search records both
the structural order and the [estimated order](ProfileCost.md) for the
same set of eligible candidates. Only `--prefer-estimated` changes which
order selects the winner. Eligibility still requires transformation,
target constraints and file readback to pass. A zero-frequency arm
cannot excuse a device violation.

The default budget is six proposals per device, with seed zero. The
upper bound is 64. The first proposal always uses the default pass
pipeline, source wire order and primary decomposition. With exact phase,
the search pairs each eligible plan with a second proposal using a clean
phase wire. Both count toward the budget. A budget of one keeps the
baseline, and a budget of two can compare both strategies on that layout.
When no optional wire is eligible, the next slot goes to another plan.
A circuit whose separate templates leave no phase can still get one from
[joined pulses](Native.md#joined-pulses). Then every plan after the baseline
allows the spare wire without a second proposal. The kernel joins pulses
only where that does not raise the cost, corrections included, and leaves
the wire out when nothing needs it.
Later plans vary the order of cancellation and rotation passes, native decompositions,
connected layouts and whether to retain terminal SWAPs. For sparse coupling graphs the placer
attempts a connected embedding of the interactions. It follows chains
from an endpoint and backtracks at dead ends, trying at most
100,000 addresses for the initial deterministic placement. Seeded retries
use `max(2048, 32 × logical qubits)` addresses each, as do all placements
during replay of build versions 1 through 3. If the search fails, the
greedy fallback prioritizes frequently interacting wires.
Seeded layouts vary the starting address and tie breaks while preserving
the interaction graph as far as possible. The report records every
plan that was tried. This is a bounded comparison, with no claim of
global optimality.

For a circuit that does not embed directly, the placer also tries
up to 32 seeded connected patches. It routes the interactions of all blocks
backwards to suggest an initial placement, then scores it forwards. Plans marked
`lookahead` keep up to 16 layouts and score SWAPs against the next eight
two-qubit gates. They split a shortest path between the two endpoints,
considering up to three such paths. The search is limited to 2–128
interactions and at most 24 occupied wires. Longer streams and directed
graphs without a connected bidirectional subgraph keep the ordinary
shortest-path search. A SWAP still needs two occupied wires on a
bidirectional edge.

A plan with `retain` leaves each SWAP in place, and a block starts in the
layout in which its predecessors end. The blocks that lie on every path
are planned together and determine these layouts. Where two paths meet in
a block, the kernel requires the same layout on both. An arm that moved
wires returns to that layout with SWAPs before its last branch, or after
each gate when this is cheaper. The `entry` and `exit` of each block in
`parts` record the layouts, and a missing `entry` means the initial
placement. Rechecking older manifests reproduces their original routing
choices, which restored the initial placement before every branch.

A proposal supplies decisions and routing hints. The Lean kernel starts
with the validated source and rebuilds the optimized input, parameter
binding, common decomposition, route, physical operations, phase
correction and device view. The [composition theorem](../proofs/LLVQMProofs/Pipeline.lean)
covers the same successful reconstruction. The [routing proof](../proofs/LLVQMProofs/Transport.lean)
compares the physical state to the embedded logical state after each
operation, updates the embedding for each inserted exchange and checks
its restoration before a join. The final list of paths agrees in order,
public bits and probability for arbitrary logical inputs.

For Kingston, the kernel checks a certificate for the shared branch graph.
Each entry associates a block and its known measurement results with a
graph node. At a join, the builder keeps measurement results shared by all
incoming paths. This preserves known enclosing conditions across internal
joins and allows later measurements to stay outside completed branches.
[Routing.structured_preserves](../proofs/LLVQMProofs/Routing.lean) shows
that executing the accepted graph from its entry gives the original
ordered paths for every input state and step bound. This covers the
compact graph consumed by the scheduler. Python's formatting of the graph
as OpenQASM is checked separately by readback.

The other device cases cover Forte's implicit readout and H2's result
allocation. The proof audit replays project theorems and checks their statements and dependencies.
Python separately checks the pinned constraints, replay of the proposed
optimization and [the staged file](Artifacts.md).

Ranking requires the theorem for the requested [operator contract](Phase.md).
An explicit projective run checks the residual for the entire standalone
artifact with a separate [pipeline proof](../proofs/LLVQMProofs/Standalone.lean).
The ranking excludes any trial missing a check. The objective determines
the cost keys, in priority order.

| Objective | First | Second | Third |
| --- | --- | --- | --- |
| `two-qubit` (default) | Worst-path two-qubit gates | Depth bound | — |
| `depth` | Depth bound | Worst-path two-qubit gates | — |
| `total` | Graph-wide two-qubit gates | Worst-path two-qubit gates | Depth bound |

Ties favor fewer phase wires, then the earlier proposal. Each new plan
records `phaseSpare` and the report records the full ranking order.
`verify-build` rebuilds every candidate that passed, compares its recorded
costs and evidence, ranks them again and rechecks the winning artifact.
It takes the verdict of a rejected candidate from the manifest, and the
files of the other candidates no longer exist. Earlier manifests without
`phaseSpare` retain their original proposal sequence and wire-first ranking
during verification.

A small budget can end the search before the variant with a clean spare
wire for the phase correction. If a bounded preview shows that this variant
is eligible, the search record lists it under `notTried` with the reason
`budget` and the budget that includes it. The CLI and the report show the
same note. This includes the case where only a join of adjacent pulses
leaves a phase to correct. The preview does not route or check the variant and says nothing
about its cost. The note does not affect the verdict.

Metrics refer to the checked physical graph. They count CZ on Kingston,
ZZ on Forte and two-operand QIR gate calls on H2, before any vendor
optimizations. A candidate records its proposal, proof identifier,
constraint and file checks, phase allocation reason, [correction gate
counts](Phase.md#cost-and-limits), metrics and rank or a diagnostic. A
rejected candidate keeps its own diagnostic. If no candidate qualifies,
the device summary identifies the common cause or the set of failure
codes. SHA-256 digests bind the source, parameters, pinned profile,
transformation record, exact target, readback and file bytes. They detect
changes against a trusted report and do not authenticate its author.
