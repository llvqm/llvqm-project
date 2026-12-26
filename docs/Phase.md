# Global phase at device export

The common lowering keeps LLVQM's existing `u3` convention. A template returns
a sequence with matrix V and a residual angle a such that the intended matrix
is exp(ia) V. Scalar contributions add exactly inside a coherent run. Each
measurement, reset, source barrier and control transfer ends the run.
Native builds omit synthetic CX barriers inside a decomposition. The
separate Composer export keeps its synchronization markers. The tests
exercise the resulting phase explicitly, including interference with a
control qubit. Sampling the two circuits in isolation cannot detect this error.

For n data wires, a single-wire determinant occurs to the power 2^(n−1).
A two-wire determinant occurs to the power 2^(n−2). The supported templates
have the following bounds on their primitive determinants.

| Device | One wire | Two wires | k |
| --- | --- | --- | --- |
| Forte | ±1 | 1 | max(1,n−1) |
| Kingston | fourth roots of unity | ±1 | max(2,n−1) |
| H2 | eighth roots of unity | ±1 | max(3,n−1) |

A data-only correction therefore requires a·2^k to be an integer multiple
of π. The checker uses rational arithmetic on radians and multiples of π.
A permitted determinant gives a necessary condition only. A compiler that
cannot synthesize such a correction must report that limitation. Search
exhaustion never grants permission to add a wire.

For example, on one Forte wire, `u3(pi/2,0,0)` requires an additional
scalar exp(−iπ/4) on top of Ry(π/2). Its determinant would be −i. Two
[GPi pulses](https://docs.ionq.com/features/getting-started-with-native-gates)
at 0 and 1/8 turn act on an auxiliary zero as exp(−iπ/4) and restore zero.
A Z rotation through −2a implements the corresponding correction on the
other profiles. The compiler reserves at most one free physical address
for the entire program, assuming verified zero preparation. Its address
never enters logical result registers.

The baseline reserves a wire only when at least one segment fails the
determinant test. If every segment passes and at least one phase debt is
nonzero, the search can also propose a free, initially zero wire to
reduce cost. When only the [joined pulses](Native.md#joined-pulses) leave a phase
debt, every plan after the baseline may use such a wire. The kernel checks the routed debts, physical address and
pulse restoration for that proposal. `allocation.reason` distinguishes
the mandatory and optional cases. A zero debt throughout the program
leaves the wire free.

[Ancilla.lean](../proofs/LLVQMProofs/Ancilla.lean) proves the determinant
obstruction under the native determinant bound, the allocation witness,
the exact pulse readback and VJ = JU for the zero embedding J. The matrix
proof includes coherent control and composition. Device-specific template
identities, serialization into external formats, and hardware precision are
separate obligations.

## Wider corrections on data wires

When the one-wire correction is insufficient, select the smallest m for
which exp(i·2^m·a) = 1. Apply a Z rotation through 2a to every nonempty
parity of m data wires. Each parity is computed and uncomputed. Their signs
sum to 2^m − 1 for the all-zero assignment and −1 otherwise, giving the
same scalar exp(ia) for every input. On Kingston the compiler looks for a
simple path on the placed data wires, checking both directions of each
link. Exchanges move the target down that path and back. The final
one-wire rotation requires no exchange. Every physical interaction still
has to pass the profile check.

The [parity theorem](../proofs/LLVQMProofs/Parity.lean) proves the
formula for any number of carriers. The implementation bounds this
exponential construction to eight wires (255 subsets). Larger required
constructions and unavailable carrier paths are unverified. Neither
condition authorizes a new wire. The generated circuit is checked again
at native lowering, including the phase of its entanglers.

## Cost and limits

Device builds preserve exact phase by default, even for terminal measurement.
This keeps one operator contract when a sequence is reused or placed under
control. Unused declared wires count toward the determinant test, so
adding one can make a costly data-only correction possible. For example,
a single `p(pi/4)` on four data wires needs 505 extra gates in the primary
Kingston template, including 70 CZ operations. Eight consecutive
`cp(pi/4)` operations on the same pair of five data wires share one
correction. On Kingston and H2 they use only the 16 entanglers of the
decompositions, and on Forte the joined interactions leave two.

For example, apply H to five qubits, then one `cp(pi/4)` on wires 0
and 1, then measure all five. With `--budget 2` and the default
`--objective two-qubit`, the first two proposals use identical placement,
passes and decomposition. The offline profiles give the following counts.

| Target | Two-qubit gates on data alone | Two-qubit gates with one spare | Selected wire |
| --- | ---: | ---: | ---: |
| Kingston | 186 | 2 | 5 |
| Forte | 53 | 1 | 5 |
| H2 | 54 | 2 | 5 |

Both proposals preserve exact phase. The [ranking](Metrics.md#verified-search)
compares checked physical costs and prefers the data-only plan on a tie.
The optional proposal is independent of any failure of the baseline.

Each candidate has a limit of 8,192 native correction gates across the
whole graph. This accommodates a single seven-carrier Kingston parity
network in either template and bounds repeated expansions. A preflight
count uses the same template lengths and exact phase residuals as
lowering. A run with exactly zero phase debt emits no auxiliary pulses
and consumes none of the budget, even when another run needs an extra
wire. If the limit is exceeded, the candidate is unverified
(`phase-limit`) and the diagnostic gives a lower bound. An eight-wire
Kingston `p(pi/64)` already needs 13,793 correction gates with the primary
template. With a budget of two and a free zero wire, the second proposal
passes with one correction gate. The first retains its own limit diagnostic.
The limit never permits approximation, phase omission or a new allocation.

The CLI and HTML report show the correction's share of native gates and
two-qubit gates. In the JSON build result each successfully lowered
candidate's `phase` object counts actual operations appended to coherent
runs. `gates` and `two_qubit` are included in the corresponding totals
under `metrics`. `runs` counts all coherent segments, `corrected` counts
segments with a nonempty correction, and `limit` records the cap. The
checker compares the emitted count against the preflight count. These
are graph-wide counts, so each block contributes once.

## Standalone measured output

With [`build --global-phase projective`](Build.md#choose-the-operator-contract)
the user opts into a single measured execution. The original and optimized
flows must each be one static return block with a coherent body, optional
barriers and a nonempty terminal measurement suffix. At least one public
bit must come from a measurement. Reset, feedback and operations after
a measurement are rejected. Device constraints still apply. An exact
build that exceeds a limit never switches modes.

The [boundary rule](../proofs/LLVQMProofs/Projective.lean) examines
contiguous words of up to 12 fixed gates on one wire, longest first.
It multiplies their exact 2 × 2 matrices and removes a word only when
all four entries agree with ζ₈ᵏ I for some 0 ≤ k < 8. It adds each k
to the residual exponent. The checks use no numerical tolerance.
Allowed gates are `id`, `x`, `y`, `z`, `h`, `s`, `sdg`, `t`, `tdg` and `sx`.
A change of wire, a barrier, a control or a parameter ends the word.

For example, each complete wire of C_N contributes one even with other
preparations, spectator wires or a different wire order. Four alternating
Z and X gates contribute four. A partial word stays in place unless its
own product passes the same check. The sign on a controlled C₄ remains
observable. Neither optimization nor linking invokes this rule.

The [standalone theorem](../proofs/LLVQMProofs/Standalone.lean)
`LLVQM.Target.Projective.rebuild_sound` establishes

```text
J_exit U = u V J_entry
u = ζ₈^k exp(i a)          star(u) u = 1
```

U is the intended coherent product, including preparation. V is the
coherent product of the emitted device operations before measurement.
The two isometries insert data on the physical wires at entry and exit,
accounting for swaps. The checker verifies every pulse template and
accumulates the residual angle a across runs, including barriers.
The projective path allocates no correction wire. The same theorem
compares the ordered measured paths and the mass of every public event
in the complex model. Equivalent histograms alone do not establish the
operator relation. The device IR and its scalar are exact. The separate
[file checks](Artifacts.md) record numerical rounding.

For display, the CLI, HTML report and candidate JSON field `residualScalar`
combine the two contributions and reduce the rational multiple of π modulo
2π. For example, at stage 4, −43π/8 gives ζ₁₆⁵. A rational radian term
remains explicit. For stages above 128, the display uses the smallest
sufficient dyadic stage (at least 3) to keep the notation bounded.
The original `equivalence.residual` stays intact for proof replay.

For C₁ the factor is non-real. For C₄ it is −1, and for C₈ it is 1.
A minus sign on only one branch of a controlled operation changes the
result of an X-basis measurement. Before coherent reuse, rebuild the
original source with `--global-phase exact` and verify that new artifact.
Changing the metadata cannot restore the phase.

## Four-wire comparison

[The measured example](../examples/phase-cost.llq) uses H on wire 0,
controlled SWAP on 0, 1, 2 and measurement of wire 0. Wire 3 stays idle.
These v0.1.1 baseline counts use `--budget 1`, seed 0, the identity
placement and the pinned offline profiles. Both modes passed
`verify-build` on all three devices. Counts include the correction.

| Profile | Mode | All gates | Two-qubit gates | Correction gates | Two-qubit corrections | Residual angle |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| Kingston | exact | 661 | 90 | 505 | 70 | 0 |
| Kingston | projective | 156 | 20 | 0 | 0 | π/8 |
| Forte | exact | 323 | 30 | 231 | 22 | 0 |
| Forte | projective | 92 | 8 | 0 | 0 | −15π/8 |
| H2 | exact | 18 | 8 | 0 | 0 | 0 |
| H2 | projective | 18 | 8 | 0 | 0 | 0 |

The family exponent is zero throughout this example. H2 already has
zero residual in the primary template. These are offline counts before
any provider optimization.

```sh
for mode in exact projective
do
  bin/llvqm build examples/phase-cost.llq --target all --budget 1 \
    --global-phase "$mode" --report "$mode.html" --json > "$mode.json"
  bin/llvqm verify-build "$mode.json"
done
```
