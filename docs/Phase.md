# Exact scalar corrections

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

Device builds preserve exact phase even for a terminal measurement. This
keeps one operator contract when the sequence is reused or placed under
control. A separate [projective export contract](https://github.com/llvqm/llvqm-project/issues/110)
is tracked for v0.1.1. Unused declared wires count toward the determinant test, so
adding one can make a costly data-only correction possible. For example,
a single `p(pi/4)` on four data wires needs 505 extra gates in the primary
Kingston template, including 70 CZ operations. Eight consecutive
`cp(pi/4)` operations on the same pair of five data wires share one
correction and use only the 16 entanglers of the decompositions.

Each candidate has a limit of 8,192 native correction gates across the
whole graph. This accommodates a single seven-carrier Kingston parity
network in either template and bounds repeated expansions. A preflight
count uses the same template lengths and exact phase residuals as
lowering. If the limit is exceeded, the candidate is unverified
(`phase-limit`) and the diagnostic gives a lower bound. An eight-wire
Kingston `p(pi/64)` already needs 13,793 correction gates with the primary
template. No approximation, phase omission or extra wire is authorized by
this limit.

The CLI and HTML report show the correction's share of native gates and
two-qubit gates. In the JSON build result each successfully lowered
candidate's `phase` object counts actual operations appended to coherent
runs. `gates` and `two_qubit` are included in the corresponding totals
under `metrics`. `runs` counts all coherent segments, `corrected` counts
segments with a nonempty correction, and `limit` records the cap. The
checker compares the emitted count against the preflight count. These
are graph-wide counts, so each block contributes once.
