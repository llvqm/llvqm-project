# Exact scalar corrections

The common lowering keeps LLVQM's existing `u3` convention. A template returns
a sequence with matrix V and a residual angle a such that the intended matrix
is exp(ia) V. Scalar contributions add exactly inside a coherent run. Each
measurement, reset, barrier and control transfer ends the run. The tests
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
same scalar exp(ia) for every input. On a line, exchanges move the target
next to the controls and back. Every physical interaction still has to
pass the profile check.

The [parity theorem](../proofs/LLVQMProofs/Parity.lean) proves the
formula for any number of carriers. The implementation bounds this
exponential construction to eight wires (255 subsets). Larger required
constructions are unverified. An unavailable route is rejected. Neither
condition authorizes a new wire. The actual generated circuit is checked
again at native lowering, including the phase of its entanglers.
