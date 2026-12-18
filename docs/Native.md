# Native circuit lowering

The physical circuit path is separate from the existing Kingston Composer
export. `llvqm.native.lower(ir, "kingston", labels=[4, 3])` uses the pinned
IBM profile, preserves private result slots, and emits the ordered physical
operands of each CZ. Wire labels index the chip. They need not start at zero.
The physical span is one plus the largest address in use.

The kernel reconstructs each candidate in this order.

1. Bind the source and reduce it to the common gate vocabulary using the
   existing exact Composer decomposition. This keeps the LLVQM phase of
   `u3`. All generated barriers remain fences.
2. Replay the routing proposal and check its directed edges, decoded
   logical operations, measurement destinations and layouts at joins.
3. Check each concrete native instruction list against the intended
   operator. The equality includes the exact residual phase. On Kingston
   SX followed by Rz(π/2) and SX implements H exactly. Two such H gates
   around a CZ implement CX. A SWAP uses three directed CX templates.
4. Accumulate the residuals in each coherent interval. Check a scalar
   correction on a data wire or emit a checked correction on a single
   reusable zero wire under the [allocation rule](Phase.md).
5. Check the physical instruction list against the pinned ISA. Check both
   arms of each structured condition. Measurement, reset and nested
   control inside an IBM conditional are rejected. No hardware is contacted.

## What the proofs cover

[Exact](../proofs/LLVQMProofs/Exact.lean) interprets a sparse sum of
rational multiples of exp(i·(r+kπ)) in the complex numbers. It combines
terms with the same rational exponent after reducing whole multiples
of π to a sign. This is a sufficient equality test. An unrecognized
identity cannot produce a successful check.

[Verify](../proofs/LLVQMProofs/Verify.lean) lifts the checked two-by-two
and four-by-four matrices to arbitrary addressed registers. The rows of
each slice fix the spectator wires and allow all input columns, including
entangled inputs. Reversing a control or applying a pulse outside the
template's support fails the check.

[Native](../proofs/LLVQMProofs/Native.lean) proves equality of the realized
operators on each coherent interval before moving to density matrices.
The initialized auxiliary subspace is preserved under the emitted product.
The execution theorem uses these matrices and the actual classical fields
to evaluate measurements, resets, jumps, conditionals and public results.
The compilation theorem relates that execution to the routed circuit and
its logical decoding to the bound source. It covers exact angles in the
target representation. Device observations, numerical rounding and file
readback remain outside this theorem.
