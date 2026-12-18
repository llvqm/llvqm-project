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

## Physical OpenQASM 3.0

The Kingston codec writes physical operands such as `$3`, bound binary64
radians and private bit addresses. If every exit returns the same permutation
of the measured bits, it measures directly into `llvqm_out` in public order.
For duplicates, constants or differing returns it keeps the measurements
in `llvqm_mem` and writes each exit's projection as explicit bit assignments.
Use `kingston.logical_bits(program, raw)` to apply this projection to raw
measurements in ascending classical address order. IBM's [classical control
documentation](https://quantum.cloud.ibm.com/docs/en/qiskit/classical-feedforward-and-control-flow)
describes the limits of classical stores. The decoding rule uses the measured
register, without assuming that temporary stores appear in device results.

The writer can factor a shared suffix. The reader parses actual OpenQASM
statements using the OpenQASM 3 AST, distributes continuations over both
arms and compares them to the unfactored tree returned by Lean. The ISA
checker sees the actual nesting in the file before expansion. Editing a
condition, measurement destination, operand, angle, assignment or gate
fails verification. The [pinned profile](../profiles/README.md) records
the physical constraints covered. This path does not test job limits,
live calibration or the availability of an IBM account.

## IonQ Forte

The [native-gate definitions](https://docs.ionq.com/features/getting-started-with-native-gates)
use an equatorial GPi, a half pulse GPi2 and an Ising ZZ. The exact IR
stores radians. The external axis is the angle divided by 2π in turns,
with a period of one turn. ZZ(t) applies exp(−iπt Z⊗Z) and is checked
in the interval from zero to one quarter turn. A quarter-turn ZZ with
two local rotations implements exp(iπ/4) CZ. The checker retains the
residual −π/4, including when a CX is part of a SWAP.

Forte accepts straight-line circuits with implicit final readout. Each
terminal measurement must address a different data wire. Barriers are
compile-time fences. A terminal tape carries the pulse sequence, ordered
measurement records and the projection of the public output onto physical
bits. The [Forte proof](../proofs/LLVQMProofs/Forte.lean) relates these
operands and constants to the source slots for every physical bit string.
The host decoder takes either a wire-order string or a decimal histogram
key, with an explicit choice of encoding. Neither an idle wire nor the
phase wire contributes a public bit.

## Quantinuum H2-1

The H2 backend emits [QIR 2.0](../profiles/README.md) with static qubit and
result handles, an adaptive entry point and one final return. The local
JIT and its runtime helpers are separate. The backend lowers SX to H, S, H
and SWAP to three directed CNOTs. Converting P to Rz incurs a scalar that
is accounted for before a barrier, measurement, reset or block boundary.

[Result allocation](../proofs/LLVQMProofs/H2.lean) gives every measurement
definition a fresh dense address. The table maps each physical result back
to its original slot. A QIR input can read a value and reuse its old address
before branching. The importer makes these definitions distinct and H2
preserves the earlier read. Each exit records its own array with unique
labels in public order, including repeated bits and constants. The proof
tracks writes, branch choices, shared successors and the output projection
for every path. Tests also run the pinned Quantinuum validator on bitcode.
This validation is offline and does not submit a job.
