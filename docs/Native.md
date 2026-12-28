# Native circuit lowering

The physical circuit path is separate from the existing Kingston Composer
export. `llvqm.native.lower(ir, "kingston", labels=[4, 3])` uses the pinned
IBM profile, preserves private result slots, and emits the ordered physical
operands of each CZ. Wire labels index the chip. They need not start at zero.
The physical span is one plus the largest address in use.

The kernel, a [separate checker executable](Verification.md#separate-checker-executable),
reconstructs each candidate in this order.

1. Bind the source and reduce it to the common gate vocabulary using the
   existing exact Composer decomposition. This keeps the LLVQM phase of
   `u3`. Native builds keep authored barriers and omit the synthetic CX
   markers used only for the separate Composer export.
2. Replay the routing proposal and check its directed edges, decoded
   logical operations, measurement destinations and layouts at joins.
3. Check each concrete native instruction list against the intended
   operator. The equality includes the exact residual phase. On Kingston
   SX followed by Rz(π/2) and SX implements H exactly. Two such H gates
   around a CZ implement CX. A SWAP uses three directed CX templates.
   The pulses of a coherent interval are then [joined](#joined-pulses).
4. Accumulate the residuals in each coherent interval. Check a scalar
   correction on a data wire or emit a checked correction on a single
   reusable zero wire under the [allocation rule](Phase.md).
5. Check the physical instruction list against the pinned ISA. Check both
   arms of each structured condition. Measurement, reset and nested
   control inside an IBM conditional are rejected. No hardware is contacted.

## Joined pulses

The template of each gate stands alone, so neighboring templates often
meet in pulses that one shorter list can replace. On Kingston and Forte
the kernel shortens the list of a coherent interval as follows.

- Kingston sums adjacent Rz angles, moves Rz and X through a CZ, joins two
  SX into one X, turns SX Rz(kπ/2) SX into a single SX, and cancels two equal
  CZ. A Bell pair uses one CZ and three SX or X pulses.
- Forte keeps Z rotations as a frame and changes the axes of the later
  pulses. It joins two ZZ on one pair when at most two GPi2 pulses on one
  of the wires stand between them. `cx; rz(t); cx` and a controlled phase
  become one ZZ through a part of a quarter turn. The angle of each ZZ stays
  between zero and one quarter turn.

The search for a replacement is untrusted. The kernel compares the exact
matrices of the replaced pulses and their replacement, up to a recorded
scalar that enters the phase debt of the interval. It also checks that
every pulse in between acts on other wires or commutes with the moved
one. [Merge](../proofs/LLVQMProofs/Merge.lean) proves that such steps preserve
the operator. The kernel uses the shorter list only when it has no more
two-qubit gates and no more pulses, including the phase correction.
In a `llvqm.build/4` target, the `origins` entry for a pulse contains its
`block` and an `instruction` position. When a window combines several
source positions the entry also lists their sorted instruction numbers
in `contributors`, including the anchor. Earlier builds kept only the
last position. A commuting pulse that simply moves through a two-wire
operation retains its own position.

The strategy skips a proposed replacement with an exact angle longer
than 384 bytes. It also skips a ZZ replacement unless rational bounds on
π place the entire angle between zero and π/2. Separate templates remain
available in both cases. H2 keeps the separate templates. Barriers, measurements, resets and
branches end an interval, and nothing is joined across them.
A build records its version of these rules through the manifest schema,
so [older manifests](Build.md) still rebuild with their original pulses.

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
[Emission](../proofs/LLVQMProofs/Emission.lean) then reads the actual
program blocks, including their operations and control fields, without
requiring the segment trace as input. `Native.emitted_walk` equates the
result with the internal execution. The data projection removes only the
clean carrier, identified by physical address. The readback check verifies
the exact split, and the operator theorem accounts for the scalar and
restoration before the density-matrix projection. Without a carrier the
projection is the identity.

[The pipeline proof](../proofs/LLVQMProofs/Pipeline.lean) composes this
result with H2 address packing. Kingston and H2 use the standard Flow
walk on data. Forte uses the physical pulse interpretation and its
terminal readout contract. `program_json` binds the `program` field of the
kernel's JSON value to the audited representation. JSON text encoding,
file codecs, hardware observations and rounding are outside this proof.
Separate theorems cover the text and the rounded angles of an
[IonQ file](Artifacts.md#what-lean-checks-in-an-ionq-file), of a
[Kingston file](Artifacts.md#what-lean-checks-in-a-kingston-file) and of the
[LLVM assembly behind an H2 file](Artifacts.md#what-lean-checks-for-an-h2-file).
The file checks decode the staged bytes separately.

## Physical OpenQASM 3.0

The Kingston codec writes physical operands such as `$3`, bound binary64
radians and indexed classical bits. Each condition uses `if (reg[i])`.
The pinned Qiskit importer and [IBM Quantum Composer](https://quantum.cloud.ibm.com/composer)
both loaded the two-qubit feedback example with this spelling. Composer
rejected a comparison between one bit and the integer `1`.

When every exit returns the same distinct measurement IDs, Kingston
measures those results directly into `llvqm_out` in public order. Any
remaining measurements go into `llvqm_mem`. For duplicate bits, constants
or differing exits, the writer needs classical output assignments. The
reader checks their operands, values and locations. The pinned ISA does
not establish support for these assignments, so the build reports them
as `unverified` and withholds the file.

Use `kingston.logical_bits(program, raw, order="classical")` for ascending classical indices,
private register first when both are measured. For a Qiskit counts key use
`kingston.qiskit_bits(program, key)`. It checks the register widths and
reverses register and bit order before applying the exit projection.
For example, Qiskit's `"01"` on a single identity-ordered two-bit register
decodes to `"10"`. The equivalent call is
`kingston.logical_bits(program, "01", order="qiskit")`. A string of the
right width can represent either order. For compatibility, omitting the
order assumes ascending classical indices and warns on multi-bit input.

The Lean kernel shares specialized control-flow nodes. Each test retains
previous outcomes only while a later instruction could test them. The
writer ends each pair of arms at their nearest common continuation.
The reader independently reconstructs instruction edges from the OpenQASM
AST and compares them with the kernel graph, including both branch targets.
[Lean then writes the same text](Artifacts.md#what-lean-checks-in-a-kingston-file)
and compares it with the file.
This keeps sequential feedback linear. Specialization and structured
output each allow 100,000 block visits. Exceeding either limit gives an
unverified result. The ISA checker sees the actual nesting in the file.
The [pinned profile](../profiles/README.md) records the physical constraints covered. This path does not test job limits,
live calibration or the availability of an IBM account.

## IonQ Forte

The [native-gate definitions](https://docs.ionq.com/features/getting-started-with-native-gates)
use an equatorial GPi, a half pulse GPi2 and an Ising ZZ. The exact IR
stores radians. The external axis is the angle divided by 2π in turns,
with a period of one turn. ZZ(t) applies exp(−iπt Z⊗Z) and is checked
in the interval from zero to one quarter turn. A quarter-turn ZZ with
two local rotations implements exp(iπ/4) CZ. The checker retains the
residual −π/4, including when a CX is part of a SWAP. Interactions
through smaller angles come from [joined pulses](#joined-pulses).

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
