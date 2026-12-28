# Checking a device file

The [native CLI](../Driver/DeviceFile.lean) pairs immutable file bytes with
their readback receipt. It writes the selected image only after checking
the target and the reconstructed instructions. `verify-build` reads the
installed file and checks the name, digest, target, readback and receipt.
It also [rebuilds the candidate search](../Driver/VerifyDevice.lean).

In the [Python API](../python/llvqm/artifacts.py), `Artifacts.stage`
gives each candidate a private file on the destination
filesystem. A codec supplies the writer, a projection of the exact target
program, an independent reader and device checks. Write and projection
receive separate copies of the program. The reader receives only the bytes
read from disk. A candidate passes when the following agree.

1. The projected and reconstructed instruction trees have the same types,
   operands, parameters, measurement destinations, branches and output order.
2. Each device check returns `checked`. A missing capability is unverified.
3. The bytes to publish still have the checked SHA-256 hash.

Publishing moves that file to its final name. It never calls the writer a
second time. Files inherit the usual permissions from the process umask.
The published run directory uses mode 0755 subject to that umask. Only the
staging directory is private to its owner. Receipts belong to the active staging directory and can only
be used once. Recheck an existing output with `recheck`, its target program,
the corresponding codec and the saved receipt. This also detects an older
device revision or a changed file with identical decoded instructions.

## Build manifest versions

Current builds write `llvqm.build/4`. The verifier also accepts
`llvqm.build/3` of v0.1.3, `llvqm.build/2` of v0.1.2 and `llvqm.build/1`
with the full phase evidence introduced in v0.1.1. The schema selects
the original rules for optimization passes, Kingston conditionals, pulse
joins, phase-wire previews and corrections for zero phase debt. An older rule only changes
which proposal is rebuilt. Every proposal passes the same kernel checks.
Use the v0.1.0 `verify-build` command for a v0.1.0 manifest and its
original artifacts. That version recorded no phase contract. The report
reader can display both formats without reconstructing missing evidence.

An exact circuit angle whose numerator or denominator exceeds 4,096
decimal digits, or a lower limit set by the Python runtime, exceeds the
local reader's processing limit. A build reports this as unverified
(status 3) and suggests splitting the rotation.

## What rounding covers

The exact input to a conversion is a rational number of radians plus a
rational multiple of π. The checker encloses π using Machin's formula and
the alternating series for arctangent. It increases precision until both
endpoints round to the same finite binary64 value. If zero, a periodic
boundary or a rounding midpoint remains ambiguous after 8192 bits, the
result stays unverified. The absolute error bound is rounded upward in
the output unit, after any declared axis reduction.

A successful comparison covers the encoded value. It gives no bound on
the device's analog implementation or noise. The
[IonQ](#what-lean-checks-in-an-ionq-file) and
[Kingston](#what-lean-checks-in-a-kingston-file) files are also checked inside
the Lean proof boundary, and so is the
[text from which an H2 file is assembled](#what-lean-checks-for-an-h2-file).

## IonQ native input

The JSON file contains the `input` object for an
[IonQ v0.4 single-circuit job](https://docs.ionq.com/api-reference/v0.4/jobs/create-job).
It has only `qubits`, `gateset` and `circuit`. Job settings and the
LLVQM envelope are separate. The two GPi axes are periodic in turns.
ZZ uses a bounded interaction angle in turns. The reader rejects extra
keys, duplicated fields, undefined gates, nonfinite numbers, invalid
arities and out-of-range physical addresses.

The file has implicit terminal measurement. Its receipt links the
file hash and exact target hash to the logical output addresses and
the measurement records. Use `llvqm.ionq.decode(program, path, receipt,
raw, encoding="wire-order")` to recheck these together, or pass
`encoding="decimal"` for decimal histogram keys. A wire-order string
begins at wire zero. Decoding in the absence of an encoding is unverified.

### What Lean checks in an IonQ file

After the Python reader accepts a file, the [checker](../LLVQM/Target/ForteFile.lean)
receives the exact target, the text of the file and the list of numbers in it.
It writes the expected text from the target, with only those numbers inserted,
and compares it with the file character by character. No JSON parser takes part,
so an extra key, a repeated field or a different gate cannot pass unnoticed.
Lean reads each number as an exact decimal and compares it with the exact angle,
using the rational bounds on π from Mathlib.

[`Forte.File.check_sound`](../proofs/LLVQMProofs/ForteFile.lean) proves that an
accepted text consists of the pulses of the target in the same order, with the
same gates and wires. In turns, a written angle differs from the exact one by at
most 2⁻⁵² + |r|·2⁻⁷⁰, where r is the rational number of radians in the angle.
This allows whole turns for the periodic axes and none for ZZ. `phase_error`
turns the bound into one on the phase factor.

The Python check is stricter about numbers: it requires the nearest binary64
value. Three steps remain outside the proof. Python passes the target program
and the text to the checker, the JSON request is decoded, and IonQ interprets the
file. A file with the same content but other spacing is rejected.

## Kingston OpenQASM

[Native.md](Native.md#physical-openqasm-30) describes the statements, the two
registers and the order of the public bits. The native CLI uses the
[physical OpenQASM reader](../Driver/PhysicalRead.lean) and checks the
[reconstructed branches](../Driver/Kingston.lean). The Python reader parses the file
with `openqasm3`, rebuilds the branch graph and passes each statement to the
check of the device constraints.

### What Lean checks in a Kingston file

After the reader accepts a file, the [checker](../LLVQM/Target/KingstonFile.lean)
receives the exact target, the text of the file and a decimal for each exact
angle. From the target it derives the register layout and the nested
conditionals, and writes the expected text with only those decimals inserted.
It compares this text with the file character by character. No OpenQASM parser
takes part, so an extra statement, a comment or an exchanged branch cannot pass
unnoticed. Each angle in the target needs a decimal. For repeated angles the
last pair wins. The checker validates every remaining pair, including those
for unused angles. A valid extra pair has no effect on the expected text.

[`Kingston.File.check_sound`](../proofs/LLVQMProofs/KingstonFile.lean) proves
the following for an accepted text.

- Its gates, wires, resets, barriers and measurements are those of the target.
  Different measurements use different bits inside the declared registers.
- `Document.run` gives the statements a meaning in the order of the text,
  including the conditionals and the assignments at a return. With the exact
  angles, it yields the same paths and states as the target, in the same order.
  At the end the public register holds the public bits in their order.
- A written angle v differs from the exact angle r + kπ by at most
  2⁻⁵²·|v| + 10⁻²⁰·|k| + 2⁻¹⁰⁷⁴ radians. No whole turn is removed. `phase_error`
  halves this bound for the two phases in the matrix of RZ.

The nesting comes from a search for the nearest common continuation. The proof
does not rely on that search. The checker follows the result through the
[checked branch graph](../proofs/LLVQMProofs/Routing.lean) and refuses it unless
both arms arrive at the same place. It also returns its register layout, and
the build compares it with the layout behind the receipt's `readout`.

The branch structure follows the rules of the release that wrote the build, as
the schema of its manifest records them. The theorem holds for every version of
these rules. The checker refuses a version that it does not know, and a file
whose structure belongs to another version.

These parts remain outside the proof.

- **Device constraints.** The coupling map and the limits on conditionals are
  checked on the statements extracted by the native or Python reader.
- **Transfer.** The driver passes the target program and text to the
  checker, which decodes the JSON request.
- **Meaning.** `Document.run` states how LLVQM understands OpenQASM 3.0 and the
  gates `x`, `sx`, `rz` and `cz` of `stdgates.inc`. That IBM's importer and
  the device agree with it is an assumption.
- **Results.** `logical_bits` and `qiskit_bits` decode measured bits in Python.

The Python check is stricter about numbers: it requires the nearest binary64
value. A file with the same content but other spacing is rejected. Files that
need classical output assignments pass this check, but the pinned ISA does not
establish support for them, so the build still withholds them.

## H2 bitcode

Use `llvqm.h2.CODEC` for the H2 target. The writer calls `llvm-as` on
the device module without linking any local runtime. On the staged bytes,
`opt -passes=verify` checks LLVM validity and `llvm-dis` reconstructs the
module. A reader for the emitted subset consumes the entire module and
requires the QIR 2.0 flags, static resources, entry point, declarations,
output labels and one return. It decodes gate operands, binary64 radians,
result addresses, true and false edges and public outputs from the actual
instructions. The reader ignores comments and never executes the file.

Each receipt distinguishes LLVM verification, QIR version, H2 profile
checks and agreement with the exact graph after rounding. The
`devices.h2.artifact.tools` field identifies the validator used at build
time. Both paths bind `llvm-as`, `opt` and `llvm-dis` versions to the
winning candidate.

- The [native reader](../Driver/H2Read.lean) and [profile checks](../Driver/H2.lean)
  run without Python. Their receipts record `llvqm-h2-readback` version 1
  and `quantinuum-qircheck-profile` version 0.9.0. The CLI applies the same
  native checks when replaying older receipts. It checks the recorded
  validator version against the profile without invoking the Python package.
- The Python API runs the pinned
  [Quantinuum validator](https://pypi.org/project/quantinuum-qircheck/0.9.0/).
  Its receipts record `quantinuum-qircheck` version 0.9.0. A missing or
  mismatched package leaves H2 unverified in Python. To run this independent
  check on a CLI build, call `llvqm.recheck_build` with the adapters installed.

A different installed LLVM version
leaves the artifact unverified (exit 3) and reports both versions before
decoding. Changed bytes or a receipt inconsistent with the winning
candidate still fail verification (exit 1).
A well-formed module can still fail the last check, for example when its
true and false targets are exchanged. The reader intentionally rejects
other QIR dialects and extra definitions, even if LLVM accepts them.

### What Lean checks for an H2 file

The published file is bitcode, which Lean does not read. The build connects it
with a checked text in two steps.

1. Python renders the module as LLVM assembly. The
   [checker](../LLVQM/Target/H2File.lean) receives this text, the exact target
   and a decimal for each exact angle. It writes the expected module itself and
   compares every character, including the labels, declarations, attributes and
   flags.
2. `llvm-as` assembles the same text again. The result has to equal the
   published bytes.

[`H2.File.check_sound`](../proofs/LLVQMProofs/H2File.lean) proves the following
for an accepted text.

- Each call stands for the operation of the target on the same wires. The name
  of an intrinsic is translated back by a separate table.
- Measurement r of the text writes the static result r. No branch goes
  backwards.
- `Module.run` gives the blocks, calls, branches and output records a meaning.
  With the exact angles, a run from the entry yields the same paths and states
  as the target, in the same order, and records the public bits in their order.
- A written angle differs from the exact one by at most the bound of a
  [Kingston angle](#what-lean-checks-in-a-kingston-file).

These parts remain outside the proof.

- **LLVM.** `llvm-as` has to translate the text faithfully, including the
  rounding of each decimal to binary64. A repeated run cannot reveal an error
  that `llvm-as` makes both times.
- **Transfer.** The driver passes the target program and text to the checker,
  the JSON request is decoded, and the driver compares the bytes.
- **Meaning.** `Module.run` states how LLVQM understands the QIR intrinsics.
  That the compiler and the device of Quantinuum agree with it is an assumption.
- **Device constraints.** The native profile checks and the Python API's
  Quantinuum validator are outside the theorem.

`llvm-dis` and the Python reader are not needed for this argument. They stay as
an independent comparison, and the Python reader requires the nearest binary64
value of each angle. If they agree with the target but the bytes differ, for
example because another build of the same LLVM version wrote the file, the
artifact stays unverified (exit 3).
