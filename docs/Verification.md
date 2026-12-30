# Implementation and verification

The seven version 1 stages use the same intermediate representation (IR), from circuit validation through file conversion and qJIT execution. The new release breaks compatibility with the legacy CLI, Lean and Python APIs, and line-oriented `.llq` syntax.

## Implementation stages

The test names below refer to the [circuit tests](../tests/test_flow.py), [backend and target tests](../tests/test_targets.py), and [Lean tests](../Tests.lean). Run the commands from the repository root after following the [setup instructions](../README.md).

| Stage | Implementation | How to check it |
| --- | --- | --- |
| 1. Common IR | [Flow](../LLVQM/Flow.lean) validates data dependencies, qubits, angles, coefficients, branches, and outputs. | Run `ci/check.sh core`. The Python test `test_bad_graph` also checks that the validator rejects invalid wires, cycles, and reads of results defined on only one incoming path. |
| 2. Lean DSL | [Circuit definitions](../LLVQM/DSL.lean), [entry commands](../LLVQM.lean), and [module checks](../Main.lean) | `test_generic_entry`, `test_import_chain`, and `test_bad_source` cover type arguments, dependent types, functions, external imports, entry overrides, and rejection of the legacy syntax. |
| 3. Measurement and typed output | [Simulator](../LLVQM/Simulator.lean), `Readout`, `measureAll`, and `measureWith` | The Lean tests and `test_readout` cover measurement paths, absent values, sample consumption, and branch limits. `test_reordered_terminal_readout` and `test_projected_terminal_readout` recompile exported circuits with reordered, repeated, omitted, and constant bits. |
| 4. Persistence and optimization | [Optimization passes](../LLVQM/Optimize.lean), [rule validation](../LLVQM/IR/Rules.lean), and [DSL generation](../Driver/DSLExport.lean) | `test_ir_and_dsl`, `test_exact`, `test_fences`, and `test_replay` check round trips, gate cancellation, exact Rz angle addition, and detection of modified traces. |
| 5. Backends | [QIR](../Driver/QIR.lean), [ORC](../Driver/ORC.lean), [C runtime](../native/runtime.c), [OpenQASM](../Driver/Qasm.lean), [QPY](../Driver/QpyRead.lean), and [target-specific gate decomposition](../LLVQM/Target.lean) | Run `ci/check.sh interop` and `ci/check.sh native`. They cover Bell circuits, nested branches, joins, all 29 [gates](../LLVQM/Gate.lean), measurement order, private bits, repeated outputs, Qiskit Aer, and LLVM assembly. |
| 6. Interfaces | [native CLI](../Driver/Native.lean), [typed linking](../LLVQM/QJIT.lean), [Python API](../python/llvqm/core.py), [Gymnasium environment](../python/llvqm/env.py), and [corpus tools](../python/llvqm/corpus.py) | Run `ci/check.sh python` for the core API and replay tests. `test_seeded_env` checks reproducibility. The [linking example](../examples/Linked.lean) exercises typed composition and result decoding. |
| 7. Proofs and integration | [Separate proof project](../proofs/LLVQMProofs.lean), [axiom audit](../proofs/Audit.lean), [test runner](../ci/check.sh), and [source packaging](../ci/package.py) | Run `ci/check.sh all` for the core, proofs, Python, interoperability, and native execution suites. |

## General classical control

The [version 2 proofs](../proofs/LLVQMProofs/Control.lean) cover local typing,
primitive range bounds, simultaneous edge arguments, finite execution prefixes
and probability mass for cyclic graphs. See the [proof boundaries](ClassicalControl.md#proof-and-backend-boundaries)
for the hypotheses and the distinction between live simulation and exact
semantics. The [control translation theorem](../proofs/LLVQMProofs/ControlPipeline.lean)
links the resolved source graph before parameter pruning to the typed
plans for OpenQASM, QIR and QPY. The [range proof](../proofs/LLVQMProofs/Ranges.lean)
is independent of worklist order. The proof follows the branch selected by
the guard and allows either measurement result. It checks order facts on
simultaneous assignments, including swapped loop parameters. The
[direct export tests](../tests/test_control_export.py) exercise OpenQASM,
QIR, QPY and CUDA-Q. The [native tests](../tests/test_control_native.py)
compare a guarded increment and a bounded prefix of a long loop with Lean.

## Coherent linking

The [logical link proofs](../proofs/LLVQMProofs/LogicalLink.lean)
cover concatenation at a checked Flow entry with the same parameters,
followed by a successful optimizer trace.

* `Dynamic.linked_walk` equates the ordered paths of the optimized graph
  with running the prefix and then the body. The prefix has no measurement
  or reset, other blocks stay unchanged and no branch targets the entry.
  The equation preserves measurement results and unnormalized path states.
* `Dynamic.linked_segments` equates the segmented operator folds before
  and after concatenation, including scalar phase under the coefficient
  laws of the optimizer.

The [linker tests](../tests/test_logical_link.py) check the construction,
invalid stage contracts, both sample paths and the separate entry created
for a version 2 back edge. Resumption and the actual host callbacks are
execution tests. The equations above apply to the logical Flow model.
They do not certify the driver or linker implementations, version 2 graph construction,
floating-point rounding or LLVM's native optimizations.

## Runtime specialization

[Open family specialization](QJIT.md#what-the-record-establishes) checks
the producer reference on each concrete request. The Lean audit covers
specialization, exact stage inclusion, the interference experiment and
relative phase. [Native tests](../tests/test_qjit.py) switch providers
on a live host, count LLVM calls and compare decoded bits against the
checked flow.

## Standalone terminal readout

The [boundary check](../LLVQM/Target/Projective.lean) admits one static
return block, a coherent body with optional barriers, and a nonempty
measurement suffix with at least one public result. For each candidate
single-wire word, `certify_sound` proves that the exact local product
lifts to the recorded scalar on the entire register. `shorten_sound`
composes these certificates, including changes of wire and retained
instructions. The exact optimizer never invokes this rule.

[Projective](../proofs/LLVQMProofs/Projective.lean) records a scalar u with
u* u = 1 and U = uV. `Rel.transport` preserves both equations under an
admissible coefficient map. `Rel.density` proves equality on arbitrary
complex input density matrices. `reduce_sound` checks the product on the
entire block and gives identical paths, including the measured public
bits and their weights. `four` checks the C₄ instance with residual −1.
`relative_minus` rules out replacing a sign on just the control-one
branch by an overall scalar. `test_projective_boundary` also checks the
generated controlled circuit, an incomplete pattern and reversed readout.

## Separate checker executable

`lake build` produces two executables. Verdicts come from
`.lake/build/bin/llvqm-checker`, built from [Checker.lean](../Checker.lean).

| Executable | Operations |
| --- | --- |
| `llvqm-checker` | Validate IR, check version 2 export bounds, optimize, bind and lower angles, place, route, reconstruct device programs and check a physical ISA |
| `llvqm` | Start the CLI, check source imports, simulate, preview proposals and validate rule syntax |

The checker reads one JSON request from standard input and writes one JSON
value. It never reads Lean source. Each operation exists in only one of the
two, so the driver cannot answer for the checker. A preview from the driver
is a proposal, and the checker reconstructs it from the original circuit.

The project modules imported by the checker leave out the circuit DSL, the
source frontends, the simulator and qJIT. Outside the project they import
`Std`, `Std.Internal.Parsec` and `Lean.Data.Json` only. `test_import_closure` fails if that changes.
This is a boundary between source modules. Any import from `Lean` makes the
toolchain link and initialize its entire library, so both files are about
the same size and the checker still contains that library.

The theorems and the [audit](../proofs/Audit.lean) speak about the
definitions that the checker calls. They do not cover `Checker.lean`
itself, JSON decoding, the Lean compiler or the runtime. The checker also
rebuilds the text of an [IonQ file](Artifacts.md#what-lean-checks-in-an-ionq-file)
and of a [Kingston file](Artifacts.md#what-lean-checks-in-a-kingston-file), and
the [LLVM assembly behind an H2 file](Artifacts.md#what-lean-checks-for-an-h2-file).
The translation of that text into bitcode by `llvm-as` is separate.

## From the source circuit to the IR

[Source](../proofs/LLVQMProofs/Source.lean) gives each `Circuit α` a meaning
without the IR. `Source.denote` returns one entry for each path of
measurement outcomes, with its unnormalized state, the wires in use and the
Lean value returned. `Source.denote_bind` assumes `Logged c` for the first
circuit `c`. Each measurement in a recorded stream must have exactly one
wire. Circuits written in the DSL satisfy this condition. Under this
assumption, composing two circuits runs the second on every result of the
first.

[Compile](../proofs/LLVQMProofs/Compile.lean) then covers the function
`compile` that builds the IR. For each accepted circuit, `Source.compile_sound`
matches the paths of the checked flow one to one, and in order, with the
results of the source. The states are equal, and the public bits encode the
returned value. The qubit count is the largest number of wires in use on any
path. This holds for every initial density matrix and every value of the
angle parameters. `Source.compile_output` adds the paths with the same
public word. `Source.restore_value` recovers the value for the readouts of
`Unit`, `Bool`, vectors, products and `Option`.

`Source.rebuild_source` and `Source.rebuild_source_projective` compose this
with the two device pipelines. They relate the source circuit directly to
the operations of the published device program.

The theorems make no assumption on the `Readout` instance. A terminal
measurement can publish its vector one bit at a time without calling
`Readout.encode`. The compiler does this only if the instance contains a
proof that the encoding is the vector itself, as the one supplied by LLVQM
does. For any other instance `Compiler.publish` first replaces the terminal
measurement by a separate continuation for each outcome, which passes the
value to `encode`. `Source.publish_sound` proves that this keeps the meaning
of every accepted circuit, and `Source.publish_vector` that circuits with the
supplied instance are left as they are.

The starting point is the value of type `Circuit α`. Elaboration by Lean,
including the notation of the DSL and the rewriting of [readout loops](../LLVQM/Readout.lean),
comes before it. A parameter that fails validation or a circuit that exceeds
a branch limit gives an error, and the theorems say nothing about it.

## Coverage of legacy features

### Circuit execution and proofs

| Area | Current implementation and evidence |
| --- | --- |
| LLQ and numerical execution | The new DSL and IR support state-vector simulation, measurement, and reset. `Tests.lean` executes all gates. Floating-point error can affect branch selection when a sample is close to a measurement threshold. |
| Coefficient theories and exact matrices | `Checked.gate_support` derives the gate requirements from the successful [Flow check](../LLVQM/Flow.lean). For a named theory and every satisfying assignment, [FlowSemantics](../proofs/LLVQMProofs/FlowSemantics.lean) proves `Checked.segment_unitary` and `Checked.segment_probability_sum` for every contiguous gate sequence within a block, bounded by measurements, resets or barriers. These use the optimizer’s exact matrix product at the actual Flow width. The second result groups any input basis column by any bit-list readout under a supplied probability map. Checking cannot establish that a satisfying assignment exists. |
| Earlier call-list semantics | [Semantics](../proofs/LLVQMProofs/Semantics.lean) proves `IR.read_unitary` and `IR.probability_sum` for `IR.Program.code`. The coefficient model leaves that list empty. These lemmas alone say nothing about gates in a Flow. `IR.Exact.call_eval_complex` specializes a call to the complex model. |
| `Quantum` and measurement paths | [Dynamic](../proofs/LLVQMProofs/Dynamic.lean) interprets states, measurements, branches, and public outputs in the standard complex model. `Dynamic.normalized` proves that the sum of all path weights is one. Execution tests check that skipped branches consume no measurement samples. |
| `IR/Verified`, passes, and rules | For every successful `Checked.optimize`, [Optimization](../proofs/LLVQMProofs/Optimization.lean) proves both `Dynamic.optimize_preserves_walk` (every execution path) and `Dynamic.optimize_preserves_segments` (the exact operator between observations, resets and barriers, for scalar models satisfying the required coefficient laws). `Dynamic.inverse_product` covers all registered cancellations. `IR.Rule.collectedRz` and `Dynamic.zero_operator` establish the exact sum and zero identities. [Fold](../proofs/LLVQMProofs/Fold.lean) checks the affine period, the complete operator of each replacement and all controls. `Dynamic.fold_segments` and `Dynamic.fold_paths` lift those checks to blocks and paths. `Dynamic.optimize_declared` uses the laws actually supplied by the named model. The standard complex model satisfies all four laws. |
| `QJIT/Proof` and circuit composition | `IR.Rule.circuit_append` and `Dynamic.code_append` establish the semantics of concatenating gate sequences and dynamic instruction sequences. `Family.link` requires a common signature. An executable example checks the path from typed linking to native execution. |

### Gate reordering at `-O3`

The [checker](../Checker.lean) calls the same [`Checked.groupWires`](../LLVQM/Grouping.lean)
that appears in the [proofs](../proofs/LLVQMProofs/Grouping.lean). Each
operation travels with its source index. When a gate joins an earlier
group, the scheduler checks the last group touching every operand.
`Grouping.schedule_preserves` proves that all operations crossed by the
gate are independent of it. Measurements, resets and barriers clear the
index. Each block starts with a fresh index.

`IR.Exact.disjoint_commute` proves that gates with disjoint operands
commute as full matrices. The proof includes controls, targets and the
three controlled operations in a swap. It works over commutative rings
with involution. `Dynamic.groupWires_preserves_segments` preserves the
exact product between fences, including global phase, without a
Hadamard normalization hypothesis.

In the standard complex model, `Dynamic.groupWires_preserves_walk`
preserves the ordered paths, their unnormalized states and classical
results for every starting block and path. `Dynamic.groupWires_preserves_output`
proves equality of `execute` and `outputState` for every input density
matrix, angle assignment and public output word. Heterogeneous equality
identifies the input and output
types whose dimensions depend on the two circuit descriptions.

The theorems `Dynamic.optimizerTrace_preserves_segments`,
`Dynamic.optimizerTrace_preserves_walk` and `Dynamic.optimizerTrace_preserves_output`
cover any finite sequence of successful grouping and `Checked.optimize`
steps. The combined segment theorem assumes that the scalar model
supports every coefficient feature, as in `Dynamic.optimize_preserves_segments`.
These results apply to the exact circuit
at a fixed parameter assignment, independently of the driver's choice
among candidates. The [level tests](../tests/test_levels.py) additionally
check cost selection, trace replay and sampled native execution. The
proofs make no claim of global optimality or bitwise equality after
floating-point lowering.

The [driver tests](../tests/test_optimization.py) compare the decision
report and replay trace with the saved IR, including rejected candidates
and stop-preserving builds. For version 2 the driver uses the checked
gate passes on each block with an immovable fence for every non-gate
operation. It restores the original data operations and control edges,
then rechecks the result. A linked Lean host accepts gate edits only at
matching positions and keeps the actual callback values. The translation
between the two representations, cost policy, diagnostic maps and native
linker are tested implementation code outside the grouping theorem.
The [standalone tests](../tests/test_standalone.py) also compare direct,
split and archive links, module initialization, arbitrary-precision Nat
arguments and repeated suspension with the same measurement stream.

### External formats and optimization tools

| Area | Current implementation and evidence |
| --- | --- |
| Static OpenQASM expansion | [Target tests](../tests/test_targets.py) exercise finite loops, constants, gate definitions, `inv`, `pow`, `ctrl`, `negctrl`, initialization by measurement, and bit copies. Runtime classical arithmetic, timing, calibration, and `switch` are outside the supported subset. |
| Physical ISA checks and IBM gate decomposition | [ISA](../LLVQM/ISA.lean) and [PiSign](../proofs/LLVQMProofs/PiSign.lean) cover physical constraints and angle comparisons. The `Controlled`, `ControlledPhase`, `Toffoli`, and `Period` modules cover gate decompositions and angle periods. The checker reproduced six violations in the 60 instructions of the legacy `qft4-cp.qasm` example. Logical decomposition and physical placement are checked separately. |
| Kingston lowering | `test_kingston_full_matrices` compares each of the 29 gates on permuted wires against QPY, including global phase. `test_kingston_paths` compares both branches at a join. `test_kingston_barrier_scope` checks that only the two synthesized CX operands synchronize. |
| Qiskit | The QPY reader handles nested conditions, reuse of measurement results, and classical stores. Aer produced `000`, `100`, and `111` over 120 shots. The compiler turns DSL conditions involving multiple bits into a sequence of single-bit tests. |
| QPY and OpenQASM phases | `test_qpy_u2_phase`, `test_qasm_u3_integer_phase`, and `test_large_u_matrices` compare full matrices, including global phase, across format conversions. `test_qpy_u3_phase_overflow` checks that all three phase contributions survive export and import when two angles are each 2¹⁰²³ radians. |
| Native gate arithmetic | `test_large_u_phases` checks that qJIT and Lean agree for `U`, `u3`, and `cu` when adding the angles in binary64 would lose a one-radian rotation. `test_u3_phase_overflow` covers two finite angles whose sum would overflow. |
| Binary64 angles | `test_qir_double_round_trip` checks exact decimal and hexadecimal imports. `test_numeric_lowering_is_idempotent` checks repeated lowering through the largest finite and smallest positive binary64 values. The [typed qJIT regression](../tests/Native.lean) compares the native and Lean results for an Rx angle of 2⁸⁰ radians. |
| LLVM | LLVQM imports a subset of QIR with constant resource handles and runs regenerated code through ORC. Tests check that branches and recorded outputs retain the value read before a result address is overwritten. They also check that the importer rejects reads before the first measurement. `test_qir_shared_successors` counts comparisons at a shared return block. `test_qir_reject_changed_successors` checks that verification catches swapped branches and changed gates. The legacy `bell.ll` and `feedback.ll` examples ran successfully. |
| Pass ordering and rule discovery | The Gymnasium environment supports seeded runs. The corpus tools count adjacent instruction pairs and record input hashes and instruction changes for replay. Small seeded runs were tested. A user-supplied rule still needs an operator proof after structural validation. |

## Exact optimization under change of coefficients

[`Dynamic.D`](../proofs/LLVQMProofs/Naturality.lean) reads each block of
`Checked.flow` at its actual index. It stores the logical width, public
registers, parameters and block count. Each row carries the predicate,
successors, output slots, the product since the last fence and the
earlier products paired with their measurement, reset or barrier in
reverse traversal order. Transport changes only matrix entries.

`Dynamic.optimize_using` asks for the selected rules' hypotheses.
`Dynamic.optimize_declared` obtains those hypotheses from a satisfying
assignment of a named theory. `Dynamic.natural` relates two successful
pipelines, possibly with different pass lists, to the original operators.
`Dynamic.finite_natural` treats finite stages separately. It requires
the actual calls in the input and both outputs to lift to the stage.
Faithfulness of the complex embedding reflects equality back to the
stage, then a star-preserving ring homomorphism transports it. This
requires no character on all rational angles in the finite field.

[`PhaseRoutes`](../proofs/LLVQMProofs/PhaseRoutes.lean) evaluates two
optimizer invocations on a checked 4-wire flow in the Lean kernel. Both
remove an X pair from 38 gates, retaining 36 gates, four measurements
and their public order. The first observed operator is −I in ℂ and
F₄₉. The corresponding operator on N wires is ζ₈ᴺ I, including N = 0.

[`Target.Check.rebuild_segments`](../proofs/LLVQMProofs/Pipeline.lean)
factors the algebraic clause of `rebuild_sound` over an arbitrary
commutative ring with involution. `rebuild_finite` uses the actual
`optimized` results of two successful reconstructions. Each checks
the bound source angles before eliminating operations. The device
record retains the original coefficient declaration, optional stage,
complex realization and theorem name. Native gate decomposition uses
the complex model. The file readback checks, typed statement audit
and probability claims below have their own assumptions.

## Kingston proof scope

The [Kingston pass](../LLVQM/Target.lean) binds symbolic angles and decomposes gates into typed instructions before rendering them as IR. On success, the following results hold in Lean's standard complex model.

- [`Kingston.decompose_sound`](../proofs/LLVQMProofs/Kingston/Decompose.lean) proves matrix equality for every successful branch of the executable decomposition, on any register with distinct, in-range operands. [Wire](../proofs/LLVQMProofs/Kingston/Wire.lean) lifts the controlled-gate identities to the full register.
- [`realize_matrix`](../proofs/LLVQMProofs/Kingston/Realize.lean) reads back the emitted gate and barrier instructions and proves equality including global phase. [Angles](../proofs/LLVQMProofs/Kingston/Angles.lean) connects the supplied parameter values and exact π reduction to the input matrix.
- `realize_preserves` includes measurements and resets. [`kingston_preserves_walk`](../proofs/LLVQMProofs/Kingston/Flow.lean) extends that result to all blocks and branch paths, including joins and public readout. It also proves that the qubit count, registers and number of blocks are preserved.

The [axiom audit](../proofs/Audit.lean) checks all four results. The proof ends at the validated output IR. The OpenQASM writers, external hardware scheduling, and floating-point execution remain outside its scope.

## From input to physical program

Each proposed optimization, placement and route is a hint. [The Lean checker](../LLVQM/Target/Check.lean) reconstructs it from the validated input, bindings and profile. [The pipeline theorem](../proofs/LLVQMProofs/Pipeline.lean) `LLVQM.Target.Check.rebuild_sound` relates the successful reconstruction to the logical circuit under its stated model assumptions. [Transport](../proofs/LLVQMProofs/Transport.lean) follows the state embedding through routing, observations and joins. The proof preserves the ordered paths, public bits and weights, including arbitrary logical inputs. Exact matrix checks between observations keep the scalar phase of `u3`.

For [exact phase correction](Phase.md), `Phase.allocation_sound` establishes a free, in-range address and the initialization and restoration conditions. The baseline must exhibit a determinant obstruction to allocate the wire. An optional proposal must exhibit a nonzero debt and pass the determinant test in every segment.
[`Native.corrections_agree`](../proofs/LLVQMProofs/Native.lean) proves that both successful corrections implement the same operator on the initialized subspace, including its scalar, and the auxiliary wire returns to zero. Both the native driver and the Python API rank the checked candidates. The theorem applies to either choice and makes no claim of cost optimality.

The explicitly selected [standalone pipeline](../proofs/LLVQMProofs/Standalone.lean)
binds the residual to the emitted program. `Projective.rebuild_segments`
keeps the exact optimizer statement. `Projective.rebuild_sound` then
composes the checked boundary reduction, exact expansion, placement,
native pulses and device view. Its operator equation uses both the entry
and exit embeddings. Its path relation includes every event on the public
bits. The audit records this theorem as `projectivePipeline` alongside
the default `pipeline`. See the [comparison](Phase.md#four-wire-comparison).

The final path relation in `rebuild_sound` uses `executeProgram` on the
actual emitted blocks. [Emission](../proofs/LLVQMProofs/Emission.lean)
proves agreement with the internal execution on the data after verified
clean-carrier restoration. `packed_data_walk` handles the H2 result
addresses. `program_json` proves equality of the program field in the
kernel JSON value with the encoding of the same program.

The audited declarations cover the optimizer registry, placement, routing, phase correction, concrete native sequences and [device projections](Native.md). The proof ends at the exact representation. A separate [file check](Artifacts.md) reads the actual staged bytes, checks constraints and compares the instruction tree, operands, angles and result order. For IonQ and Kingston files `Forte.File.check_sound` and `Kingston.File.check_sound` also prove what an accepted text contains. `H2.File.check_sound` does so for the LLVM assembly from which an H2 file is made. Rounding records bound individual conversions. Neither a simulator sample nor a file hash establishes an end-to-end bound on numerical error.

## Continuous integration

[GitHub Actions](../.github/workflows/check.yml) runs six jobs on Ubuntu 24.04 with Python 3.12. The native and combined jobs select LLVM 18 and Clang 18. The root build uses Lean 4.36.0 and has no Lake dependencies. The proof project pins mathlib separately. The Python requirement files lock every package, including transitive dependencies, with SHA-256 hashes. CI installs them with `--require-hashes --only-binary=:all:`.

| Job | What must pass |
| --- | --- |
| `core` | Lean build, `lake test` and empty root dependency list |
| `proofs` | Proof build, registered rule checks, kernel replay, axiom audit, statement checks and attempts to evade the audit |
| `python` | Core API, search, debugger, reports, UX thresholds and packaging |
| `interop` | Qiskit, Aer, OpenQASM, placement, phase, routing, Kingston and Forte |
| `native` | LLVM ORC, H2 bitcode, comparison, reduction, typed linking and the [CLI compatibility matrix](NativeCompatibility.md) |
| `all` | The preceding suites, with the audit evasion tests counted among the [integration tests](../tests/test_release.py), and CLI, Python and HTML checks in the extracted candidate. CI also builds and smoke-tests the Linux bundle. |

A separate [native distribution workflow](NativeDistribution.md) builds
development archives and tests both layouts with an empty tool path.
A separate dispatch on the same main revision verifies the approved final
files and installs each stapled product on its matching Mac. Linux and WSL2
must use the same original Actions artifact in both runs. See the
[distribution procedure](../ci/macos/Distribution.md).

[Audit.lean](../proofs/Audit.lean) checks the results listed in [statements.json](../proofs/statements.json).
That file pins the ordered theorem list and a SHA-256 digest of each type. [definitions.json](../proofs/definitions.json)
pins project declarations reachable from those types, recursively following
the types and bodies of definitions and opaque values, structure projections,
inductive types, constructors and recursor rules. Module ownership includes
private names. The audit traverses theorem types and leaves proof terms to
kernel replay. The toolchain and external dependency bodies stay outside
this inventory.

Both encodings include universe levels, implicit arguments and qualified
constants. They omit source positions and binder display names. A mismatch
fails the audit and writes the proposed inventory under `proofs/.lake/`
as `statements.actual.json` or `definitions.actual.json`. Review the changed
declarations before updating either tracked file. The audit record includes
`statementHashes` and `definitionHashes` for independent comparison.

### Which code the audit trusts

Build the root project before running the proof audit. The audit imports
only Lean when parsing its own code. It loads `Checker`, `LLVQM` and
`LLVQMProofs` in a separate environment without running their initializers.
The checker source header must agree with the compiled imports. The record
lists the project modules in `projectModules`, including `LLVQM.Request` and
`LLVQM.Control.Device`. The toolchain and Git dependencies form the trusted
base for kernel replay.

Every name must be unique among the project modules. Shared equation lemmas
are generated once before the proofs that use them. The only names also
allowed in the trusted base are the toolchain lemmas `guard.eq_1` and
`guard.congr_simp`. Their entire declarations must match, including the proofs.
The audit rejects project axioms and unfinished declarations, then follows
the recorded results through their types and proof bodies in both the
imported and replayed kernel environments. Only `propext`, `Classical.choice`
and `Quot.sound` are approved axioms.

- **Origin.** Every `LLVQM` or `LLVQMProofs` module must come from the output
  directory of its own package, and every other module from the toolchain or
  a Git dependency. A project output directory that overlaps a trusted one,
  another local package and a `lakefile.lean` are rejected.
- **Build configuration.** [configuration.json](../proofs/configuration.json)
  pins the lakefile, the lockfile and the toolchain file of the proof project.
  A change is reported like a changed statement, and the record includes
  `configurationHashes`.
- **Compiled code.** A theorem about a definition says nothing if the compiler
  runs another body. The audit rejects `implemented_by`, `extern`, `init`,
  `export` and `csimp` on project declarations, and checks every declaration
  type for equations that could serve as local compiler rules. Proof-only
  modules can contain generated equations for literal aliases. The inventory
  pins both the projection and the unsafe `ctorIdx._impl` body of each
  generated tag reader. For recursive functions the pin of the definition
  also covers the companion that is compiled.

[The audit tests](../tests/test_audit.py) try each of these in a temporary
copy of the build. The checks compare the files on this machine. They do not
detect a modified compiler or a modified dependency build, and they do not
prove that Lean compiles a definition correctly.

The integration tests compare the entire list and all digests, match the theorem named by each candidate to the audit and reject missing evidence, changed wires, angles or branches. They check all-success, partial, failed and unverified runs in separate output directories. Removing a device from the requested set changes the question being checked.

## Verify an extracted candidate

From the source checkout, install the [toolchain](../README.md#compile-for-three-devices)
and the [native test dependencies](../README.md#verify-and-package-the-project).
Set `LLVM_BIN` and, on macOS, `LLVQM_GCC`.

The package command reads the current contents of tracked source files. Stage new sources before creating a candidate. For automatic GitHub archives, [the export list](../ci/source-files.txt) provides the same set of paths without Git metadata. The packaging test checks that the list matches the tracked sources. Archive creation normalizes file order, timestamps, ownership and executable modes and uses gzip level 9. The generated `SOURCE.json` lists the SHA-256 of each input. Build directories, virtual environments, collected observations and separate decision records stay outside the distribution.

In `llvqm.source/1`, the scalar `ir` is the compatibility baseline
(`llvqm.ir/1`). New inventories list all accepted formats in
`supportedIR`, currently `["llvqm.ir/1", "llvqm.ir/2"]`. The v0.1.3
archive supports both formats even though it lacks the list. Checking
and repacking that extracted archive preserves its original inventory.

```sh
python3.12 ci/package.py
archive="$PWD/dist/llvqm-0.1.5.tar.gz"
python3.12 ci/package.py --check "$archive"
dest="$(mktemp -d)"
tar -xzf "$archive" -C "$dest"
cd "$dest/llvqm-0.1.5"
python3.12 -m venv .venv
.venv/bin/python -m pip install -r python/requirements.txt \
  -r python/requirements-h2.txt -r python/requirements-metrics.txt
.venv/bin/python -m pip check
(cd proofs && lake exe cache get)
.venv/bin/python ci/check_candidate.py "$archive" --output "$dest/checks"
```

The last command runs `ci/check.sh all`, builds Bell via the CLI and the ordered `10` case via Python, compares HTML with build JSON and rechecks all six device files. It verifies the extracted sources against the archive before and after the run. Each run writes a fresh directory with the transcript, reports, manifests, files and, on success, `candidate.json`. That record binds the archive and inventory hashes to the version, platform, tools, suite counts, proof declarations, profile hashes, input identifiers, file hashes and readback hashes. Keep the original archive and evidence together.

These are consistency checks against trusted local inputs. They cannot authenticate a publisher. The [host matrix](HostMatrix.md) compares clean builds and requires program execution on each target. The [GNU GCC comparison](GCC.md) measures four automated tasks. The [developer study](UX.md) remains on hold. A new archive hash requires fresh assessment. A successful CI run by itself never establishes a usability win or publishes a release.

## Check a Linux x86_64 bundle

On x86_64 Ubuntu 24.04 install the [build dependencies](../README.md#compile-for-three-devices)
and GNU binutils. Install the [pinned Rust toolchain and library notices](RustLinker.md#build-a-developer-archive)
on the build host. From a clean checkout with a matching source archive, run

```sh
archive="$PWD/dist/llvqm-0.1.5.tar.gz"
commit="$(git rev-parse HEAD)"
out="$(mktemp -d)"
.venv/bin/python ci/linux_bundle.py "$archive" --commit "$commit" --output "$out" --adapters
.venv/bin/python ci/linux_bundle.py "$archive" --commit "$commit" --check "$out/llvqm-0.1.5-linux-x86_64.tar.gz"
```

The [recipe](../ci/linux_bundle.py) compares the source with the checkout,
extracts it into a fresh directory, runs Lake, generates four portable
examples and collects the compiled modules, runtime, launcher, Rust linker, adapters,
[notices](../ci/linux/NOTICE.md) and examples. The release archive contains
`BUNDLE.json` with its source commit, source archive and inventory digests,
recipe path and digest, and a SHA-256 for each payload file. The launcher
avoids writing bytecode caches in a bundle. The archive and its external
checksum are separate from the smoke log and candidate record.

This developer archive and the [macOS developer archive](../ci/macos/README.md)
use the same smoke tests. The build unpacks the bundle into a new location
and runs the symlinked CLI and three portable circuits with no Python, Lean
or Lake on PATH. It checks the driver, default linker and executable SHA-256
in `--capabilities`. The build checks the optional API separately using the
test runner's Python, then uses Lean to regenerate all four examples from
the relocated modules. For installations that also run Lean source without
external tools, see the [standalone and embedded layouts](NativeDistribution.md).
`--adapters` adds Bell JIT execution, an HTML report and readback of the three
device files. It also switches between R3 and Rinf in a running qJIT host
using the relocated modules. CI uses this option. The separate `--check` command compares
the archive, file modes, architecture, inventory and source hashes without
executing the binary. It expands at most 512 MiB and refuses links and
extension records. Verify the whole archive against an independent
release record as well. Native toolchain output can vary between builds.

The original [v0.1.0 download](https://github.com/llvqm/llvqm-project/releases/tag/v0.1.0)
predates the embedded inventory and the new notices. Its exact bytes use
the [retained external record](https://github.com/llvqm/llvqm-project/blob/main/docs/releases/v0.1.0-linux-x86_64-candidate.json)
and a [separate assessment](https://github.com/llvqm/llvqm-project/blob/main/evaluation/README.md#linux-x86_64).
Each changed archive needs a fresh review. The recipe and CI do not publish anything.

## Scope and limitations

- **Legacy coverage.** The checks do not include a one-to-one comparison with every legacy example or regression case. The new test suite runs independently of the old source tree. Long-running optimization experiments and execution on physical hardware remain untested.
- **Code provenance.** Parts of the mathematical kernel, numerical routines, target-specific decompositions, and proofs were adapted from the previous Apache 2.0 release. The DSL, control flow, and runtime have no dependency on the legacy repository.
- **Formal guarantees.** The proofs apply to the definitions in Lean. They cover the text of an IonQ file, of a Kingston file and of the LLVM assembly behind an H2 file. They do not establish end-to-end correctness for external parsers, other file conversions, LLVM, the C runtime, or floating-point computations. The adapters support specific subsets of the external formats, LLVM programs, and Qiskit instructions.
- **Distribution.** [LLVQM releases](https://github.com/llvqm/llvqm-project/releases) supply a source distribution and a supplementary Linux x86_64 bundle. The bundle includes a prebuilt executable and portable examples. Its README describes glibc and the requirements for the optional Python API, Lean source, JIT execution and device adapters. The source distribution requires building the executable.
