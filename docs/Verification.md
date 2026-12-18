# Implementation and verification

All seven stages use the same intermediate representation (IR), from circuit validation through file conversion and qJIT execution. The new release breaks compatibility with the legacy CLI, Lean and Python APIs, and line-oriented `.llq` syntax.

## Implementation stages

The test names below refer to the [circuit tests](../tests/test_flow.py), [backend and target tests](../tests/test_targets.py), and [Lean tests](../Tests.lean). Run the commands from the repository root after following the [setup instructions](../README.md).

| Stage | Implementation | How to check it |
| --- | --- | --- |
| 1. Common IR | [Flow](../LLVQM/Flow.lean) validates data dependencies, qubits, angles, coefficients, branches, and outputs. | Run `ci/check.sh core`. The Python test `test_bad_graph` also checks that the validator rejects invalid wires, cycles, and reads of results defined on only one incoming path. |
| 2. Lean DSL | [Circuit definitions](../LLVQM/DSL.lean), [entry commands](../LLVQM.lean), and [module checks](../Main.lean) | `test_generic_entry`, `test_import_chain`, and `test_bad_source` cover type arguments, dependent types, functions, external imports, entry overrides, and rejection of the legacy syntax. |
| 3. Measurement and typed output | [Simulator](../LLVQM/Simulator.lean), `Readout`, `measureAll`, and `measureWith` | The Lean tests and `test_readout` cover measurement paths, absent values, sample consumption, and branch limits. `test_reordered_terminal_readout` and `test_projected_terminal_readout` recompile exported circuits with reordered, repeated, omitted, and constant bits. |
| 4. Persistence and optimization | [Optimization passes](../LLVQM/Optimize.lean), [rule validation](../LLVQM/IR/Rules.lean), and [DSL generation](../python/llvqm/source.py) | `test_ir_and_dsl`, `test_exact`, `test_fences`, and `test_replay` check round trips, gate cancellation, exact Rz angle addition, and detection of modified traces. |
| 5. Backends | [QIR and ORC](../python/llvqm/qir.py), [C runtime](../native/runtime.c), [OpenQASM and QPY](../python/llvqm/qiskit_io.py), and [target-specific gate decomposition](../LLVQM/Target.lean) | Run `ci/check.sh interop` and `ci/check.sh native`. They cover Bell circuits, nested branches, joins, all 30 gates, measurement order, private bits, repeated outputs, Qiskit Aer, and LLVM assembly. |
| 6. Interfaces | [CLI](../python/cli.py), [typed linking](../LLVQM/QJIT.lean), [Python API](../python/llvqm/core.py), [Gymnasium environment](../python/llvqm/env.py), and [corpus tools](../python/llvqm/corpus.py) | Run `ci/check.sh python` for the core API and replay tests. `test_seeded_env` checks reproducibility. The [linking example](../examples/Linked.lean) exercises typed composition and result decoding. |
| 7. Proofs and integration | [Separate proof project](../proofs/LLVQMProofs.lean), [axiom audit](../proofs/Audit.lean), [test runner](../ci/check.sh), and [source packaging](../ci/package.py) | Run `ci/check.sh all` for the core, proofs, Python, interoperability, and native execution suites. |

## Coverage of legacy features

### Circuit execution and proofs

| Area | Current implementation and evidence |
| --- | --- |
| LLQ and numerical execution | The new DSL and IR support state-vector simulation, measurement, and reset. `Tests.lean` executes all gates. Floating-point error can affect branch selection when a sample is close to a measurement threshold. |
| Coefficient theories and exact matrices | The core definitions in [LLVQM/IR](../LLVQM/IR) and the [proof modules](../proofs/LLVQMProofs) support `IR.read_unitary`, `IR.probability_sum`, and `IR.Exact.call_eval_complex`. Checking the syntax of a theory does not establish that a model satisfies its assumptions. |
| `Quantum` and measurement paths | [Dynamic](../proofs/LLVQMProofs/Dynamic.lean) interprets states, measurements, branches, and public outputs in the standard complex model. `Dynamic.normalized` proves that the sum of all path weights is one. Execution tests check that skipped branches consume no measurement samples. |
| `IR/Verified`, passes, and rules | For every successful `Checked.optimize`, [Optimization](../proofs/LLVQMProofs/Optimization.lean) proves both `Dynamic.optimize_preserves_walk` (every execution path) and `Dynamic.optimize_preserves_segments` (the exact operator between observations, resets and barriers). The audit pairs the registered passes with the [operator lemmas](../proofs/LLVQMProofs/Rules.lean). |
| `QJIT/Proof` and circuit composition | `IR.Rule.circuit_append` and `Dynamic.code_append` establish the semantics of concatenating gate sequences and dynamic instruction sequences. `Family.link` requires a common signature. An executable example checks the path from typed linking to native execution. |

### External formats and optimization tools

| Area | Current implementation and evidence |
| --- | --- |
| Static OpenQASM expansion | [Target tests](../tests/test_targets.py) exercise finite loops, constants, gate definitions, `inv`, `pow`, `ctrl`, `negctrl`, initialization by measurement, and bit copies. Runtime classical arithmetic, timing, calibration, and `switch` are outside the supported subset. |
| Physical ISA checks and IBM gate decomposition | [ISA](../LLVQM/ISA.lean) and [PiSign](../proofs/LLVQMProofs/PiSign.lean) cover physical constraints and angle comparisons. The `Controlled`, `ControlledPhase`, `Toffoli`, and `Period` modules cover gate decompositions and angle periods. The checker reproduced six violations in the 60 instructions of the legacy `qft4-cp.qasm` example. Logical decomposition and physical placement are checked separately. |
| Kingston lowering | `test_kingston_full_matrices` compares each of the 30 gates on permuted wires against QPY, including global phase. `test_kingston_paths` compares both branches at a join. `test_kingston_barrier_scope` checks that only the two synthesized CX operands synchronize. |
| Qiskit | The QPY reader handles nested conditions, reuse of measurement results, and classical stores. Aer produced `000`, `100`, and `111` over 120 shots. The compiler turns DSL conditions involving multiple bits into a sequence of single-bit tests. |
| QPY and OpenQASM phases | `test_qpy_u2_phase`, `test_qasm_u3_integer_phase`, and `test_large_u_matrices` compare full matrices, including global phase, across format conversions. `test_qpy_u3_phase_overflow` checks that all three phase contributions survive export and import when two angles are each 2¹⁰²³ radians. |
| Native gate arithmetic | `test_large_u_phases` checks that qJIT and Lean agree for `U`, `u3`, and `cu` when adding the angles in binary64 would lose a one-radian rotation. `test_u3_phase_overflow` covers two finite angles whose sum would overflow. |
| Binary64 angles | `test_qir_double_round_trip` checks exact decimal and hexadecimal imports. `test_numeric_lowering_is_idempotent` checks repeated lowering through the largest finite and smallest positive binary64 values. The [typed qJIT regression](../tests/Native.lean) compares the native and Lean results for an Rx angle of 2⁸⁰ radians. |
| LLVM | LLVQM imports a subset of QIR with constant resource handles and runs regenerated code through ORC. Tests check that branches and recorded outputs retain the value read before a result address is overwritten. They also check that the importer rejects reads before the first measurement. `test_qir_shared_successors` counts comparisons at a shared return block. `test_qir_reject_changed_successors` checks that verification catches swapped branches and changed gates. The legacy `bell.ll` and `feedback.ll` examples ran successfully. |
| Pass ordering and rule discovery | The Gymnasium environment supports seeded runs. The corpus tools count adjacent instruction pairs and record input hashes and instruction changes for replay. Small seeded runs were tested. A user-supplied rule still needs an operator proof after structural validation. |

## Kingston proof scope

The [Kingston pass](../LLVQM/Target.lean) binds symbolic angles and decomposes gates into typed instructions before rendering them as IR. On success, the following results hold in Lean's standard complex model.

- [`Kingston.decompose_sound`](../proofs/LLVQMProofs/Kingston/Decompose.lean) proves matrix equality for every successful branch of the executable decomposition, on any register with distinct, in-range operands. [Wire](../proofs/LLVQMProofs/Kingston/Wire.lean) lifts the controlled-gate identities to the full register.
- [`realize_matrix`](../proofs/LLVQMProofs/Kingston/Realize.lean) reads back the emitted gate and barrier instructions and proves equality including global phase. [Angles](../proofs/LLVQMProofs/Kingston/Angles.lean) connects the supplied parameter values and exact π reduction to the input matrix.
- `realize_preserves` includes measurements and resets. [`kingston_preserves_walk`](../proofs/LLVQMProofs/Kingston/Flow.lean) extends that result to all blocks and branch paths, including joins and public readout. It also proves that the qubit count, registers and number of blocks are preserved.

The [axiom audit](../proofs/Audit.lean) checks all four results. The proof ends at the validated output IR. The Python OpenQASM writer, external hardware scheduling, and floating-point execution remain outside its scope.

## Continuous integration and local verification

The [GitHub Actions workflow](../.github/workflows/check.yml) runs the core, proofs, Python, interoperability, and native suites on Ubuntu 24.04 with Python 3.12. The native job installs Clang and LLVM 18 and sets `LLVM_BIN=/usr/lib/llvm-18/bin`. [All five jobs passed on main at ff6697d](https://github.com/llvqm/llvqm-project/actions/runs/50236861403).

### Local baseline

The full `ci/check.sh all` run used macOS arm64, Lean 4.36.0, Python 3.12, LLVM 23, Qiskit 2.6.3, and Aer 0.18.4. The root Lake project has no external packages.

A second run used the source archive extracted into a separate directory. Both the LLVQM core and the proofs were rebuilt there. The run reused the Python environment and the external dependency cache in `proofs/.lake/packages`.

| Check | Result |
| --- | --- |
| Lean core build and `lake test` | Passed |
| Proof project build | Passed |
| Axiom dependencies of 22 selected results | Limited to `propext`, `Classical.choice`, and `Quot.sound` |
| Python core | 19 tests passed |
| OpenQASM, Qiskit, and the optimization environment | 24 tests passed |
| QIR and native execution | 18 tests passed |
| Typed linking and qJIT | The large-angle regression passed and the linking example returned `#v[true, true, false]` |

## Scope and limitations

- **Legacy coverage.** The checks do not include a one-to-one comparison with every legacy example or regression case. The new test suite runs independently of the old source tree. Long-running optimization experiments and execution on physical hardware remain untested.
- **Code provenance.** Parts of the mathematical kernel, numerical routines, target-specific decompositions, and proofs were adapted from the previous Apache 2.0 release. The DSL, control flow, and runtime have no dependency on the legacy repository.
- **Formal guarantees.** The proofs apply to the definitions in Lean. They do not establish end-to-end correctness for external parsers, file conversion, LLVM, the C runtime, or floating-point computations. The adapters support specific subsets of the external formats, LLVM programs, and Qiskit instructions.
- **Distribution.** The distribution is a source archive. The separate archive test reused cached dependencies. Linux binary distributions remain untested.
