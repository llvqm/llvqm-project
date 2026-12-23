# LLVQM

LLVQM 0.1.2 compiles Lean quantum circuits for three offline device profiles. Inspect the constraints, compare placements and replay measurement paths from a CLI, Python, or a self-contained English and Japanese HTML report.

[LLVQM releases](https://github.com/llvqm/llvqm-project/releases) include a source distribution and a supplementary Linux x86_64 bundle. To run the bundle’s portable `.llqir` examples on glibc with Python 3.12, see its README. [Build and verify a new bundle](docs/Verification.md#check-a-linux-x86_64-bundle) from its matching source archive. Keep the hidden `.lake` directory when moving it.

## Compile for three devices

Use Lean 4.36.0 with Lake, Python 3.12 and a matching set of LLVM tools. Run the following from the extracted source root or the repository. On Ubuntu 24.04, install `elan`, `python3.12-venv`, `build-essential`, `clang-18` and `llvm-18` first. On another system, set `LLVM_BIN` to the corresponding tool directory.

```sh
elan toolchain install "$(cat lean-toolchain)"
lake build
python3.12 -m venv .venv
.venv/bin/python -m pip install -r python/requirements.txt \
  -r python/requirements-h2.txt -r python/requirements-metrics.txt
.venv/bin/python -m pip check
export LLVM_BIN=/usr/lib/llvm-18/bin
bin/llvqm --version
bin/llvqm build examples/bell.llq --target all --jit --samples .25,.25 \
  --report bell.html --json > bell.json
bin/llvqm verify-build bell.json
```

The requirement files lock every Python package, including transitive dependencies, with SHA-256 hashes, so pip installs them in hash-checking mode. To change a version, edit the matching `.in` file and regenerate the `.txt` file with the `pip-compile` command in its header.

The Bell example returns `11` on these draws. Open `bell.html` offline to inspect each candidate, the chosen route, measurements and validation results. Keep `bell.json` next to the run directory named in it. Each invocation uses a fresh directory under `llvqm-build/`.

| Profile | Accepted file | Constraint examples |
| --- | --- | --- |
| IBM Kingston | `kingston.qasm` | Physical OpenQASM 3, directed CZ coupling, restricted feedback |
| IonQ Forte | `forte.json` | Native gates in turns, implicit final readout |
| Quantinuum H2-1 | `h2.bc` | Adaptive QIR 2.0, LLVM and Quantinuum checks |

A build keeps each successful file. A violation gives exit 1 even if another device passed. Invalid CLI arguments give 2, and an unverified result with no definite failure gives 3. Only a fully successful run gives 0. The [pinned profiles](profiles/README.md) describe offline checks. No job is submitted, and live calibration, availability and hardware acceptance remain unknown.

For the [Python API](docs/Build.md), run `PYTHONPATH=python .venv/bin/python` from the same directory.

```python
import llvqm

result = llvqm.build("examples/order.llq", targets="all", samples=[.25, .25],
                     jit=True, report="order.html")
assert result["status"] == 0
assert result["execution"]["original"]["bits"] == [True, False]
assert llvqm.recheck_build(result)["rechecked"] == 3
```

Use [the debugger](docs/Debugging.md) to stop before a measurement, step back, compare the first differing event or shrink a reproducer. The [report walkthrough](docs/Reports.md) follows three different paths through one circuit. See [costs and search](docs/Metrics.md) for the worst-path two-qubit objective and [verification](docs/Verification.md) for proof and numerical boundaries.

## Run classical control on its own

[LLC 1](docs/Guide.md#llc-1-classical-control) is the classical subset of LLQ 1.
Evaluate the same Lean circuit from a `.llc` file or with `#eval LLVQM.runClassical`.
After `lake build`, try the [XOR example](examples/parity.llc) and a
[conditional with a custom result type](examples/select.llc).

```sh
bin/llvqm run examples/parity.llc
bin/llvqm run examples/select.llc
bin/llvqm compile examples/parity.llc -o parity.llcir
bin/llvqm verify parity.llcir
```

Both examples print `1`. The `.llcir` file records the evaluated output in LLQIR 1
format. Change the inputs in `#run` and evaluate the source again to get a new result.

## Build and run your first circuit

The root Lake project has no external package dependencies. With Python 3.12 on the path, these local commands work without the device adapters. The `.llq` format is a Lean DSL. Each file starts with `llq 1`. See [migration](docs/Guide.md#migration-to-010) for older input and package versions.

```sh
lake build
lake test
bin/llvqm run examples/choose.llq --samples 0.75,0.25
bin/llvqm run examples/choose.llq --entry 'choose id' --samples 0.75
bin/llvqm run examples/adaptive.llq --samples 0.25,0.75,0.25,0.75 --json
```

The first two runs print `11` and `00`, respectively. The third returns JSON with `bits` equal to `[true,true,true]` and `draws` equal to `4`. You can also start the CLI with `lake exe llvqm`.

The [first example](examples/choose.llq) uses a Lean function to decide whether to measure a second qubit.

```lean
llq 1

def choose (f : Bool → Bool) : Circuit (Option Bool) := do
  let a ← qubit
  let b ← qubit
  gate .h a
  gate .h b
  let first ← measure a
  if f first then
    return some (← measure b)
  else
    return none

#run choose (!·)
```

The compiler evaluates `f` for each possible outcome of the first measurement. At runtime, the circuit takes the corresponding precompiled branch. Only measurements on that path consume samples.

| Return value | Output bits | Meaning |
| --- | --- | --- |
| `none` | `00` | The circuit skipped the second measurement. |
| `some false` | `10` | The second measurement returned 0. |
| `some true` | `11` | The second measurement returned 1. |

## Pass Lean types, values, and functions

The [dependent type example](examples/dependent.llq) takes a type `α`, a natural number `n`, a `Vector α n`, an index of type `Fin n`, and a function. A custom `Readout Flag` instance encodes the result.

```sh
bin/llvqm verify examples/dependent.llq
bin/llvqm run examples/dependent.llq --samples 0.25
bin/llvqm run examples/dependent.llq --entry 'select Bool 2 #v[true,false] 0 Bool.and' --samples 0.25
```

To use a compiled Lean module, put `import MyLibrary` after the first line and pass `-I path/to/lib/lean` to the CLI. Before compilation, LLVQM checks for direct and transitive dependencies on `Mathlib`.

**Use only trusted Lean source and entry expressions.** LLVQM executes `.llq` files and `--entry` expressions as Lean code. A `.llqir` file contains only data. The Lean core validates it each time it loads the file.

## Save, optimize, and replay a circuit

```sh
bin/llvqm compile examples/adaptive.llq -o /tmp/adaptive.llqir
bin/llvqm inspect /tmp/adaptive.llqir
bin/llvqm export /tmp/adaptive.llqir -o /tmp/specialized.llq
bin/llvqm opt examples/rotations.llq --trace /tmp/steps.json -o /tmp/optimized.llqir
bin/llvqm replay examples/rotations.llq --trace /tmp/steps.json -o /tmp/replayed.llqir
cmp /tmp/optimized.llqir /tmp/replayed.llqir
bin/llvqm run /tmp/replayed.llqir --bind theta=pi --samples 0.75
```

The exported `.llq` file contains a specialized circuit that returns a `Vector Bool n` in public output order. The export omits the original functions, custom type definitions, and comments.

The standalone intermediate representation (IR) in `.llqir` stores the qubit count, instructions, coefficient assumptions, symbolic angles, measurement IDs, branches, joins, and public registers. You can run and optimize it without the original Lean modules.

## Convert circuits and run native code

Install the Python adapters to import OpenQASM, work with QPY and Gymnasium, and run the Aer tests. The launcher automatically uses the project's `.venv`. Set `LLVQM_PYTHON` to select a different interpreter.

The commands below use the IR file created in the previous section.

```sh
test -d .venv || python3.12 -m venv .venv
.venv/bin/python -m pip install -r python/requirements.txt
bin/llvqm export /tmp/adaptive.llqir -o /tmp/adaptive.ll
bin/llvqm export /tmp/adaptive.llqir -o /tmp/adaptive.qasm
bin/llvqm export /tmp/adaptive.llqir -o /tmp/adaptive.qpy
bin/llvqm run /tmp/adaptive.qpy --samples 0.25,0.75,0.25,0.75
```

qJIT requires `clang`, `llvm-as`, and `lli` from the same LLVM distribution, plus the C library development headers and tools. The native suite runs with LLVM 18 on Ubuntu 24.04 in CI. The backend has also been tested with LLVM 23 on macOS arm64. Set `LLVM_BIN` to the directory containing the LLVM executables if needed.

```sh
bin/llvqm run /tmp/adaptive.ll --samples 0.25,0.75,0.25,0.75 --jit
lake env lean --run examples/Linked.lean
```

The [typed linking example](examples/Linked.lean) combines two circuits with the same `Signature` and uses a measurement to control a later gate. It prints `#v[true, true, false]`.
Use the [versioned family interface](docs/Guide.md#select-a-circuit-family) to select a size and a typed payload from one trusted `.llq` source.
To switch coefficient models and dependent arguments while the host is running, see [runtime specialization](docs/QJIT.md) and try `bin/llvqm qjit examples/runtime-family.llq --request '{"model":"Rinf"}'`.

## Verify and package the project

With the dependencies above installed, run the full suite or select `core`, `proofs`, `python`, `interop` or `native`. Only the separate project in `proofs/` depends on mathlib. The combined run also tests all three device formats against a fresh Lean proof audit.

```sh
(cd proofs && lake exe cache get)
ci/check.sh all
.venv/bin/python ci/package.py
.venv/bin/python ci/package.py --check
```

The packager reads tracked paths in a Git checkout, `SOURCE.json` in an extracted distribution, and [the source file list](ci/source-files.txt) in a GitHub “Source code” download or `git archive` of this revision. Older exports without that list need a Git checkout or the published source distribution. If you add, move or remove a source, stage the change and refresh the list with `python3.12 ci/package.py --list > ci/source-files.txt` from the checkout.

Packaging produces `dist/llvqm-0.1.2.tar.gz` with the source inventory, pinned profiles, report assets, dependency manifests, examples and tests. [Rebuild and verify the extracted candidate](docs/Verification.md#verify-an-extracted-candidate) before distributing it. The [developer comparison](docs/UX.md) is on hold pending a replacement method. Publication requires a separate decision.

- [Language, IR, CLI and API guide](docs/Guide.md)
- [Per-file verification and rounding](docs/Artifacts.md)
- [Lean proof modules](proofs/LLVQMProofs.lean)
- [CI workflow](.github/workflows/check.yml)

## License

Copyright 2026 LLVQM Project Contributors

[Apache License 2.0](LICENSE) · [NOTICE](NOTICE)
