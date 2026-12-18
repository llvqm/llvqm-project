# LLVQM

LLVQM compiles quantum circuits written in Lean into a finite set of operations and branches. At runtime, measurement results determine which branch to take.

The new `.llq` format is a Lean DSL. Each file starts with `llq 1`. The compiler no longer accepts the line-oriented syntax of legacy LLQ versions 1, 2, and 3.

## Build and run your first circuit

Use Lean 4.36.0 and Lake. The root Lake project has no external package dependencies. [GitHub Actions](.github/workflows/check.yml) runs all five suites on Ubuntu 24.04 with Python 3.12.

Run these commands from the repository root.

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
  gate h a
  gate h b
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
python3.12 -m venv .venv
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

## Verify and package the project

```sh
ci/check.sh core
ci/check.sh python
ci/check.sh interop
ci/check.sh native
(cd proofs && lake exe cache get)
ci/check.sh proofs
python3 ci/package.py /tmp/llvqm-1.0.0.tar.gz
```

Once the dependencies are available, `ci/check.sh all` runs all five suites. Only the separate project in `proofs/` depends on mathlib.

The source archive includes the code, dependency manifests, examples, and tests. After extraction, run `lake build` in the project directory and install the adapters you need.

- [Language, IR, CLI, and API guide](docs/Guide.md)
- [Implementation stages, feature coverage, and verification results](docs/Verification.md)
- [Lean proof modules](proofs/LLVQMProofs.lean)

## License

Copyright 2026 LLVQM Project Contributors

[Apache License 2.0](LICENSE) · [NOTICE](NOTICE)
