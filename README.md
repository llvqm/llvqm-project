# LLVQM

LLVQM compiles Lean quantum programs into standalone simulators and
targets three offline device profiles. Use [classical control](docs/ClassicalControl.md)
to branch on measurements, retry a measurement or call Lean functions.
Inspect the constraints, compare placements and replay measurement paths
from the CLI, Python or a self-contained English and Japanese HTML report.

The v0.1.5 [native distribution candidates](docs/NativeDistribution.md) target Ubuntu
24.04 x86_64, WSL2 with the same Ubuntu archive, and macOS 15 or newer
on Intel and Apple Silicon. The installed CLI runs LLC and LLQ source
offline without Python or a separate Lean installation. Optional integrations
have [additional requirements](docs/NativeDistribution.md#hosts-and-prerequisites).
For published versions and their checksums, see
[LLVQM releases](https://github.com/llvqm/llvqm-project/releases).
Version 0.1.4 was skipped. Its tag identifies an unpublished candidate.

In this checkout, `bin/llvqm` runs the [native Lean driver](Driver/Native.lean).
Run `bin/llvqm --capabilities` to inspect the build and commands.
The [compatibility matrix](docs/NativeCompatibility.md) compares the driver
with v0.1.3. The [older Linux bundle](docs/Verification.md#check-a-linux-x86_64-bundle)
has separate Python and runtime requirements.

## Build a standalone executable

With Lean 4.36.0, LLVM (`clang`, `llvm-link`, `opt`) and a system
C toolchain installed, run these commands from the source root.
The source and developer builds use `/usr/bin/openssl` for digests.
On Linux, install the OpenSSL and zlib development headers to build the
helper for fast module checks and compressed ZIP members. The standalone
and embedded distributions include the helper.

```sh
lake build
export PATH="$PWD/bin:$PATH"
llvqm examples/bell.llq
./a.out --samples .25,.25
llvqm examples/bell.llq -o bell
./bell --shots 8
```

The first shot prints `11`. By default, `llvqm` runs
[`qlink`](docs/Guide.md#link-a-standalone-executable). It links QIR with a
local state-vector simulator and produces a native program for the build
host. The program runs without LLVQM, Lean, Python or LLVM installed.

New [developer archives](docs/RustLinker.md#build-a-developer-archive)
include a prebuilt Rust linker for the developer host. Add `--linker=rust`
in a checkout to select it. A checkout uses `--linker=lean` by default.
The native distributions select the bundled Rust helper by default.
The installed helper needs no Cargo.

For version 2 the driver uses `leanc` and the static runtime built by
`lake build`. A [standalone controller](docs/HostLink.md#link-a-version-2-program)
can call Lean functions, loop and resume a shot with its quantum state intact.

```sh
llvqm examples/host-v2.llc -o factor
./factor --inputs '{"n":"25"}'   # 1
./factor --inputs '{"n":"29"}'   # 0
```

Pass multiple sources to compile and link them in one command. In this
example [Bell.llq](examples/qlink/Bell.llq) imports
[Prepare.llq](examples/qlink/Prepare.llq) and selects the circuit with
`#run bell`. LLVQM builds temporary `.oq` files in dependency order and
removes them when linking finishes.

```sh
llvqm examples/qlink/Prepare.llq examples/qlink/Bell.llq -o app
./app --samples .25,.75
```

This prints `11`. A link uses the single `#run` or `#circuit` in its explicit
sources and objects. Imported dependencies contribute no defaults. Use
`--entry` to select a public expression when there are zero or several choices.

Use `llvqm -c` to write one `.oq` per source in the current directory
without linking. It follows Lean imports, so `llvqm -c A.llq B.llq` builds
`B.oq` first if `A.llq` imports `B`. For one input, choose the output path
with `-o FILE.oq`.
To compile and link two modules, use the [preparation](examples/qlink/Prepare.llq)
and [readout](examples/qlink/Read.llq) for the same Bell pair.

```sh
llvqm -c examples/qlink/Prepare.llq examples/qlink/Read.llq
qlink --check-abi Prepare.oq Read.oq
qlink Prepare.oq Read.oq --stage prep --entry outputPair -o pair
./pair --samples .75,.25
```

Each [compiled module](docs/Objects.md) stores its typed definitions, deferred
entries, generated C and an [ABI v1 manifest](docs/ABI.md) in Lean's
`.olean` format. Linking checks the local Lean and SDK profile and imported
files automatically. Use `--check-abi` for a JSON report without linking.
Recompile older objects without manifests from trusted sources.

The same `-c` and `qar` commands also handle LLC and LLQ 2, including Lean
host functions. Try `llvqm -c examples/parity-v2.llc` and then
`llvqm run parity-v2.oq --inputs '{"n":"7"}'`. Use `-S` for portable
control IR. Both versions can link to standalone executables.

Use [`-flto`](docs/LogicalLTO.md) to optimize across coherent stages and
[`-fhost-lto`](docs/HostLTO.md) for LLVM full LTO of the host implementation.
The switches are independent. The same compiled inputs work for all four combinations.

## Create a quantum static library

Use [`qar`](docs/Guide.md#quantum-static-libraries) to package the two
objects from the previous example. The Bell source imports `Prepare`,
so `llvqm` loads only that member of `libpair.aq`.

```sh
qar rcs lib/libpair.aq Prepare.oq Read.oq
qar t lib/libpair.aq
llvqm examples/qlink/Bell.llq -L lib -lpair -o app
./app --samples .25,.75
```

The program prints `11` and runs independently of the library. Add
`--bundle-deps` to `qar rcs` to package transitive `.oq` imports too.

Inspect compiled files without executing them using
[`qnm`, `qobjdump` and `qsize`](docs/Binutils.md). Use `qstrip -o COPY INPUT`
to distribute a copy without its optional debug information.

## Rebuild changed modules with Make

After `lake build`, try the [parallel Make example](examples/qlink/Makefile).

```sh
make -C examples/qlink -j2
examples/qlink/a.out --samples .25,.75
make -C examples/qlink -j2
```

The program prints `11`. The second build reuses both objects and the
executable. [`llvqm -M`](docs/Guide.md#incremental-builds-with-make) reads
the named sources' imports before any objects exist. Use `llvqm -c -MD`
to update a Make dependency file alongside each object.
The [CMake and Ninja examples](docs/BuildSystems.md) build two executables
and demonstrate dependency tracking and quoted `@file` arguments.

## Save a circuit and build it later

Use [`-S`](docs/Guide.md#save-circuits-with--s) to write checked LLVQM IR
without running LLVM. You can mix sources with previously compiled objects.

```sh
llvqm -S Prepare.oq examples/qlink/Bell.llq -o pair.llqir
llvqm verify pair.llqir
llvqm pair.llqir -o pair
./pair --samples .25,.75
```

The first command uses the `Prepare.oq` built above. The last command prints
`11`. To build on another host, copy just `pair.llqir` to a machine with
LLVQM, LLVM and a system C toolchain. The original sources, objects
and external Lean compiler are unnecessary for this step.

## Inspect compilation stages

Use [`-S --stage`](docs/Guide.md#inspect-compilation-stages) to save one
or more stages of the same build. Plain `-S` still writes `.llqir`.

```sh
llvqm -S -O3 --stage checked --stage llqir --stage qir examples/levels.llq
llvqm inspect levels.checked.llqir
llvqm inspect levels.llqir
llvqm -S --stage llvm levels.llqir -o program.ll
clang -O2 program.ll -lm -o program
./program --samples .25
```

The gate count falls from seven to two. `levels.qir` contains the QIR
entry, while `program.ll` includes the simulator and its command-line
driver. The program prints `1`. Use `--stage all` to save all eight
stages, including LLVM bitcode and host assembly.

## Check source while editing

```sh
llvqm -E examples/parity-v2.llc
llvqm -fsyntax-only examples/qlink/Bell.llq examples/qlink/Prepare.llq
llvqm -fsyntax-only -fdiagnostics-format=sarif-stderr examples/first-hit-v2.llq
```

`-E` displays LLVQM syntax expansion before type checking. `-fsyntax-only`
checks imports, definitions and entry types without running a circuit or
host callback. Both modes support LLC and LLQ versions 1 and 2. See
[source inspection and diagnostics](docs/Inspection.md) for the stage
boundaries, color options and SARIF locations.

## Follow a build and keep its intermediates

```sh
llvqm -### -O3 examples/levels.llq -o app
llvqm -v -save-temps -O3 examples/levels.llq -o app
llvqm inspect app.temps/checked.llqir
llvqm inspect app.temps/optimized.llqir
./app --samples .25
```

`-###` previews the commands without compiling. `-v` shows them as
they run. Both write to stderr. [`-save-temps`](docs/Guide.md#follow-the-compiler-driver)
keeps the usual output and saves the intermediate files in a directory
beside it. For example, `app.temps/linked.bc` is the bitcode used to build
`app`.

## Check a circuit for warnings

```sh
llvqm -S -Wall -Wextra examples/warnings.llq
llvqm -Wall -Wextra -Werror examples/bell.llq -o bell
llvqm -S -Werror=unused-measurement examples/warnings.llq
```

The [first example](examples/warnings.llq) deliberately triggers all
seven [circuit warnings](docs/Guide.md#quantum-circuit-warnings).
The Bell circuit passes both groups. The last command fails on an
unused measurement result and leaves the previous output in place.
Diagnostics go to stderr. Plain builds stay quiet.

## Choose a quantum optimization level

`-O0` is the default. Use `-O1` for adjacent inverse cancellation, `-O2`
for additional exact Z rotation fusion, or `-O3` to try grouping independent
gates. `-Og` preserves every checked instruction for debugging. `-Os` and
`-Oz` reduce the static instruction count of the [example circuit](examples/levels.llq)
from 9 to 6 and 4. Use [optimization reports](docs/Guide.md#optimization-reports)
to see why each rewrite was applied or skipped.

```sh
for level in 0 1 2 3 g s z; do
  llvqm inspect examples/levels.llq -O"$level"
done
llvqm -S -O3 examples/levels.llq -o small.llqir
llvqm small.llqir -o small
./small --samples .25
```

The gate counts are 7, 5, 4 and 2. The program prints `1`. See
[optimization levels and replay](docs/Guide.md#quantum-optimization-levels)
for the selection criteria, angle constraints and trace commands.

### Debug an optimized circuit

```sh
llvqm -g -O3 examples/levels.llq -o app
./app --samples .25
llvqm debug app --samples .25 --line 14
```

The debugger finds `app.debug.json` beside the executable. It stops at the
fused Rz and shows both source lines, 13 and 14. Use `-S -g` for an IR file
or `-c -g` to retain positions in reusable objects. See
[source-level debugging](docs/Debugging.md#debug-a-compiled-output) for
linked modules, breakpoints and the limits of local replay.

## Compile for three devices

Use `-march` to select a single device and emit its checked file directly.
With `-mtune` alone the driver keeps the local simulator as its output.

```sh
llvqm -O3 -march=kingston examples/bell.llq -o bell.qasm
llvqm -O3 -march=forte -save-temps examples/bell.llq -o bell.json
llvqm -O3 -march=h2 examples/feedback.llq -o feedback.bc
llvqm -O1 -march=h2 examples/device/feedback.llq -o feedback2.bc
llvqm -O3 -mtune=forte examples/bell.llq -o bell
./bell --samples .25,.75
```

The [LLQ 2 device example](docs/ControlDevices.md) has measurement feedback
and no cycle. See [profile-guided placement](docs/ProfileCost.md) for
collecting branch counts, applying calibration and noise estimates explicitly
and replaying the decision offline.

These builds run offline. Read `bell.json.temps/device.json` for the
logical output mapping and the checked candidate metrics. See
[target selection and tuning](docs/Guide.md#target-selection-and-tuning)
for the cost models, dependencies and limits of the checks.

Use Lean 4.36.0 with Lake and a matching set of LLVM tools. Run the following from the extracted source root or the repository. On Ubuntu 24.04, install `elan`, `build-essential`, `openssl`, `libssl-dev`, `zlib1g-dev`, `clang-18` and `llvm-18` first. On another system, set `LLVM_BIN` to the corresponding tool directory.

```sh
elan toolchain install "$(cat lean-toolchain)"
lake build
export LLVM_BIN=/usr/lib/llvm-18/bin
bin/llvqm --version
bin/llvqm build examples/bell.llq --target all --jit --samples .25,.25 \
  --report bell.html --json > bell.json
bin/llvqm verify-build bell.json
```

The Bell example returns `11` on these draws. Open `bell.html` offline to inspect each candidate, the chosen route, measurements and validation results. Keep `bell.json` next to the run directory named in it. Each invocation uses a fresh directory under `llvqm-build/`.

| Profile | Accepted file | Constraint examples |
| --- | --- | --- |
| IBM Kingston | `kingston.qasm` | Physical OpenQASM 3, directed CZ coupling, restricted feedback |
| IonQ Forte | `forte.json` | Native gates in turns, implicit final readout |
| Quantinuum H2-1 | `h2.bc` | Adaptive QIR 2.0, LLVM and [profile checks](docs/Artifacts.md#h2-bitcode) |

A build keeps each successful file. A violation gives exit 1 even if another device passed. Invalid CLI arguments give 2, and an unverified result with no definite failure gives 3. Only a fully successful run gives 0. The [pinned profiles](profiles/README.md) describe offline checks. No job is submitted, and live calibration, availability and hardware acceptance remain unknown.

For the optional [Python API](docs/Build.md), including Qiskit and
Quantinuum's validator, install Python 3.12 with venv support. The test
suites use this environment too.

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install -r python/requirements.txt \
  -r python/requirements-h2.txt -r python/requirements-metrics.txt
.venv/bin/python -m pip check
PYTHONPATH=python .venv/bin/python
```

The requirement files lock direct and transitive packages with SHA-256
hashes. To change a version, edit the corresponding `.in` file and run
the `pip-compile` command in the generated file's header.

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

[LLC 2 and LLQ 2](docs/ClassicalControl.md#source-and-host-interface) compile
runtime inputs, branches and loops to version 2 IR. Compile the [parity
loop](examples/parity-v2.llc) once and run it twice to print `0` and `1`.
See [pause and resume](docs/ClassicalControl.md#run-and-resume-classical-ir)
for step budgets and live sessions.

```sh
bin/llvqm compile examples/parity-v2.llc -o parity-v2.llcir
bin/llvqm run parity-v2.llcir --inputs '{"n":"6"}'
bin/llvqm run parity-v2.llcir --inputs '{"n":"7"}'
```

Use `bin/llvqm inspect examples/host-v2.llc` to see which [Lean callbacks](docs/ClassicalControl.md#the-host-boundary)
require a Lean runtime. The [measurement loop](examples/first-hit-v2.llq)
retries within one shot. These commands print `0` and then show the same
run paused after one draw, paused just before return and completed.

```sh
bin/llvqm run examples/first-hit-v2.llq --inputs '{"want":true}' --samples .75,.25
printf '3\n8\n1\n' | bin/llvqm run examples/first-hit-v2.llqir --inputs '{"want":true}' --samples .75,.25 --session
```

The [live interpreter](docs/ClassicalControl.md#run-and-resume-a-quantum-shot)
also accepts version 1 circuits. Use `--session` for additional step counts
or Python's `ControlSession` to inspect amplitudes between steps.

[Export a portable controller](docs/ClassicalControl.md#direct-export) with
the loop and measurements intact. QIR needs values for all ports. OpenQASM,
QPY and [CUDA-Q C++](docs/Cudaq.md#version-2-control) can keep a Boolean
port or an explicitly sized natural input.

```sh
bin/llvqm export examples/first-hit-v2.llqir -o retry.qasm
bin/llvqm export examples/first-hit-v2.llqir --inputs '{"want":true}' -o retry.ll
bin/llvqm export examples/first-hit-v2.llqir -o retry.qpy
bin/llvqm export examples/first-hit-v2.llqir --to cudaq -o retry.cpp
bin/llvqm export examples/parity-v2.llcir --input-bits 16 -o parity.qasm
```

The checker requires a safe unsigned 64-bit bound for every exported
natural number. The interpreter keeps arbitrary precision.
See the [control translation proofs](docs/ClassicalControl.md#correctness-of-control-translation)
for the checked range invariant and the guarantees at each backend boundary.

## Build and run your first circuit

The root Lake project has no external package dependencies. These local commands need only the pinned Lean toolchain and Lake. The `.llq` format is a Lean DSL. The circuit examples below start with `llq 1`. See [migration](docs/Guide.md#migration-to-010) for older input and package versions.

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

To [reuse a compiled library](docs/Guide.md#compile-and-reuse-an-object), run
`bin/llvqm compile examples/bell.llq -o build/Bell.oq`. Put `import Bell` after
`llq 1` in another file and pass `-I build`, or select the definition directly
with `bin/llvqm compile build/Bell.oq --entry bell -o bell.llqir`.
LLVQM checks both `.oq` and ordinary Lean `.olean` imports for direct and
transitive dependencies on `Mathlib`.

**Use only trusted Lean source, objects, libraries and entry expressions.** LLVQM executes `.llq` files and `--entry` expressions as Lean code. A `.llqir` file contains only data. The Lean core validates it each time it loads the file.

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

The native CLI reads and writes the supported OpenQASM and QPY subsets
directly. Gymnasium and the independent Aer tests use the optional Python
environment. The commands below use the IR file created in the previous
section.

```sh
bin/llvqm export /tmp/adaptive.llqir -o /tmp/adaptive.ll
bin/llvqm export /tmp/adaptive.llqir -o /tmp/adaptive.qasm
bin/llvqm export /tmp/adaptive.llqir -o /tmp/adaptive.qpy
bin/llvqm run /tmp/adaptive.qpy --samples 0.25,0.75,0.25,0.75
```

qJIT requires `clang`, `llvm-as`, and `lli` from the same LLVM distribution, plus the C library development headers and tools. The native suite runs with LLVM 18 on Ubuntu 24.04 in CI. The backend has also been tested with LLVM 23 on macOS arm64. Set `LLVM_BIN` to the directory containing the LLVM executables if needed.

```sh
bin/llvqm run /tmp/adaptive.ll --samples 0.25,0.75,0.25,0.75 --jit
lake env lean --run examples/Linked.lean
bin/llvqm run examples/first-hit-v2.llqir --inputs '{"want":true}' --jit --samples .75,.25
bin/llvqm qjit examples/parity-v2.llcir --request '{"n":"6"}' --request '{"n":"7"}'
```

[Version 2 qJIT](docs/QJIT.md#version-2-control) accepts portable graphs
with certified 64-bit arithmetic. Add `--jit` to `run --session` to
pause a measurement loop inside LLVM ORC. Lean remains the default for
arbitrary precision inputs and the only executor for host callbacks.

The [typed linking example](examples/Linked.lean) combines two circuits with the same `Signature` and uses a measurement to control a later gate. It prints `#v[true, true, false]`.
Use the [versioned family interface](docs/Guide.md#select-a-circuit-family) to select a size and a typed payload from one trusted `.llq` source.
To switch coefficient models and dependent arguments while the host is running, see [runtime specialization](docs/QJIT.md) and try `bin/llvqm qjit examples/runtime-family.llq --request '{"model":"Rinf"}'`.

## Verify and package the project

With the dependencies above installed, run the full suite or select `core`, `proofs`, `python`, `interop` or `native`. Only the separate project in `proofs/` depends on mathlib. The combined run also tests all three device formats against a fresh Lean proof audit.

For full native coverage, install [CMake 3.21 or later and Ninja](docs/BuildSystems.md),
GNU GCC, an archiver, the [LTO tools](docs/HostLTO.md) and the
[pinned Rust toolchain](native/qlink/rust-toolchain.toml) with Cargo.
The native suite builds and tests the Rust linker. The combined suite
checks the tests discovered in `tests/*.py` against the suites selected
by `ci/check.sh`. On Ubuntu 24.04
with LLVM 18 the additional packages are `cmake ninja-build gcc binutils lld-18`.
On macOS, set `LLVQM_GCC` to the GNU compiler's path for the
[four-task comparison](docs/GCC.md). The macOS `gcc` command may invoke Apple Clang.

```sh
(cd proofs && lake exe cache get)
ci/check.sh all
.venv/bin/python ci/package.py
.venv/bin/python ci/package.py --check
```

The packager reads tracked paths in a Git checkout, `SOURCE.json` in an extracted distribution, and [the source file list](ci/source-files.txt) in a GitHub “Source code” download or `git archive` of this revision. Older exports without that list need a Git checkout or the published source distribution. If you add, move or remove a source, stage the change and refresh the list with `python3.12 ci/package.py --list > ci/source-files.txt` from the checkout.

Packaging produces `dist/llvqm-0.1.5.tar.gz` with the source inventory, pinned profiles, report assets, dependency manifests, examples and tests. [Rebuild and verify the extracted candidate](docs/Verification.md#verify-an-extracted-candidate) before distributing it. Publication requires a separate decision.

Use the [host compatibility matrix](docs/HostMatrix.md) to reproduce clean builds, relink a source-free library and compare standalone execution across both Mac architectures and Linux x86_64. The [GNU GCC comparison](docs/GCC.md) measures four common build tasks and records the standard commands and edits. The separate [developer study](docs/UX.md) remains on hold.

- [Language, IR, CLI and API guide](docs/Guide.md)
- [Per-file verification and rounding](docs/Artifacts.md)
- [Lean proof modules](proofs/LLVQMProofs.lean)
- [CI workflow](.github/workflows/check.yml)

## License

Copyright 2026 LLVQM Project Contributors

[Apache License 2.0](LICENSE) · [NOTICE](NOTICE)
