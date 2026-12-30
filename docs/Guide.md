# LLQ 1 and LLVQM user guide

## Migration to 0.1.0

Check `bin/llvqm --version` after `lake build` and `llvqm.__version__` in Python. The previous development tree displayed `1.0.0`. Install the source candidate in a fresh directory, recreate its Python environment, and point `PYTHONPATH` at that directory's `python/`. Clear an old `LLVQM_ROOT` or `LLVQM_PYTHON` override. Compile and verify again for a release decision. Keep older manifests with their own binaries and output files.

- The standalone IR still uses `llvqm.ir/1`. Validate existing data with `bin/llvqm verify input.llqir`. A legacy line-oriented LLQ program must be rewritten as a Lean DSL file with `llq 1` and an entry point. See [the first example](../examples/choose.llq).
- Keep `verify` for source or data validation and `check-isa` for a supplied physical circuit. `export --target ibm-kingston-composer-v1` remains the logical Composer route. For physical placement, constraints and per-file checks, use `build --target kingston`, `forte`, `h2` or `all`.
- Preserve the existing `u3` scalar phase in imported or hand-written gates. See [phase corrections](Phase.md). Bind all free parameters before a device build. The compiler can use one initially zero auxiliary wire for exact phase correction. If both strategies are available, `--objective` ranks them by cost and ties favor fewer wires. Use `--budget 1` to keep the baseline that allocates a wire only for a determinant obstruction.
- For older Lean or Python integrations, migrate to the [typed linking example](../examples/Linked.lean) or the [public build API](Build.md). A successful simulator run alone gives no verdict on physical files.

## LLC 1 classical control

Use LLC 1 to test control logic before connecting it to quantum measurements.
An LLC program uses the LLQ version with the same number. In the
[XOR example](../examples/parity.llc), changing only the header to `llq 1`
makes the file an LLQ 1 program with the same public bits.

```lean
llc 1

def parity (a b : Bool) : Circuit Bool := do
  return a ^^ b

#run parity true false
```

After `lake build`, run these commands from the project root.

```sh
bin/llvqm run examples/parity.llc
bin/llvqm run examples/parity.llc --json
bin/llvqm verify examples/parity.llc
bin/llvqm compile examples/parity.llc -o parity.llcir
bin/llvqm verify parity.llcir
bin/llvqm verify parity.llcir --from llqir
```

The first run prints `1`. JSON output contains `{"bits":[true]}`.
Use `--from llc` to read source from standard input. A file has one
`#run` expression of type `Circuit α` with a [readout](#define-a-readout).
Use `#run (pure true : Circuit Bool)` to return a constant. Supply inputs in
the expression itself. LLC 1 does not take `--entry`, angle bindings, samples
or shot counts. A live session steps through the single return of the
evaluated result. The Lean computation finishes before that session starts.

### Evaluate in Lean

In a `.lean` file, import `LLVQM` and reuse the definition directly.

```lean
import LLVQM

def parity (a b : Bool) : Circuit Bool := do
  return a ^^ b

#eval LLVQM.runClassical (parity true false)  -- Except.ok true
#eval LLVQM.runClassical (parity true true)   -- Except.ok false
```

The `LLVQM.runClassical` term checks the argument and its dependencies before
evaluation. It returns a typed `Result α`, propagating `Circuit.fail`.
The [selection example](../examples/select.llc) takes the Boolean argument
that [dependent.llq](../examples/dependent.llq) obtains by measuring a qubit.
With the example's index and rule, `false` returns `Flag.on` (bit 1) and
`true` returns `Flag.off` (bit 0).

### Source checks

The `.llc` frontend checks the whole file, including unused declarations,
unselected branches, referenced instances and declarations after `#run`.
It follows dependencies into imported helpers. User definitions named
`ctorIdx` undergo the same checks as other definitions. LLC 2 and LLQ 2
host calls also follow possible local compiler replacements in imported
code using the [qJIT rule](QJIT.md). An unrelated quantum
definition in an imported module is fine. Quantum allocation, gates
(including zero-wire `gphase`), measurement, reset, barriers and direct
quantum circuit constructors are forbidden. The selected entry is held
until all checks succeed. An error leaves the output file untouched.

Use definitions, abbreviations, inductive types, structures, instances,
theorems, namespaces, sections, variables, `open` and `deriving`.
Other top-level commands, including `#eval` and `#circuit`, are rejected
in `.llc` files. Keep interactive evaluation in a `.lean` file.
Only use trusted Lean code and imports. The checks concern the circuit DSL
and do not sandbox elaboration or module initialization.

### LLCIR 1

A `.llcir` file stores the result for one set of inputs. To change the result,
edit the source and evaluate it again. The data is a strict subset of
[LLQIR 1](#standalone-ir). Existing LLQIR readers can read the same JSON.
`LLVQM.LLC.readIR` additionally checks the classical restrictions.

| Field | LLCIR 1 requirement |
| --- | --- |
| `format` | `llvqm.ir/1` |
| `qubits`, `params`, `coefficients` | Zero qubits, no parameters, default LLQIR coefficients |
| `blocks` | One return block with empty `ops`, `test = -1` and both targets zero |
| `output` | Constants only, with `-1` for false and `-2` for true |
| `registers` | LLQIR register order and widths, default name `out` |

The example returns `[-2]`. With both arguments true it returns `[-1]`.
`Unit` has width zero and returns `[]`. Use the original `Readout α` to
recover a custom type. IR validation alone cannot certify unused declarations
in the source. Use `verify` for `.llcir` and `run` for `.llc`.

## LLC 2 and LLQ 2 control

Use [`control def`](ClassicalControl.md#source-and-host-interface) for runtime
branches and loops. Compile [parity](../examples/parity-v2.llc) with
`bin/llvqm compile examples/parity-v2.llc -o parity.llcir`. Inspect a
[host call](ClassicalControl.md#the-host-boundary) with
`bin/llvqm inspect examples/host-v2.llc`. Use `run` for a live Lean
session or [link the program](HostLink.md#link-a-version-2-program)
to run it on its own. For a program with host calls, `run` loads the
SDK's compiled stepper in the Lean process that owns the callbacks.
Older SDKs without the shared library use the interpreter for every
step. Link an executable for repeated runs without source elaboration.

The CLI can also [verify LLQIR 2 and LLCIR 2 data](ClassicalControl.md#verify-version-2-data)
with typed inputs, block parameters and loops. [Execute classical IR 2](ClassicalControl.md#run-and-resume-classical-ir)
with `run`, `--inputs` and optionally `--max-steps` or `--session`.
[Quantum shots](ClassicalControl.md#run-and-resume-a-quantum-shot) keep the
state vector across branches, retries and pauses. The following two commands
run a version 2 retry and pause a version 1 circuit after its first measurement.

```sh
bin/llvqm run examples/first-hit-v2.llq --inputs '{"want":true}' --seed 0 --shots 6 --counts
printf '4\n100\n' | bin/llvqm run examples/adaptive.llq --samples .25,.75,.25,.75 --session
```

Both versions default to Lean for sessions. For version 2, add `--jit`
to run a [portable controller on LLVM ORC](QJIT.md#version-2-control).
The version 1 source compiler specializes static branches before execution.
Use version 2 for unbounded runtime loops. [Device builds](ControlDevices.md)
accept the supported acyclic subset of LLQ 2 with closed inputs.

Use [direct export](ClassicalControl.md#direct-export) for control programs
in OpenQASM 3, QIR 2, QPY or [CUDA-Q C++](Cudaq.md#version-2-control). For example, `bin/llvqm export examples/feedback-v2.llq --inputs '{"rounds":"3"}' -o feedback.ll`
retains the measurement and the conditional X in the loop. Use `--input-bits 16`
to leave a 16-bit natural input open for OpenQASM, QPY or CUDA-Q. A rejected operation
identifies the source IR block and instruction.

## Check source before execution

Use `bin/llvqm -E examples/bell.llq` to inspect entry expansion. Use
`bin/llvqm -fsyntax-only examples/host-v2.llc` to check control and host
signatures without supplying inputs. See [source inspection](Inspection.md)
for multi-file checking, source ranges and SARIF output.

## From build to diagnosis

With the [full dependencies](../README.md#compile-for-three-devices), use the same draws to compare the original and optimized circuit with LLVM. These commands also exercise a feedback circuit that H2 accepts.

```sh
bin/llvqm build examples/adaptive.llq --target h2 --samples .25,.75,.25,.75 \
  --jit --report adaptive.html --json > adaptive.json
bin/llvqm verify-build adaptive.json
bin/llvqm debug examples/adaptive.llq --samples .25,.75,.25,.75 --break measure --occurrence 3
bin/llvqm debug examples/adaptive.llq --samples .25,.75,.25,.75 --diff --jit
bin/llvqm report adaptive.json --path-samples .25,.25,.25 -o paths.html
```

Select a measurement in [the HTML report](Reports.md) to see the mapped source and draw. To compare all devices, replace `--target h2` with `--target all`. Expect exit 1 for this example. The H2 file remains available even when Kingston and Forte reject features. Keep the original exit code in CI.

Use [build and recheck](Build.md) for status handling and Python, [constraint profiles](../profiles/README.md) for the supported subsets, [metrics](Metrics.md) for candidate selection and [debugging](Debugging.md) for replay, stepping, comparison and reduction.

## How compilation works

LLVQM replaces the first line, `llq 1`, with `import LLVQM` and passes the remaining lines to Lean unchanged. Lean looks for modules in the project's `.lake/build/lib/lean` directory, directories supplied with `-I`, and `LEAN_PATH`. LLVQM also searches `-I` directories for `.oq` objects. It follows dependencies through both `.olean` and `.oq` files and reports the import chain if it reaches `Mathlib`.

**Use trusted sources, objects and entry expressions.** The dependency check does not sandbox Lean commands.

### Link a standalone executable

After `lake build`, put the project's `bin` directory on your path. The
default action of `llvqm` is also available as `qlink` and `llvqm qlink`.
Version 2 links the static runtime with `leanc`. It accepts source, object
and library inputs, including Lean callbacks, or one checked data file.
See [native host linking](HostLink.md#link-a-version-2-program) for the
session protocol and the macOS options `-arch`, `-mmacosx-version-min` and
`--lean-sdk`. A source build can also select the
[experimental Rust linker](RustLinker.md#use-the-rust-linker) with
`--linker=rust` for either version, including host LTO and macOS
cross-CPU links. The examples below use version 1.

For version 1 use a matching set of `clang`, `llvm-link` and `opt`, plus the system C
headers and linker. Set `LLVM_BIN` to their LLVM directory if necessary.

```sh
export PATH="$PWD/bin:$PATH"
llvqm examples/bell.llq
./a.out --samples .25,.25
llvqm -o bell examples/bell.llq
./bell --shots 10 --seed 42
llvqm examples/rotations.llq --bind theta=pi -o rotate
./rotate --samples .75
```

The output path defaults to `a.out` in the current directory. A source
file or object supplies the final `#run` or `#circuit`. Use `--entry` to override it.
Bind all symbolic parameters at link time. LLVQM checks the circuit,
generates QIR, checks its control flow and outputs, links LLVM bitcode with
the simulator and verifies the linked module before producing the executable.
The executable needs only the build platform's system libraries. Ship it
without any source, objects, LLVQM, Python, Lean or LLVM tools.

Each invocation starts with one shot and prints the public bits in register
order. Use `--shots N` for one line per shot. A fixed `--seed N` repeats
the sequence for a given executable. Version 1 executables now use one
SplitMix64 stream per invocation. Earlier releases used the platform's C
random number generator and can give different results for the same seed.
To replay a measurement path across
backends, use `--samples X,Y,...` with values in [0,1) for a single shot
without a seed. The Bell and rotation examples above give `11` and `1`
on their supplied samples. Use `--json` for the `bits`, `measurements`
and `draws` of each shot. Simulation defaults to at most 20 qubits.
Set `--max-qubits` at link time to change this limit up to 24.

#### Compile and link several sources

Give `llvqm` two or more source files to build an executable in one step.
The [Bell circuit](../examples/qlink/Bell.llq) imports the
[preparation module](../examples/qlink/Prepare.llq). Either argument order
works because the compiler reads the Lean imports before building the
temporary objects.

```sh
llvqm examples/qlink/Prepare.llq examples/qlink/Bell.llq -o app
./app --samples .25,.75
```

The program prints `11`. Each input is compiled once into its own temporary
`.oq`. The linker imports those objects together. Existing `.oq` files are
left untouched, and temporary files are removed on success or failure.
Omit `-o app` to produce `a.out`. Use [`-c`](#compile-and-reuse-an-object)
to keep the objects for a separate link step.

Use `import` in each source that refers to another source's declarations.
By default, the module name is the filename without `.llq`. Pass `--root DIR`
to derive hierarchical names from the input paths relative to `DIR`.
For example, `--root src` maps `src/Lib/Gates.llq` to `Lib.Gates`.
Module names must be unique. Cyclic imports are rejected.

One `#run` or `#circuit` across the explicit sources and objects selects the
entry in its original Lean scope, including any configuration. Defaults in
modules reached only via imports stay out of the count. With zero or multiple selections,
specify `--entry`. The explicit expression is elaborated after importing all
the modules, so qualify names declared inside namespaces. For example,
both sources below are libraries.

```sh
llvqm examples/qlink/Prepare.llq examples/qlink/Read.llq \
  --entry 'readPair prepare' -o pair
```

#### Link several objects

Compile the [preparation](../examples/qlink/Prepare.llq) and
[readout](../examples/qlink/Read.llq) as independent Lean modules. Both
libraries omit `#run`, so these examples supply the entry explicitly.

```sh
llvqm -c examples/qlink/Prepare.llq examples/qlink/Read.llq
qlink Prepare.oq Read.oq --stage prep --entry outputPair -o pair
./pair --samples .25,.75
llvqm Prepare.oq Read.oq --entry 'readPair prepare' -o typed
./typed --samples .25,.75
```

Both programs print `11`. The first emits a separate QIR module per
`--stage` and one for the final entry. In each shot, stages run in the
order given on the same numbered wires, starting in the all-zero state.
Each stage must use the same qubit count as the entry and have one block,
zero output bits, and no measurements or resets. The final entry can use
measurements, resets and feedback. The second program composes the two
definitions in Lean, then emits QIR for the specialized expression.

The linker supports coherent prefixes for both versions. For LLQ 2
each prefix must end in `return []` and contain only gates and barriers
in a single block without runtime ports. The main entry can retry.
Use [`-flto`](LogicalLTO.md) to optimize across compatible parts and
[`-fhost-lto`](HostLTO.md) to request LLVM full LTO of native code.
The two switches are independent and off by default.

Object arguments make definitions available to Lean. Their order alone
does not schedule any gates. You may pass `.llq` files alongside the
objects. For example, a file containing `llq 1` and `#run readPair prepare`
on separate lines can replace `--entry 'readPair prepare'` above.
Use `-I DIR` for additional imports and `--root DIR` for hierarchical
object names. Each explicit module name must be unique. See the
[object naming rules](#compile-and-reuse-an-object) below.

### Quantum static libraries

Run these commands from the project root with `bin` on your `PATH`.

```sh
llvqm -c examples/qlink/Prepare.llq examples/qlink/Read.llq
qar rcs lib/libpair.aq Prepare.oq Read.oq
qar t lib/libpair.aq
llvqm examples/qlink/Bell.llq -L lib -lpair -o app
./app --samples .25,.75
```

`qar rcs` creates an archive or replaces the named modules in an existing
one, preserving its other members. `qar t` lists their logical paths.
`llvqm qar` accepts the same commands. Use the same `--root` as when
compiling nested modules. For example, `qar rcs --root obj libgates.aq
obj/A/Gates.oq obj/B/Gates.oq` keeps `A.Gates` and `B.Gates` distinct.

`-lpair` looks for `libpair.aq` in the directories given by `-L`, taking
the first match. Without `-L`, the search uses the current directory.
Both options can be repeated and accept joined or separate arguments.
The command above prints `11`. The [Bell source](../examples/qlink/Bell.llq)
imports `Prepare`, so `Read` stays unloaded. Add `import Read` to use
`readPair`. An entry expression can use only definitions in scope.

The compiler follows Lean imports transitively across libraries, loose
objects and Lean modules. Explicit input modules take precedence. A
library member that competes with an `-I` object or a Lean `.olean` makes
the import ambiguous. If several libraries provide a requested module,
their link identities must agree. LLVQM accepts copies that differ only
in optional debug information, prefers an available debug map and reports
conflicting members with the import chain, archive paths and SHA-256
digests. Unused members do not enter the ABI check.

The same flags work with `-c`, `-S`, `--check-abi` and `qlink`. Here
`Bell.oq` records the digest of the selected `Prepare.oq`.

```sh
llvqm -c -MD examples/qlink/Bell.llq -Llib -lpair
qlink --check-abi Bell.oq -Llib -lpair
qlink Bell.oq -Llib -lpair --entry bell -o app
```

By default `qar` needs only the objects you name. To distribute `Bell`
by itself, supply its compiled imports to `qar` using `--bundle-deps`.
It searches `-I` directories and the object root (each object's parent
by default). It checks the whole graph and bundles the reachable `.oq`
files. External `.olean` modules still need to be available separately.

```sh
printf 'llq 1\nimport Bell\n#run bell\n' > Main.llq
qar rcs lib/libbell.aq Bell.oq
llvqm Main.llq -Llib -lbell -lpair -o split
qar rcs --bundle-deps lib/liball.aq Bell.oq
llvqm Main.llq -Llib -lall -o bundled
```

The last command needs only `Main.llq` and `liball.aq` from this project.
Keep a compatible Lean and LLVQM SDK and use only trusted libraries.
See the [archive format and ABI checks](ABI.md#static-library-format).

### Incremental builds with Make

See [CMake, Ninja and response files](BuildSystems.md) for equivalent
parallel builds and `@file` syntax shared by the compiler and tools.

Run `make -C examples/qlink -j2` from the project root to try the
[example Makefile](../examples/qlink/Makefile). Make handles timestamps
and schedules the work. LLVQM compiles every input it receives.

For a clean build, give **all project sources** to `-M`. In
`examples/qlink`, run `llvqm -M Bell.llq Prepare.llq` to get these rules.

```makefile
Prepare.oq: Prepare.llq
Bell.oq: Bell.llq Prepare.oq
```

The scan parses Lean import headers without evaluating the source or
requiring existing objects for the named modules. It ignores unrelated
`.llq` files, including siblings of each source. To resolve an omitted
module, add its source to the command, supply its compiled `.oq` or
`.olean` with `-I DIR`, or use `-L DIR -lNAME`. Explicit sources take precedence over stale objects.
Use `--root src` to map `src/Lib/Gates.llq` to `Lib/Gates.oq`. When building
that object, use `-c --root . -o Lib/Gates.oq` and add `-I .` to consumers.

Dependency rules name every archive that provided a selected member,
including all copies of a shared module. For example, `llvqm -M Bell.llq
-Llib -lpair` prints `Bell.oq: Bell.llq lib/libpair.aq`. Make tracks the
whole archive, so updating even an unused member can trigger a rebuild.

For separate compilation, `llvqm -c -MD -I . Bell.llq` writes both `Bell.oq`
and `Bell.d`. The latter records the files actually resolved during the
build, including transitive imports and split Lean module files. Use
`-include $(OBJECTS:.oq=.d)` to load the depfiles. Regenerate the initial
`-M` rules when the source list or imports change so the first parallel
build knows which objects to make first.

| Option | Behavior |
| --- | --- |
| `-M` | Write one rule per named source, in dependency order. Write to stdout by default or to `-MF FILE` or `-o FILE`. |
| `-MD` | Build normally. Replace the output suffix with `.d` for each object, IR file or executable. With multiple `-S` stages, append `.d` to each full filename. A single input linked without `-o` uses the input basename for its `.d` file and targets `a.out`. |
| `-MM`, `-MMD` | Like `-M` and `-MD`, respectively, omitting Lean `.olean` files outside explicit `-I` directories. |
| `-MF FILE` | Combine the invocation's rules in one file. Use `-MF -` to write to stdout. |
| `-MT TARGET`, `-MQ TARGET` | Override the left side of a single rule. Repeat to set several targets. `-MT` accepts Make syntax verbatim and `-MQ` quotes a literal name. |
| `-MP` | Add empty rules for secondary prerequisites so that removing an import and its file together does not leave Make with a missing rule. |

Use `--` before an input whose name starts with a dash. All remaining
arguments are filenames. The driver quotes default filenames for Make
and replaces depfiles only after successful generation. Use filenames
without `=`, `;` or `|` when generating Make rules. The driver rejects
these characters in literal names because Make can interpret them as
part of the rule syntax. Temporary objects used by `-S` or a direct
link appear as their original sources. For instance,
`llvqm -MD Bell.llq Prepare.llq -o app` writes
`app: Bell.llq Prepare.llq` to `app.d`.

The Lean standard library and bundled LLVQM SDK are implicit in every
build and omitted from the rules. Rebuild the objects after changing the
toolchain, SDK, search paths or compiler options. The existing ABI check
still runs when LLVQM consumes objects.

### Save circuits with `-S`

Use `llvqm -S` to save checked programs in the portable `llvqm.ir/1` or
`llvqm.ir/2` format. Any selected version 2 host call prevents portable output.
The driver processes Lean imports and checks object ABI compatibility before
evaluating each entry. This step needs Lean and runs without LLVM.

```sh
llvqm -S examples/qlink/Bell.llq examples/qlink/Prepare.llq examples/rotations.llq
llvqm verify Bell.llqir
llvqm Bell.llqir -o bell
./bell --samples .25,.75
llvqm rotations.llqir --bind theta=pi -o rotate
./rotate --samples .75
```

The first command writes `Bell.llqir` and `rotations.llqir` in the current
directory. `Prepare.llq` supplies definitions only. The two programs print
`11` and `1`. The default `-O0` preserves the quantum operations, including
the two symbolic rotations. It leaves the host compiler settings unchanged.

To fix an angle while saving a circuit, pass `--bind NAME=ANGLE` to `-S`.
It applies to every output that declares that parameter. Other parameters
remain symbolic. An unknown parameter is an error.

| Inputs | Output without `-o` |
| --- | --- |
| Sources only | One `NAME.llqir` or `NAME.llcir` for each source with an entry in its own scope and configuration. |
| Objects or a mix of sources and objects | One result for the single default across all explicit inputs. |
| One source or object with `--entry` | One `NAME.llqir` for the specified expression. |
| Several inputs with `--entry` | One `a.llqir` for the expression, independent of input order. |

Use `-o PATH` whenever exactly one circuit will be written, even with multiple
inputs. Use `-o -` to print that circuit. Pass `--entry` to choose a single
expression for the entire invocation. Include any required LLQ 1
configuration in the expression with `with { ... }`.

```sh
llvqm -c examples/qlink/Prepare.llq examples/qlink/Read.llq
llvqm -S Prepare.oq examples/qlink/Bell.llq -o mixed.llqir
llvqm -S Prepare.oq Read.oq --entry 'readPair prepare' -o pair.llqir
qlink pair.llqir -o pair
```

Use `-I` for other dependencies and `--root` for hierarchical module names.
Each explicit module must be unique. The driver checks all circuits and
output names before replacing files. `-S` supports one circuit per file.
For a sequence of coherent circuits, [link the modules directly](#link-several-objects).
Use `llvqm -S --stage qir Bell.llqir` to generate QIR or
`llvqm export Bell.llqir --to qasm -o Bell.qasm` for OpenQASM.

Both `llvqm` and `qlink` accept a single `.llqir` or `.llcir` as the entire
link input. The installed LLVQM kernel rechecks the data. Version 1 needs
LLVM and the system C toolchain. Version 2 compiles a Lean driver
with the embedded data. Neither needs the original modules.
The program is already selected, so omit `--entry`. For a saved `.llqir`
main program, each [`--stage FILE.llqir`](LogicalLTO.md) prepends a saved
coherent circuit. A version 2 entry accepts both version 1 and version 2
stages. A version 1 entry takes version 1 stages only. Bind any remaining angles with
`--bind` and set the simulator limit with `--max-qubits` as usual.

### Inspect compilation stages

With `-S`, each `--stage NAME` requests one snapshot of each selected
circuit. Repeat the option to compare stages from one compilation.
Version 2 supports `checked`, `bound` and `llqir` (`optimized`), plus
`device` with a [supported target](ControlDevices.md). Use
[direct export](ClassicalControl.md#direct-export) for its external formats.
For version 1 use `--stage all` on its own to write all eight. Without `-S`,
[`--stage EXPR`](#link-several-objects) still prepends a coherent circuit
to the executable.

| `--stage` | Default output for `bell.llq` | Contents |
| --- | --- | --- |
| `checked` | `bell.checked.llqir` | Validated circuit after entry selection, before command-line bindings and optimizations. |
| `bound` | `bell.bound.llqir` | Exact substitutions from `--bind`, with any other parameters still symbolic. |
| `llqir` (default) | `bell.llqir` | Exact circuit after the selected quantum optimization level. |
| `lowered` | `bell.lowered.llqir` | Numerical realization with the full binary64 angle values written as decimal literals. |
| `qir` | `bell.qir` | QIR 2 text with one entry point and external runtime declarations, as in `export --to qir`. |
| `llvm` | `bell.ll` | Linked LLVM IR including the native simulator, circuit and command-line driver. |
| `bitcode` | `bell.bc` | The verified LLVM bitcode passed to the host compiler. |
| `asm` | `bell.s` | Host assembly generated by Clang at the simulator's usual `-O2`. |

The aliases `frontend` and `raw` select `checked`, `optimized` and `ir`
select `llqir`, and `numeric`, `bc` and `assembly` select `lowered`,
`bitcode` and `asm` respectively. Each stage can appear once.

```sh
llvqm -S -O2 examples/rotations.llq --bind theta=pi \
  --stage checked --stage bound --stage llqir --stage lowered
llvqm -S --stage qir rotations.llqir -o -
llvqm -S -O3 --stage all examples/levels.llq -MD -MF levels.d
clang -O2 levels.bc -lm -o levels
./levels --samples .25
```

The first command shows two symbolic rotations, two rotations by
`pi/2`, their exact sum `pi`, then its numerical value. From `lowered`
onward, bind every free parameter. The driver checks the input's
numerical constraints even when optimization would eliminate a gate.
The first four stages are reusable `.llqir` circuits. The numerical one
already includes rounding. Use the exact form for further symbolic work.

Through `qir`, no LLVM installation is needed. The last three stages
require the same LLVM and C tools as a native build and accept
`--max-qubits`. The linked `.ll`, `.bc` and `.s` files can each replace
`levels.bc` in the Clang command above. Use the matching host toolchain.
Use the standalone `.qir` for LLVQM's QIR reader.

The [entry selection and naming rules](#save-circuits-with--s) apply
to every stage. An explicit stage also accepts one saved `.llqir` as the
only input. The kernel rechecks it, and the `llqir` stage then uses
`NAME.optimized.llqir` to preserve the original. Use `-o PATH` or
`-o -` only for one output. Standard output carries raw bytes for
`bitcode`. With `-MD` or `-MMD`, choose named outputs. Multiple stages
get distinct files such as `bell.ll.d` and `bell.bc.d`, or a single
`-MF FILE` can collect all rules.

### Follow the compiler driver

Both `llvqm` and `qlink` accept the following options. Diagnostics go to
stderr, so the circuit from `-S -o -` and Make rules from `-M` stay clean.

| Option | Effect |
| --- | --- |
| `-v` or `--verbose` | Show the LLVQM version and Lean toolchain, then print the operations and commands as the driver runs them. Use `llvqm -v` alone for version information. |
| `-###` | Preview the build without elaborating user code, running LLVM, extracting libraries or writing build outputs. Takes precedence over `-v`. |
| `-save-temps` or `-save-temps=obj` | Keep a directory named `OUTPUT.temps` beside each output. For `-o build/app`, this is `build/app.temps/`. |
| `-save-temps=cwd` | Use the output filename in the current directory, for example `app.temps/` for the same build. |

```sh
llvqm -### examples/qlink/Bell.llq examples/qlink/Prepare.llq -o build/app
llvqm -v -save-temps examples/qlink/Bell.llq examples/qlink/Prepare.llq -o build/app
llvqm verify build/app.temps/optimized.llqir
clang -O2 build/app.temps/linked.bc -lm -o build/again
build/again --samples .25,.75
```

The preview uses the built-in header parser to order multiple source
files. It shows temporary paths as `<tmp>`. With `-S` and several sources,
only elaboration can establish which files select a circuit, so the plan
marks their outputs as conditional. The preview does not validate ABI
compatibility, circuit semantics, library availability or tool installation.
Commands consuming generated input on stdin describe the pipeline and
require that input to run independently.

The executable in this example prints `11`. Inspect these files in
`build/app.temps/` to follow the build.

| Files | Contents |
| --- | --- |
| `sources/*.lean`, `sources/*.abi.json`, `objects/*.oq` | Generated Lean source, ABI manifests and temporary modules for a multi-source build. Module subdirectories follow `--root`. |
| `entry0.lean` | The Lean input used for entry selection. A saved `.llqir` skips Lean elaboration. |
| `checked.llqir`, `bound.llqir`, `optimized.llqir`, `lowered.llqir` | The four circuit stages described [above](#inspect-compilation-stages). |
| `host.c`, `host.bc`, `part0.qir`, `part0.bc` | The generated simulator and the QIR module supplied to the host compiler, with their bitcode. |
| `linked.ll`, `linked.bc`, `program.s` | Verified linked LLVM IR, its bitcode and host assembly. |
| `opt-info.json`, `opt-trace.json` | [Decisions and replayable transformations](#optimization-reports) from the bound program. |
| `index.json` | The small read-only index embedded in a standalone program. |

Version 2 saves `main.lean`, `units.json` and `unitN.c` for a native link.
Portable programs keep the checked, bound and optimized IR snapshots.
Programs with host calls use `*.host.json` for a diagnostic view of the
same boundaries. These views contain no callbacks and cannot be executed.

For a link with several `--stage EXPR` circuits, the driver numbers the
Lean inputs and prefixes each circuit's IR files with `part0.`, `part1.`
and so on. The last part is the final entry. With `-flto`, the merged
unit has unprefixed snapshots alongside each part's checked and bound IR.
For a standalone QIR entry use `-S --stage qir`.

With `-c`, each object gets its own directory containing the generated
Lean source and ABI manifest. With `-S`, the driver stops at the requested
stages. `-S -o -` uses the implicit output name for the directory.
Dependency-only and ABI inspection commands have no intermediates to save.

Each completed output gets a `manifest.json` listing its saved files and
their SHA-256 digests. Rebuilding refreshes an unmodified directory.
If you add or edit files there, move the directory or choose a different
output name before rebuilding. Treat the saved Lean files as source code
when sharing them.

### Quantum circuit warnings

Enable checks on the selected circuit with `-Wall` and `-Wextra`.
These groups are independent and both are off by default. The
[Lean checker](../LLVQM/Warnings.lean) examines validated LLVQM IR before
command-line angle bindings, optimization and numerical lowering.
It runs once per circuit, even with several `-S --stage` outputs.

| Group | Individual option | What triggers it |
| --- | --- | --- |
| `-Wall` | `-Wunused-measurement` | A result ID is neither tested by a branch nor returned on any path. The measurement itself may still affect the state. |
| `-Wall` | `-Wunused-qubit` | An allocated wire has no gate, measurement or reset. A barrier alone does not count. One diagnostic gives the first idle wire and, if needed, the total. |
| `-Wall` | `-Wunused-parameter` | A declared parameter never appears in an angle expression. |
| `-Wextra` | `-Winverse-pair` | Two adjacent gates can cancel under the circuit's coefficient assumptions. |
| `-Wextra` | `-Wzero-rotation` | A single Rz angle simplifies exactly to zero. A rotation by `2*pi` retains its phase and does not trigger this check. |
| `-Wextra` | `-Wredundant-reset` | Two consecutive resets target the same wire. |
| `-Wextra` | `-Wrepeated-measurement` | Two consecutive measurements target the same wire in the same basis. |

Adjacent-operation checks stop at block and stage boundaries. An intervening
barrier also breaks adjacency. A linked sequence of coherent `--stage`
circuits and its final entry share one set of wires for the unused-qubit
check. Each independent entry emitted by `-S` has its own set.

```sh
llvqm -S -Wall -Wextra examples/warnings.llq -o warnings.llqir
llvqm verify warnings.llqir -Wall -Wno-unused-parameter
llvqm -S -Wextra -Werror -Wno-error=inverse-pair examples/levels.llq
llvqm -S -Werror=unused-measurement examples/warnings.llq
```

The last command exits with status 1. A diagnostic identifies the
source operation when available. Saved IR and object selections can
use zero-based block and instruction numbers instead. If a source
imports an `.oq`, both may have recorded their locations as `stdin`.
The driver uses IR coordinates for those ambiguous operations.

```text
examples/warnings.llq:12:11: error: measurement result 0 on qubit 0 is never tested or returned [-Werror=unused-measurement]
```

* `-Werror` promotes enabled circuit warnings. It enables no checks by
  itself. `-Wno-error` restores the normal severity.
* `-Werror=NAME` enables a check and makes it fatal. `-Wno-error=NAME`
  exempts that check from promotion without enabling it.
* `-Wno-NAME` disables a check. Individual switches take precedence over
  group settings. For the same setting, the last switch wins.

Warnings go to stderr and leave successful output unchanged. A fatal
warning stops compilation before the driver writes IR, executables,
dependency files or saved intermediates. The same switches work with
`qlink`, `compile`, logical `verify`, `inspect`, `opt`, `run`, `export`
and `build`. They apply only to circuit diagnostics. The driver checks
`#run` and `#circuit` for type correctness during `-c` and defers these
warnings until a circuit is selected. Import scans and `-###` also skip
circuit analysis.

### Source-level debugging

```sh
llvqm -g -O3 examples/levels.llq -o app
llvqm debug app --line 14 --samples .25
llvqm -g -S -O3 examples/levels.llq -o small.llqir
llvqm debug small.llqir --step 0
```

`-g` writes `OUTPUT.debug.json` beside a named executable or each requested
`-S` output. This includes `--stage all`. For host code the saved positions
describe the lowered circuit. `-g0` disables generation and the last flag
wins. Use `-c -g` to retain source paths inside each `.oq` and `qlink -g`
to generate the final companion. The object layout and portable IR format
stay unchanged. Rebuild objects from a different SDK profile as described
in [ABI v1](ABI.md).

`compile`, `opt` and `export` also accept `-g` for named LLVQM IR and QIR
outputs. Standard output has no companion path. `-###` previews companion
paths, and `-MD` tracks a saved IR companion used as an input. See
[debugging a compiled output](Debugging.md#debug-a-compiled-output) for
source filters, merged gates and how to interpret the JSON.

### Target selection and tuning

`-march=NAME` selects the output format and constraints. `-mtune=NAME`
selects how the compiler ranks legal candidates. It defaults to the
selected architecture. The last occurrence of each option wins.

| Name | Default link output | Cost priorities in order |
| --- | --- | --- |
| `generic` (default) | `a.out`, local simulator | Worst-path multi-qubit gate count, depth bound |
| `kingston` | `a.qasm`, physical OpenQASM 3 | Worst-path multi-qubit gate count, gates other than Rz, depth bound |
| `forte` | `a.json`, native IonQ circuit | Worst-path multi-qubit gate count, total gates, depth bound |
| `h2` | `a.bc`, H2 QIR 2.0 bitcode | Depth bound, worst-path multi-qubit gate count, total gates |

```sh
llvqm -O3 -march=kingston -mtune=h2 -v -save-temps examples/bell.llq -o pair.qasm
llvqm -O3 -mtune=h2 examples/bell.llq -o pair
./pair --samples .25,.75
llvqm -c -g examples/qlink/Prepare.llq examples/qlink/Read.llq
qlink -g -march=forte Prepare.oq Read.oq --stage prep --entry outputPair -o pair.json
llvqm debug pair.json --samples .25,.75 --break measure
llvqm -march=h2 -S --stage llqir --stage device examples/feedback.llq
```

The first command produces Kingston instructions on its allowed physical
wires, ranking the checked candidates by the H2 cost order. The second
builds an executable with the same tuning preference. A tuning choice
alone imposes no device restrictions. For example, `-mtune=forte` can
compile local feedback circuits. `-march=forte` rejects conditional
execution even with `-mtune=h2`.

The logical `-O3` scheduler uses these priorities to compare each proposed
grouping with the current circuit. It keeps the current circuit on ties.
At device emission the compiler separately evaluates physical layouts,
SWAP routes and gate decompositions for the selected logical circuit.
The search tries up to 3, 4, 6 or 10 proposals at `-O0` through `-O3`
with seed 0. For `-Og`, `-Os` and `-Oz` the limits are 3, 6 and 10.
Even at `-O0` the compiler must place and translate gates.
The physical search cannot enable additional logical passes. It applies
the requested priorities to the physical gates, breaking ties by fewer
ancillary wires and then by proposal order. All multi-qubit gates
in these physical profiles have two operands. These are structural
heuristics. They make no predictions about runtime, calibration or noise.

For a measured branch distribution, use [`llvqm profile`](ProfileCost.md)
and supply `--profile-use`, `--calibration` and `--noise-model`. The compiler
reports the estimates alongside the structural order. Add `--prefer-estimated`
to rank checked candidates by estimated cost first. A zero-count branch
still has to pass validation.

The driver uses the [pinned profiles](../profiles/README.md) and the
exact global phase mode. Supply `--bind NAME=ANGLE` for parameters.
It reconstructs the winning transformation in Lean, checks the device
constraints and reads back the generated bytes. No job is submitted.
Kingston needs the OpenQASM parser in `python/requirements.txt`. H2 needs
LLVM and `python/requirements-h2.txt`. A missing validator gives exit
status 3. A definite device violation gives status 1. The simulator's
`--max-qubits` does not set device capacity.

- `-c` keeps objects portable. Choose the device and cost model when linking.
- `-S` defaults to portable IR. With `-march`, `--stage device` emits
  `NAME.device.qasm`, `NAME.device.json` or `NAME.device.bc`. `--stage all`
  adds this file to the usual stages. Host LLVM bitcode and H2 bitcode
  serve different runtimes. Device validation runs at device emission.
- `-v` shows the selection and available readout mapping. `-save-temps`
  keeps the checked device file and `device.json` in `OUTPUT.temps/`.
  Inspect `search.candidates`, `search.selected` and `artifact.readout`.
  Keep the readout mapping when interpreting raw device results, especially
  the physical wire order and any spare wire for Forte.
- `-g` maps the optimized logical circuit before physical placement.
  `llvqm debug OUTPUT` replays that circuit locally. It cannot step through
  the pulses of a hardware run.
- `-MD` records the physical profile used for device emission. As with
  changes to `-O`, use separate output paths or rebuild after changing flags.
- For a comparison report or a recheckable manifest, use [build](Build.md).
  It also accepts `-march` for one target and `-mtune` as an alternative to
  `--objective`. It retains its own search over logical pass sequences.

### Quantum optimization levels

Choose a level when saving IR with `-S`, linking with `llvqm` or `qlink`,
or using `compile`, `inspect`, `run`, `export`, `opt` or `debug`.
The last level on the command line wins. The table shows results for
[levels.llq](../examples/levels.llq). Measurements are counted separately.

| Level | Quantum circuit transformations | Gates | Static instructions | Worst-path multi-qubit gates |
| --- | --- | ---: | ---: | ---: |
| `-O0` (driver default) | Keep the input operations. | 7 | 9 | 2 |
| `-O1`, `-O` | Cancel adjacent inverse gates, including pairs exposed by cancellation. | 5 | 7 | 2 |
| `-O2` | Also merge Rz gates, fold exact phases and rotations and cancel nested inverse pairs. | 4 | 6 | 2 |
| `-O3` | Also group independent gates and compare the resulting circuits. | 2 | 4 | 0 |
| `-Og` | Preserve the order and identity of every checked IR stop. | 7 | 9 | 2 |
| `-Os` | Apply the same local folds and cancellations as `-O2` to reduce static size. | 4 | 6 | 2 |
| `-Oz` | Start at the `-Os` result and try grouping to expose further size reductions. | 2 | 4 | 0 |

```sh
llvqm -S -O2 examples/levels.llq -o level2.llqir
llvqm inspect level2.llqir
llvqm inspect level2.llqir -O3
llvqm -O3 level2.llqir -o app
./app --samples .25
```

The example places an H on a third wire between two CX gates. Grouping
the CX gates makes them adjacent so they cancel. The H stays in the
circuit. LLVQM preserves the order on every wire. Measurements, resets,
barriers and block boundaries are fences. Separate `--stage` circuits
also form fences unless [logical LTO](LogicalLTO.md) composes them.

`inspect` reports `staticInstructions`. Count every operation and every
block terminator once. A host call counts as one operation. The constant
result of `parity.llc` counts as one return. `parity-v2.llcir` and
`first-hit-v2.llqir` each have seven static instructions. The count is
independent of executable size, runtime inputs and loop trip counts.
`-Oz` tries up to three grouping rounds and accepts only strict size
reductions. Ties retain the earlier program.

For version 2 every classical instruction and host call also separates
gate runs. The optimizer keeps the original block labels, arguments and
edges. A cyclic program has no reported finite worst-path depth or
multi-qubit bound. These fields are `null`. For such programs `-O3` uses
static multi-qubit and gate counts for comparison. `-Og` preserves stops
even across loop iterations. Add `-g` to record [source locations](Debugging.md#version-2-stops).

`-O3` starts with the `-O2` result. In each of up to three rounds it groups
gates touching the same set of wires when all intervening gates are
disjoint, then runs the `-O2` passes again. It keeps a candidate only if
it reduces `path_multi_qubit_max`, or if that count ties and
`path_depth_bound` falls. Each gate with at least two operands, including
CCX, counts once on its path. A tie on both metrics retains the previous
circuit. The search is bounded and offers no global optimality guarantee.
The [Lean proof of gate reordering](Verification.md#gate-reordering-at--o3)
covers exact operators and every measurement path, including when the
driver alternates grouping with cancellation and rotation fusion.

The optimizer selects only rules supported by the coefficient model.
Binding uses exact angles before fusion. A numerical link checks the
original circuit and bindings before optimizing, even when a gate would
disappear. While a dyadic circuit still declares free parameters, the
level presets skip Rz fusion to preserve the original angle checks for
later bindings. For example, two rotations by `theta/2` at dyadic stage
3 must still reject `theta=pi/2`, since each angle would be `pi/4`.

The level applies to each specialized circuit. Object creation with
`-c` and dependency scans accept these flags for shared Make variables.
They do not specialize circuits or save an optimization preference in
`.oq` or `.aq`. Select the desired level again when linking. Saved
`.llqir` files already contain the selected operations. `-O0` keeps them
as supplied. The host compiler settings and device-specific `build`
workflow are independent of these flags.

To record and recheck the selected transformations, run the following.

```sh
llvqm opt examples/levels.llq -O3 --trace steps.json -o small.llqir
llvqm replay examples/levels.llq --trace steps.json -o replayed.llqir
cmp small.llqir replayed.llqir
llvqm debug examples/levels.llq -O3 --diff --samples .25
```

Replay recomputes the selected operations, including any recorded binding
and grouping, and compares their digests and rewrite records. Debugging
with a level compares the input and the selected steps on one sampled
path. Use `--json` to see the instruction origins. The existing `opt`
and `debug --diff` commands keep their default pass pipeline when no
level is given. Choose either a level or an explicit `--passes` list.

### Optimization reports

```sh
llvqm -S -Oz -fopt-info -fopt-info-missed -save-temps examples/levels.llq -o tiny.llqir
llvqm replay tiny.llqir.temps/bound.llqir --trace tiny.llqir.temps/opt-trace.json -o check.llqir
cmp check.llqir tiny.llqir
```

`-fopt-info` prints applied rewrites to standard error.
`-fopt-info-missed` prints missed opportunities, including a `barrier`
between inverse gates. Each decision identifies the rule, its reason and
the original positions, with before and after gate counts, depth and static
size. Use `-fdiagnostics-format=sarif-stderr` for structured output.
`-save-temps` preserves the report even without either flag or `-g`.
`opt-info.json` records the input and output digests at the pass boundary.
All edits in one kernel step share its totals. An applied decision's
zero-based `step` indexes `opt-trace.json`. Rejected candidates never enter
the replay trace. A saved host layout supports comparison of positions and
gate changes only.

An individual pass flag such as `-fx`, `-fno-cancel-x`, `-fmerge-rz` or
`-fno-group-wires` overrides the level regardless of flag order. The last
flag for a given rule wins. For instance, `-O0 -fmerge-rz` fuses the
rotations on lines 13 and 14 while keeping the two X operations.
`-Og` skips stop-changing overrides and reports the reason.

`-O2`, `-O3`, `-Os` and `-Oz` run `fold-phase`, `fold-rotations` and
`fold-nested` after the cancellation and Rz passes when the coefficient
model permits them. Use `-ffold-nested` to request the combined pass at a
lower level. Disabling a rule also disables implicit folds that include it.
For example, `-fno-cancel-x` suppresses the implicit nested pass.

With unbound dyadic parameters, `opt` and the level presets defer these
folds and `merge-rz`. The saved IR retains each operand's stage constraints.
Supply all bindings before explicitly requesting these rules with
`--passes`. A device build validates the original operands with its
bindings before accepting a folded circuit.

`--passes` selects an ordered kernel pipeline and conflicts with both
level and individual flags. With `run`, choose a level or individual flags.
To execute an ordered pipeline, use `opt --passes` first and run the saved IR.

### Compile and reuse an object

Compile a library once and use its definitions without the original source.
An `.oq` file uses Lean's `.olean` format. Each new object contains an
[ABI v1 manifest](ABI.md) with its logical module name, Lean and SDK
profile, required features and dependency digests. LLVQM checks these
automatically when consuming an object. Use `.llqir` to distribute a
checked, specialized circuit that can run without Lean.

Use `-c` to compile `.llq` and `.llc` files of either version and their Lean
helpers. See [compiled modules](Objects.md) for version 2 and host callbacks.
Each object takes its input's basename in the current directory.
The compiler reads Lean imports and builds dependencies first, just as it
does when linking. If `A.llq` imports `B`, both `llvqm -c A.llq B.llq` and
`llvqm -c B.llq A.llq` build `B.oq` before `A.oq`. Each consumer uses the
freshly compiled dependencies in the same batch. If any source fails to
compile, earlier objects, dependency files and saved intermediates remain
unchanged. Use `-I` for other dependencies.
Two inputs such as `left/A.llq` and `right/A.llq` would both write `A.oq`,
so the command rejects them before compilation.

With a single input, use `-o FILE.oq` to choose a different path or
module name. The first command below is
equivalent to `bin/llvqm compile examples/bell.llq -o build/Bell.oq`.
The second uses the saved entry when specializing the object.

```sh
bin/llvqm -c examples/bell.llq -o build/Bell.oq
bin/llvqm compile build/Bell.oq -o direct.llqir
```

To use the same object from another source, save this as `Main.llq`.

```lean
llq 1
import Bell

#run bell
```

```sh
bin/llvqm compile Main.llq -I build -o main.llqir
cmp direct.llqir main.llqir
```

The `compile` subcommand requires `-o FILE.oq` for object output.
A library may omit `#run` and `#circuit`. If present, their expressions
and settings are type-checked and saved for later selection. Other Lean
commands still run as usual. Use `--entry` to override the default.
Use the declaration's name in the importing scope. For example, `import Bell`
exposes the top-level definition `bell` by that name. A declaration in a
namespace may need its qualified name.

For a hierarchical module, use the same `--root` when writing and reading the
object directly. The default root is the object's parent directory. The
following commands create `Quantum.Family` and select a four-bit instance
from its unspecialized generator.

```sh
bin/llvqm compile examples/family.llq --root build -o build/Quantum/Family.oq
bin/llvqm compile build/Quantum/Family.oq --root build \
  --entry 'loadV1.measured (request 4 #v[true,false,false,true]) with outputConfig 4' \
  -o four.llqir
```

Use `import Quantum.Family` with `-I build` in a consumer. For modules built
separately, pass `-I` for each required directory, including transitive dependencies.
Keep the relative paths intact when moving a library.

An `ambiguous module` error lists the conflicting paths, for example
`build/Bell.oq` and `build/Bell.olean`. Keep one candidate in the search
path for each imported name. A direct input selects the specified file,
and the same ambiguity checks apply to its imports.

#### Check object compatibility

The following check follows `Bell`'s import of `Prepare`. It prints a JSON
report without evaluating an entry or invoking LLVM. You can also supply
both files directly as `bin/qlink --check-abi Bell.oq Prepare.oq`.

```sh
bin/llvqm -c examples/qlink/Bell.llq examples/qlink/Prepare.llq
bin/qlink --check-abi Bell.oq -I .
bin/qlink Bell.oq -I . --entry bell -o app
./app --samples .25,.75
```

If the bytes of `Prepare.oq` change, recompile `Bell.llq` against that
version, even if its public types are unchanged. Rebuild importers in
dependency order. For a profile mismatch, compare the producer's and
consumer's `bin/qlink --abi-profile` JSON inventories. Use the matching
toolchain and SDK or recompile the whole library.

Only load trusted objects. An ABI check cannot verify who created a file.
Recompile legacy objects without a manifest. For a one-time link with a
trusted older object from the same toolchain, `--allow-legacy` emits a
warning and allows missing metadata. Invalid metadata still fails. The
flag is unavailable with `-c` and `--check-abi`.

### Choose an entry point

Use `#run expression` to select one circuit in a file. To specify output registers or a coefficient theory, use `#circuit expression with { ... }`. See the [rotation example](../examples/rotations.llq) for a complete configuration.

Passing `--entry 'expression'` overrides the file's selection and uses the default compiler settings. Include a configuration in the same argument to declare parameters, register names, coefficients or the branch limit. In Lean, use `LLVQM.compile body cfg`.

```sh
bin/llvqm run examples/rotations.llq --entry 'interference with { params := ["theta"] }' \
  --bind theta=pi --samples .75
```

### Choose a finite coefficient stage

Use `with { coefficients := LLVQM.Coefficients.dyadic 3 }` to select
A₃. For any natural k ≥ 3, the declaration denotes Aₖ = ℤ[1/2, ζ₂ᵏ]
inside ℂ with complex conjugation. The reserved theory name
`llvqm.dyadic/<k>`, the feature list and both Hadamard equations survive
source and IR round trips. In the existing data format the equations
specify that h is self-adjoint and 2 h² = 1. The half feature supplies
the inverse of two. A coefficient map must also preserve the involution.

An exponential with a rational number of turns belongs to the selected
phase domain when its reduced denominator divides 2ᵏ. The phase gate
`p(pi/4)` uses 1/8 turn. A rotation `rz(pi/4)` uses ±1/16 turn, so it
needs at least A₄. The validator checks the half angles used by rotations
and the residual phase in `u3`. For `u3(θ,φ,λ)` it checks θ/2, φ, λ
and the combined scalar angle −(θ+φ+λ)/2. This admits
`u3(pi/2,pi/4,7*pi/4)` in A₃, while `u3(pi/2,pi/4,0)` needs A₄.
Bindings are checked again before
simulation or target lowering. Nonzero rational radians and odd factors in
the reduced denominator of a turn are outside this domain.

The numerical backend uses the complex embedding before rounding. Its
machine literals no longer carry a finite stage assertion. Finite-field
realizations support algebraic comparisons only. Sampling requires a
separate probability interpretation.

The [stage operators](../proofs/LLVQMProofs/StageOperators.lean) use
`Instruction k n θ` to pair each addressed call with evidence that the
entries of its complex matrix lie in Aₖ. The embedding determines that
lift uniquely. The proofs cover wire controls, products, adjoints and
algebraic sums of squared amplitudes for a specified output event.
The typed lift is an additional proof obligation. Passing the executable
angle checks alone does not construct a Lean proof for a new gate.

The [finite-field test](../proofs/LLVQMProofs/FiniteField.lean) builds an
actual ring map from A₃ by evaluating integer polynomials and clearing
powers of two. The cyclotomic minimal polynomial makes the result
independent of the expression. In F₇[i] with i² = −1, conjugation is
x ↦ x⁷, h maps to 2, 1/2 to 4 and ζ₈ to 2(1+i). The image has order 8
and norm one. The identity involution fails the same test. Every norm-one
element satisfies x⁸ = 1 here, ruling out a primitive sixteenth root with
this involution. The same tensor identity is checked over ℂ and F₄₉ for
every N. Only the complex model is used to simulate measurements.

### Select a circuit family

A trusted `llq 1` producer can expose a [`QJIT.FamilyV1 sig`](../LLVQM/Family.lean).
The suffix versions the Lean interface. The source retains the generator.
An ordinary `#run` or `#circuit` can provide a default instance in the same file.
For example, use [family.llq](../examples/family.llq) unchanged for both requests.

```sh
bin/llvqm compile examples/family.llq \
  --entry 'loadV1.measured (request 4 #v[true,false,false,true]) with outputConfig 4' \
  -o four.llqir
bin/llvqm opt four.llqir -o short.llqir
bin/llvqm run short.llqir --samples .25,.25,.25,.25
bin/llvqm run examples/family.llq \
  --entry 'loadV1.measured (request 8 #v[false,true,true,false,false,true,false,false]) with outputConfig 8' \
  --seed 1
```

The public bits are `1001` and `01100100`. The Lean `Request` carries a type,
the natural number N and a payload indexed by N. The example uses
`Vector Bool N`, allocates `Vector Qubit N` and returns `Vector Bool N`.
The signature determines the public width and decoder. The producer declares
the additional allocation with `workspace` and can reject unsupported requests
with `admitRequest` before building the circuit. The compiler checks the actual
allocation, register widths and concrete flow. Pass `with` at each selection
to keep the intended coefficient declaration and register names.

Lean callers use `(loadV1.measured r).compile cfg` to obtain a checked program,
or `loadV1.prepare r cfg` for typed decoding. For reuse, select
`loadV1.coherent (request 2 #v[true,false])` with zero public bits. This
entry omits the readout and rejects internal measurements, resets and
classical branches. Quantum controls remain ordinary gates. If the body
uses workspace, the producer must show that for **every** input on the
data wires it returns all initially zero workspace wires to |0⟩, with no
remaining entanglement, before reuse. Without that guarantee the operator
acts on the data and workspace together. Checking the allocation and
absence of measurements does not establish this property.

A proof-carrying producer supplies a generator, a reference graph for each
supported request and a theorem about that graph. Set `FamilyV1.reference`
for measured instances and `FamilyV1.coherentReference` for the body alone.
Each returns `some (fun _ => blocks)` or `none`. The compiler compares the
full declared graph against each successful specialization. A mismatch
rejects the request, including a difference in readout order. See the
[phase generator](../LLVQM/PhaseFamily.lean) for both forms.

A source build records `input.family.status` in its manifest and HTML report.
`unproved` means the entry had no reference. `reference-checked` means that
the graphs agreed for this request. A semantic theorem about the reference
is a separate obligation. Neither label changes the device verdict.
The status is recorded at build time. `verify-build` checks the recorded
IR and does not rerun trusted Lean source, so it does not confirm the
status, and the report shows it as recorded. A plain `.llqir` carries no producer claim.

Length and type mismatches fail during Lean elaboration. The empty request
`request 0 #v[]` produces zero wires and an empty result. A physical format
such as Forte still requires positive width. Execution limits, including
`--max-qubits`, apply to each concrete instance. Only the checked instance
is serialized to data-only `.llqir`. Source and selection expressions must
both be trusted.

For selection after startup, use [a live qJIT family](QJIT.md).
The same host accepts one JSON request per line, checks each selected
instance, invokes LLVM ORC and applies its typed decoder.

### Check the operator before reading it out

[phase-family.llq](../examples/phase-family.llq) prepares a Boolean vector
with X gates, applies C_N and reads wire i into bit i. Its coherent entry
contains just C_N. The source applies T, T, H three times per wire, giving
the product (HT²)³ in matrix order. The empty product is the identity.

```sh
bin/llvqm compile examples/phase-family.llq --entry 'coherent 1' -o scalar.llqir
bin/llvqm run examples/phase-family.llq \
  --entry 'measured 4 #v[true,false,true,false] with stage 3 4' --seed 1
bin/llvqm run examples/phase-family.llq --entry 'controlled 4' --seed 1
```

An `EntryV1` can provide a reference graph in addition to its generator.
The compiler compares all of the actual blocks, classical edges, allocation,
coefficient declaration, register order and output slots before returning.
The [specialization theorems](../proofs/LLVQMProofs/PhaseFamily.lean) use
this check to relate a successful compilation to the generator's declared
program. For every N, the body multiplies the incoming operator by ζ₈^N.
The result of the second example is `1010`. In the third, the controlled
minus sign produces `1` in the X basis. The unmeasured operator theorem
distinguishes phases that sampling the second example alone cannot detect.

### Control branch expansion

A Lean function that builds a `Circuit α` can take types, values, dependent types, functions, and proofs as arguments. Computations performed during compilation must be executable and terminate.

The compiler compares the two continuations of each `measure` before assigning global measurement IDs. A result that is unused or returned directly adds no conditional. A conditional with gate-only arms can rejoin before a common measurement. For example, [feedback.llq](../examples/feedback.llq) measures the second wire once after a conditional X. Run `bin/llvqm build examples/feedback.llq --target kingston` to check that layout.

A block that only collects measurements compiles without enumerating their
values, in time proportional to its length. Start with an empty `Array Bool`,
append every measured value in order and read the array only in the vector
that you return. Loops can be nested or follow each other. Gates, resets, new
qubits, conditions on loop indices and calls to helper functions can stand
between the observations. Reducible abbreviations for `Bool`, `Array Bool`
and `Vector Bool n` work here. A mutable loop counter can supply a wire
index even when Lean's generated bound proof mentions the accumulator,
provided the bound can be checked independently of the collected bits.

```lean
def parity (a b s : Qubit) : Circuit Unit := do
  cx a s
  cx b s

def syndrome (rounds d : Nat) : Circuit (Vector Bool (rounds*(d-1))) := do
  let qs ← (Vector.range d).mapM fun _ => qubit
  let s ← qubit
  let mut bits : Array Bool := #[]
  for _ in [:rounds] do
    for i in [:d-1] do
      if h : i + 1 < d then
        parity qs[i] qs[i+1] s
        bits := bits.push (← measure s)
        reset s
  return Vector.ofFn fun i => bits.getD i.val false
```

Lean checks this by leaving the type of a measured bit open in the elaborated
block. A block that uses a measured value in a gate, an operand, an angle, a
condition or a computation such as `!b` keeps a continuation for each outcome,
also if a helper function does so. A helper can itself return measured bits as
a `Bool` or a `Vector Bool n`. The returned vector has to list consecutive
measurements in the order of their execution, and can end with a constant, as
from `getD`. Another order, an omitted measurement in between, a pair of
vectors and a function that calls itself still enumerate the values. Discarded
results consume draws in either case.

An arbitrary Lean function on a measured `Bool` still requires examining both outcomes. The number of cases can be exponential even when their final IR is compact. By default `maxBranches` allows 65,536 distinct conditional blocks. The separate continuation visit limit is the greater of 1,048,575 and 16 times `maxBranches`. Set the budget with `#circuit body with { maxBranches := 128 }`. For a large final readout, prefer the direct vector forms below.

End a circuit with `measureAll qs` to return each measurement in wire order. Use `measureWith qs Vector.reverse` to return the results in reverse order while consuming samples in the original order. Both forms compile without enumerating the possible bit strings.

The function passed to `measureWith` selects references to measurements. It can repeat or omit results and insert known bits with `.fixed`. The following circuit measures all three wires in order, keeps the second result private, and returns four bits.

```lean
def selected : Circuit (Vector Bool 4) := do
  let qs ← (Vector.range 3).mapM fun _ => qubit
  measureWith qs fun bits => #v[bits[2], bits[0], bits[2], .fixed true]
```

Exporting to `.llq` preserves this distinction between measurement order and public output order. Binding the returned vector with `←` and passing its Boolean values to a continuation can still require branch expansion.

## Operations and output

| Expression | Effect |
| --- | --- |
| `qubit` | Allocate a qubit in the computational basis state &#124;0⟩. |
| `gate .h a` | Apply a Hadamard gate to `a`. |
| `cx a b` | Use `a` as the control and `b` as the target. |
| `applyGate .ccx [a,b,c]` | Use `a` and `b` as controls and `c` as the target. |
| `applyGate .rz [a] ["theta/2+pi/4"]` | Rotate `a` about the Z axis by the specified angle. |
| `measure q` | Return a classical bit and continue with the post-measurement state. |
| `reset q` | Measure once and apply X if needed to restore the qubit to zero. The measurement result stays private. |
| `barrier [a,b]` | Prevent the optimizer from cancelling gates across this point. |

Use the dotted gate names, including `gate .id q`, even when a parameter
or a proof is named `x` or `h`. For compatibility the terms `h x y z s t sx sdg tdg`
remain available as abbreviations. You can define a helper with any of
these names at the top level. The names can also be bound in patterns such
as `(s, t)`. A local `if h : i < n` proof hides the bare term `h`, so
`gate h qs[i]` there would pass a proof where Lean expects a gate.

### Define a readout

The `Readout α` type class defines how a circuit exposes a result of type `α` as a fixed number of bits. An instance provides three fields.

- `width` gives the number of public bits.
- `encode : α → Vector Bool width` converts a value to bits.
- `decode : Vector Bool width → Option α` returns the value or rejects the encoding.

LLVQM provides instances for `Unit`, `Bool`, `Vector Bool n`, products, and `Option`. For `Option α`, the first bit indicates whether a value is present. When the value is absent, all remaining bits must be zero.

A source file can also declare its own instance for `Vector Bool n`, for example to publish inverted bits. `measureAll`, `measureWith` and readout loops then pass every outcome to `encode`, exactly as if each bit had been bound with `←`. This enumerates the outcomes, so a circuit with more outcomes than the continuation visit limit is rejected. A readout loop may record further results that are not part of the returned vector. They are not enumerated. The optional field `direct` avoids the enumeration when `encode` returns the vector unchanged. It holds a proof of that, `some ⟨rfl, fun _ => rfl⟩` for `encode := id`.

For a custom type, check that `decode (encode a) = some a`. The function `LLVQM.Readout.restore` distinguishes a width mismatch from an invalid encoding.

In a `.llq` file, qualify dotted names such as `LLVQM.Qubit.index` and `LLVQM.Circuit.fail`. To select a computed wire, check the bound locally. This avoids needing a default value for an invalid index.

```lean
def pick (i : Nat) : Circuit (Vector Bool 3) := do
  let qs ← (Vector.range 3).mapM fun _ => qubit
  if hi : i < 3 then
    gate .x qs[i]
  else
    LLVQM.Circuit.fail "index must be below three"
  measureAll qs
```

### Follow a measurement path

In the [adaptive circuit](../examples/adaptive.llq), the first two measurements determine whether to measure `c`. The last public bit is the measured value of the check qubit `d`.

| First two bits | Measurement of `c` | Gate on `d` | Return value | Public bits | Measurements |
| --- | --- | --- | --- | --- | --- |
| Equal | Skipped | None | `(none, false)` | `000` | 3 |
| Different | 0 | None | `(some false, false)` | `100` | 4 |
| Different | 1 | X | `(some true, true)` | `111` | 4 |

Each sample must be at least 0 and less than 1. A measurement returns 1 when the sample is below the probability of observing 1. Measurements and resets consume the values from `--samples` in execution order along the selected path. Explicit samples are valid for one shot only. For reproducible repeated runs, use `--shots N --seed S`. For version 1, one generator seeded with `S` supplies the entire run in order. Each shot starts with a fresh state and consumes one row of draws, including reserved draws for untaken branches. The first shot matches a single shot with the same seed. Later shots differ from v0.1.0's overlapping streams. For exact replay across compiler versions, keep the checked IR and explicit sample rows.

Use `run --shots 1000 --seed 7 --counts` for a sorted table of bitstrings, counts and fractions. Add `--json` for an array with `bits`, `count` and `fraction`. Without `--counts`, each shot still occupies one line.

Version 2 uses [per-shot draws](ClassicalControl.md#seeded-replay) on demand.
For a batch of version 1 Lean shots, the simulator computes the entry block up to
the first measurement or reset once. In a single block with a terminal
measurement sequence, shots with the same measurement outcomes share
the corresponding state. This preserves the order of draws and the
per-wire probability sums used for a single shot.

Both local executors default to `--max-qubits 20`. Memory use grows exponentially with the qubit count. For a 21-qubit JIT run use `--jit --max-qubits 21`. qJIT always enforces a maximum of 24 qubits and 1,000,000 result slots.

## Standalone IR

A version 1 `.llqir` file is a JSON document with `format` set to `"llvqm.ir/1"`. On success, `Flow.validate` returns a `Checked` value.

| Field or condition | Meaning |
| --- | --- |
| `qubits` | Number of qubits. Wire indices start at zero. |
| `params`, `coefficients` | Symbolic angles, coefficient theory name, required features, operation symbols, equations, and Hadamard coefficient. |
| `registers` | Register names and widths in public output order. |
| `blocks` | The last block is the entry point. Each successor has a lower index than the current block. |
| `ops` | Instructions with a gate name, ordered wires, angle expressions, and a measurement ID where applicable. |
| `test ≥ 0` | Read the measurement with that ID. Follow `one` if true and `zero` if false. |
| `test = -2` | Jump unconditionally to the common target specified by `one = zero`. |
| `test = -1` | Return the entries of `output` in order. The constants `-1` and `-2` mean false and true, respectively. Nonnegative entries refer to measurement IDs. |

Each measurement ID has a single writer. At a join, the circuit can read only IDs defined on every incoming path. Validation rejects unreachable blocks, cycles, repeated operands, undefined references, inconsistent output widths, and missing coefficient assumptions.

### Angles and coefficients

Angle expressions combine rational numbers, `pi` or `π`, and declared parameters with rational coefficients. Write a scalar on either side of a generator, for example `2/3*pi`, `pi*2/3`, `0.5*theta` or `theta*0.5`. A terminating decimal in a sum or a binding is exact, including signed exponents such as `1e+3+pi`. For example, `0.5+pi/2` and `1/2+pi/2` have the same value. A coefficient in parentheses is a number or a fraction such as `(1e+0/2)*pi` or `-(1/3)*theta`. A decimal can be divided by an integer, as in `1.5/3`. Without a leading digit `e` is a parameter name, so `e+3` adds 3 to `e`. To subtract a term, use `+-` as in `2*theta/3+-pi/4`. Bind a parameter to a closed expression with `--bind theta=pi/2`. The numerical backend accounts for the period of each gate parameter before rounding.

For `llqir` and `llq` output, each `--bind` substitutes the named parameter exactly. Other parameters remain symbolic. The result must still satisfy its coefficient theory, so a phase containing `pi` needs the `cyclotomic` feature when a theory is specified. All formats reject undeclared names. `opt` and `replay` check the bindings against the input circuit before rewriting it, even when a rewrite would remove the bound gate.

The supported coefficient `features` are `hadamard`, `phase`, `cyclotomic`, and `half`. LLVQM can store and validate circuits with custom equations. Numerical execution requires the compiler to recognize a realization of those equations in the standard complex model.

## Command-line interface

Start with `bin/llvqm --help` or `bin/llvqm qlink --help`. Use `bin/llvqm INPUT... [-o PROGRAM]` for a native program. For other commands, run `bin/llvqm COMMAND INPUT` from the project root. Put command options after the command name. For example, `build --target kingston,forte` also accepts `--target kingston --target forte`. For circuit import and conversion LLVQM infers the input format from the filename extension. To read standard input, use `-` with `--from FORMAT`. Conversion commands write to standard output by default. Supply `-o PATH` to write a file and `--to FORMAT` to select the output format explicitly. An unknown output extension stops conversion before reading the input.

| Command | Purpose |
| --- | --- |
| `-c` | [Compile each `.llq` to a reusable object](#compile-and-reuse-an-object). A single input accepts `-o FILE.oq`. |
| `-M`, `-MD` | [Generate Make dependencies](#incremental-builds-with-make) separately or alongside a build. |
| `-S` | [Save checked circuits](#save-circuits-with--s) from sources and objects as portable `.llqir` files. |
| `-S --stage NAME` | [Inspect compilation stages](#inspect-compilation-stages) from entry selection through host assembly. |
| `-v`, `-###`, `-save-temps` | [Follow the compiler driver](#follow-the-compiler-driver), preview a build or save its intermediate files. |
| `-Wall`, `-Wextra`, `-Werror` | [Check quantum circuits](#quantum-circuit-warnings) and optionally fail the build on warnings. |
| `-g`, `-g0` | [Save source positions](#source-level-debugging) for `llvqm debug` or disable generation. |
| `-march`, `-mtune` | [Choose a device and cost model](#target-selection-and-tuning) independently. |
| `-O0` through `-O3`, `-Og`, `-Os`, `-Oz` | [Choose a quantum optimization level](#quantum-optimization-levels) for each specialized circuit. |
| `-fopt-info`, `-fopt-info-missed` | [Explain applied and missed rewrites](#optimization-reports). |
| `-flto`, `-fhost-lto` | [Optimize coherent stages](LogicalLTO.md) and [enable LLVM full LTO](HostLTO.md) independently. |
| `@FILE` | [Read quoted arguments](BuildSystems.md) in place, including for `-###` and `-v`. |
| `qnm`, `qobjdump`, `qsize`, `qstrip` | [Inspect artifacts and prepare a distribution copy](Binutils.md). |
| `profile` | [Collect frequencies or replay a placement comparison](ProfileCost.md). |
| `qar` | [Create, update or list a static library](#quantum-static-libraries) containing `.oq` modules. |
| `-L DIR`, `-lNAME` | Resolve imported modules from `DIR/libNAME.aq`. |
| `qlink` (default) | [Link a native executable](#link-a-standalone-executable) from sources, objects, a mixture of both, or one saved `.llqir` or `.llcir`. |
| `qlink --check-abi` | [Check object compatibility](#check-object-compatibility) and print a JSON report. Use `qlink --abi-profile` to inspect the local inventory. |
| `build` | Choose checked device files. Use `--target all`, `--report PATH` and `--json` to keep the report and manifest. |
| `verify-build` | Reconstruct the selected proposals and recheck a manifest's actual files. |
| `report` | Render a saved build with additional `--path-samples` or `--debug` records. |
| `debug` | Inspect a sampled state, stop at a source event or compare runs with `--diff --jit`. |
| `reduce` | Shrink a failing input while preserving its symptom. Write a separate investigation record. |
| `reproduce` | Recheck a reduced circuit against its investigation record. |
| `verify` | Validate a circuit. With `--target` or `--isa`, perform the same checks as `check-isa`. |
| `compile` | Emit specialized IR, [compile a library to `.oq` or select an entry from an object](#compile-and-reuse-an-object). |
| `inspect` | Report block, gate, measurement and result slot counts and an upper bound on depth. |
| `qjit` | Run JSON inputs on a [version 2 controller](QJIT.md#version-2-control) or a trusted version 1 family. |
| `run` | Execute a circuit. Use `--json` for public bits, measurement history, and sample count. Use `--jit` for LLVM ORC execution. |
| `export` | Write `llq`, `llqir`, `ll`, `qasm`, `qpy`, or explicitly request [CUDA-Q C++](Cudaq.md) with `--to cudaq`. |
| `opt` | The standard order is `--passes fold-phase,fold-rotations,x,cx,ccx,h,y,z,cy,cz,ch,swap,cswap,s,t,merge-rz,fold-nested`. The default skips unavailable rules. Consecutive cancellation passes share one stack and remove nested pairs within a block. Save the trace with `--trace PATH`. |
| `replay` | Check the input, edit locations, original and replacement instructions, and result against the trace at `--trace PATH`. |
| `check-isa` | Check the circuit against `--isa FILE` or `--target ibm-kingston-composer-v1`. |

Exit codes are 0 for success, 1 for failure, and 2 for invalid arguments. An ISA check can return 3 if the available constraints or angle bounds are insufficient. A build, recheck or report preserves an unverified result as 3 unless there is a definite failure. See [status handling](Build.md).

## External formats

### QIR and LLVM

LLVQM emits QIR as LLVM text. It uses the Base Profile for eligible static circuits with terminal measurements and the Adaptive Profile for other circuits. The supported subset includes constant handles, branches, joins, result reads, and ordered output arrays.

The QIR reader charges up to 100,000 units for blocks, operations,
result reads and output entries after resolving reused result addresses.
A second budget charges each operation one unit plus one for each wire and
each character of its angles, up to 4,000,000 units plus twice the source
length. Shared blocks count once. When result addresses are reused, each
lookup also charges one unit per address in its snapshot, even on a cache hit.
The QIR, OpenQASM and QPY readers traverse
sequential feedback rounds with an explicit stack.

On import, LLVQM rounds decimal `double` literals to binary64 and reads hexadecimal literals as 64-bit IEEE 754 bit patterns. It rejects nonfinite angles. The IR stores the exact value of each resulting number, so a decimal angle may gain digits. Lowering an already numeric circuit preserves those values, including when typed qJIT passes the circuit to the CLI.

LLVQM translates imported QIR into the common IR. qJIT generates fresh QIR from the validated circuit, compares its control flow and outputs with the IR, and compiles the C runtime and assembles the module once per run. Each batch uses one `lli --jit-kind=orc` process. The Lean simulator also executes a batch in one kernel process.

For many shots with all measurements at the end, both executors prepare the state once per batch. The JIT groups shots with the same measurement history and samples the remaining wires from their common state. Its fast path also accepts barriers and unconditional jumps. Resets, feedback, gates after a measurement and debugger observations use separate JIT executions of the entry point per shot. The default executor avoids LLVM startup costs on small circuits. Try `--jit` on longer feedback programs.

Typed Lean callers of `QJIT.invoke` and `Prepared.run` locate the executable relative to the compiled LLVQM module. Set `LLVQM_BIN` to the absolute path of the built `llvqm` executable to override discovery or when using a standalone executable without a Lean module search path.

### OpenQASM and device checks

For Kingston, call `kingston.qiskit_bits(program, key)` on each Qiskit
counts key. For example, `"01"` means bit 0 is one on a single two-bit
register. When the caller already has ascending classical bits, use
`kingston.logical_bits(program, raw, order="classical")`. See
[register order and public projection](Native.md#physical-openqasm-30).

OpenQASM import allows up to 100,000 declared qubits and classical bits combined. The 100,000-unit expansion budget charges statements, iterations, generated operations and the individual wires of register-wide measurements, resets and barriers. A second 100,000-unit budget limits the
materialized graph, including branch visits, copied operations and output
entries. A third budget limits its size. Each materialized operation costs one unit plus one for each
wire and each character of its angles. The limit is 4,000,000 units plus twice the source length and 40 for
each unit used in the first budget, so it mainly stops wide operations copied across many branches.
OpenQASM and QPY share the same control-flow builder. It keeps one bit
map and records only the addresses changed by each branch. Decimal literals allow up to 2,048 mantissa digits and a signed exponent of at most four digits with magnitude at most 2,048.

IR limits qubits, output width and measurement storage to 100,000 each.
Measurement IDs range from 0 through 99,999. OpenQASM export rejects
an angle when its constant part or a coefficient is outside the finite
binary64 range. It writes a very small value as an exact decimal such as
`1e-320`, with at most 2,048 digits. When a coefficient theory restricts the domain, supply all bindings with `--bind` so Lean can
check them before export. OpenQASM has no equivalent stage restriction.

OpenQASM export keeps symbolic angle names where possible. The exporter writes `πtheta+π/4` as `πtheta+pi/4`, so `πtheta` and `pitheta` remain distinct. Names outside the supported identifier grammar, keywords, built-ins and gate names such as `input`, `U` and `x` receive unused names such as `llvqm_param_0`. LLVQM restores the original names on import using the `// llvqm.params` comment. If a tool strips the comment, bind the exported names instead.

In LLVQM IR, `U(θ,φ,λ) = P(φ) Ry(θ) P(λ)` and `u3(θ,φ,λ) = exp(−i(θ+φ+λ)/2) U(θ,φ,λ)`. LLVQM retains this phase for compatibility with existing circuits. For example, `u3(π,0,0) = −i U(π,0,0)`. The extra factor leaves standalone measurement probabilities unchanged and becomes a relative phase under control. Use `U` for the Qiskit `UGate` matrix. These conventions describe LLVQM operations. The importer interprets OpenQASM gates according to their source definitions.

LLVQM exports `U`, `u3`, and `cu` as sequences of rotations and phase gates. For `u3`, the Z rotations include the phase contributions from φ and λ. A final `rz(θ)` followed by `p(-θ)` supplies the global phase exp(−iθ/2). This keeps the three angles separate even when a reader combines global phase instructions.

If a parameter uses `q`, `llvqm_internal`, or `llvqm_out`, the exporter adds a numeric suffix to the generated register. For example, when both `q` and `q_1` are parameters, the quantum register becomes `q_2`.

The first command below exports a Bell circuit using the default OpenQASM 3.0 declaration. The second selects OpenQASM 3.1. The final command deliberately checks a physical circuit with an out-of-range angle and returns exit code 1.

```sh
bin/llvqm export examples/bell.llq --target ibm-kingston-composer-v1 -o /tmp/bell.qasm
bin/llvqm export examples/adaptive.llq --qasm-version 3.1 --consumer standard -o /tmp/adaptive31.qasm
bin/llvqm check-isa --target ibm-kingston-composer-v1 examples/physical.qasm
```

When exporting, `--target` decomposes the logical circuit into gates supported by the target. To keep synthesized CX steps separated during subsequent optimization, the Kingston profile places a barrier on just the control and target of each synthesized CX. Other wires can be scheduled independently. Explicit barriers keep their original operands. The `--consumer ibm-composer-v1` option uses ordinary bit arrays. For a static circuit with a one-to-one mapping between measurements and public bits, it stores results directly in the output array.

The exporter emits a shared continuation once after a pair of branches. The pinned Qiskit OpenQASM importer lacks support for `output` declarations and classical assignments. For simple static circuits use `--consumer ibm-composer-v1`. For general readout or feedback use QPY.

Use `check-isa` to check physical wires such as `$0` against device constraints. The `llvqm_isa` version 1 JSON format describes each entry in `instructions` using `name`, `arity`, `parameters`, `operands`, and `bounds`. For a simple logical placement check, you can also use a description such as `{"qubits":2,"gates":{"h":"*","cx":[[0,1]],"measure":"*"}}`.

The physical subset accepts declared, constant-indexed bit destinations and conditions on one previously measured bit. Gate definitions, gate calls named `if_else`, unknown addresses and out-of-bounds indices are rejected. Conditions are checked against the intersection of initialized bits after the two arms.

With a physical target, a logical circuit without placement is unverified (exit 3).
Use `--from qasm` when piping physical OpenQASM to `verify`. A physical check
reports the same JSON on both commands. Plain `verify` still validates only the input.

### Qiskit and QPY

A QPY file must contain one Qiskit circuit with all parameters bound. Import checks the top-level circuit header before loading. Both directions limit the top-level circuit to 100,000 qubits and classical bits combined.

The native CLI reads [QPY](../Driver/QpyRead.lean) directly and writes
[version 13](../Driver/QpyWrite.lean). The Python API uses Qiskit.
On Linux, the Python API loads and converts QPY in a separate process with an address-space limit of 1 GiB or the inherited limit if lower. This includes allocation for nested circuits. A large valid file can also reach this limit. On other platforms only the top-level header is checked before loading. Nested QPY data from an untrusted source can exhaust memory there. Use a memory-limited environment for such files.

The writer assigns private bits densely, even when the IR measurement IDs have gaps. A single block that returns each measurement exactly once measures directly into the requested output order, so Aer can sample terminal measurements in a batch. LLVQM uses `llvqm_internal` for private measurements and `llvqm_out` for public bits. Qiskit displays the highest bit index first within each register. To recover LLVQM order from a counts key, extract the public register and reverse its bit string.

For QPY export, LLVQM decomposes `U`, `u3`, and `cu` into phase gates and Y rotations. Each of the three angles in `u3` contributes a separate global phase of minus half that angle. This keeps small rotations intact and avoids overflow when the sum of finite angles exceeds the binary64 range. Import preserves the exact binary64 value of each QPY angle.

LLVQM stores output names and widths in QASM and QIR comments or QPY metadata. If another tool strips that information, the public bits remain available, but the original register names and boundaries may be lost.

## Python and pass ordering

Start Python from the repository root with `PYTHONPATH=python .venv/bin/python`. The following example merges adjacent Rz rotations, checks that replay produces the same IR, and takes one step in a Gymnasium environment.

```python
from llvqm import load, run, trace, replay
from llvqm.env import PassOrderEnv

ir = load("examples/rotations.llq")
optimized, steps = trace(ir, ["merge-rz"])
assert replay(ir, steps) == optimized
print(run(optimized, [.75], bindings=[("theta", "pi")])["bits"])
env = PassOrderEnv([ir], budget=4)
obs, info = env.reset(seed=38)
obs, reward, stopped, truncated, info = env.step(env.actions.index("merge-rz"))
```

The cost is the total gate count across all blocks, plus twice the number of gates acting on at least two qubits (`multi_qubit`), plus an upper bound on the depth of the longest path. The `two_qubit` field still counts exactly two wires. Within each block, LLVQM tracks time per wire. Barriers synchronize the affected wires. At a branch, the depth calculation uses the larger of the two successor depths.

The reward is the drop in cost for that step. The `stop` action ends the episode. Exhausting the budget truncates it.
Across a mixed corpus, action indices stay fixed. Use
`env.action_space.sample(mask=np.asarray(info["action_mask"], dtype=np.int8))`
with NumPy to sample available actions. An unavailable action consumes a step,
leaves the circuit and trace unchanged, and returns zero reward with the pass
name in `info["unavailable"]`.

The kernel selects rules from the coefficient declaration. For a named
model, `h` and `ch` require a normalized Hadamard witness. Its equation
2h² = 1 suffices for cancellation. The `y`, `cy`, `s`, `t` and `merge-rz`
rules use the phase character, supplied by `phase` or `cyclotomic`.
The other inverse rules use only ring operations. The checks for using a
gate in the source still apply. For example, a T gate also requires
the stated cyclotomic root. Requesting an unavailable pass explicitly
fails even when there is no matching window. Use `p.defaultPasses` in Lean
for the rules supported by the model and `p.safePasses` or
`llvqm.kernel(ir, "passes")` for those available before binding.

`fold-phase` uses `cyclotomic` and `phase`. It sums adjacent `z`, `s`, `sdg`,
`t`, `tdg` and `p` angles on the same wire. It emits a named gate when
available, an exact `p` for other sums, and nothing for a full period.
It handles `cp` with `cz` on the same ordered pair, and combines `gphase`
only with `gphase`. It drops `id`. For example, `t` followed by `t` becomes
`s` and a following `sdg` cancels it.

`fold-rotations` also requires `hadamard` and `half`. It combines rotations
about the same axis with identical wires and controls, including `crx`,
`cry` and `crz`. The period is 4π. A 2π rotation contributes a sign which
can be observed on a controlled branch. Both passes reparse the proposed
gate and check all rational, π and free-parameter terms. The debugger
lists the original instructions for every merged or erased word.

`fold-nested` needs the same laws as `fold-rotations`. It applies both
folding rules and all inverse rules on one stack, so that removing a pair
exposes the gates around it to the next step. One run removes a whole
`U; U⁻¹` whose pairs are nested, such as a QFT followed by its inverse.
Only gates that are adjacent in the instruction list are considered.

Each environment action runs one pass. In a pipeline, a trace records a group of adjacent cancellation passes as one step, with a list in the `pass` field. A single pass still uses a string. Replay accepts both forms. An explicit `merge-rz` ends a group. It adds adjacent Z rotations on each wire and drops exact zero angles, including symbolic sums that cancel. It retains a rotation of 2π because its global phase is −1. If a removal exposes another pair, the preceding cancellation group and rotation pass run again. Each retry appears in the trace.

The `s` and `t` passes recognize a gate and its dagger in either order. The other cancellation passes recognize adjacent identical self-inverse gates. SWAP also accepts reversed operands. Controls retain their order, and no rule crosses a barrier, measurement, reset, other gate or block boundary.

### Mine and replay rewrites across a corpus

```sh
export PYTHONPATH=python
python3 -m llvqm.corpus mine examples/rotations.llq
python3 -m llvqm.corpus rewrite examples/rotations.llq --output /tmp/rewrites.json
python3 -m llvqm.corpus replay examples/rotations.llq --record /tmp/rewrites.json
```

The `mine` command counts adjacent instruction pairs within a block and preserves the order of control and target wires. The `validate-rule` command checks the structure, coefficient requirements, angles, and variable bindings of a proposed JSON rule. Neither mining nor structural validation establishes that a rewrite is sound. Only passes registered in the core can rewrite circuits.
