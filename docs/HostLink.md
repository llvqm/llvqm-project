# Separate compilation and native Lean hosts

For the five full build and execution routes, see the [host matrix](HostMatrix.md).
The initial A and B experiments below describe the earlier development environment.

[Issue #166](https://github.com/llvqm/llvqm-project/issues/166) starts with
two build checks. Both language versions now use [ABI v1](ABI.md) and the
[common object format](Objects.md). The public driver uses the native linking
mechanism exercised by the two build checks below.

For native and macOS cross-CPU builds, add `--linker=rust` to the link command after
[building the experimental Rust linker](RustLinker.md#use-the-rust-linker).
Both linkers share the same entry selection, Lean callbacks, initializers
and output formats. The default remains `--linker=python`.

## Link a version 2 program

Use `lake build` from the source root, then put `bin` on `PATH`. Link with
the pinned Lean toolchain, including `leanc` and a system C toolchain.
Only use trusted Lean sources, objects, libraries and entry expressions.
Module initialization and host functions can run arbitrary code.

```sh
export PATH="$PWD/bin:$PATH"
llvqm -g -c examples/qlink/host/Hit.llq examples/qlink/host/Decide.lean
qar rcs libdecisions.aq Decide.oq
qlink -g -Og -save-temps Hit.oq -L. -ldecisions -o hit
./hit --inputs '{"want":true}' --samples .75,.25
printf '2\n1\n1\n1\n2\n1\n1\n1\n2\n' | \
  ./hit --inputs '{"want":true}' --samples .75,.25 --session --trace-limit 12 > hit.jsonl
llvqm debug hit --events hit.jsonl --break host --occurrence 2
```

The first run prints `0`. The second stops before and after both measurements
and both calls to `decideHit`. Its last line reports two draws and twelve
steps, with measurements at indices 2 and 7 and calls at 4 and 9. Each line
of session input gives an additional step count. The process keeps the
live shot between lines. Use `--max-steps N` instead of `--session` to exit
with status 3 if a run has not finished in `N` steps. A shot with no limit
can run forever.

Run `./hit --help` or `./hit -h` to list the options. A quantum executable
can reuse its plan for a batch, for example
`./hit --inputs '{"want":true}' --seed 0 --shots 6`. Each shot starts from
a fresh state and uses the same zero-based stream index as `llvqm run`.
The executable prints one result per line, or one JSON record per line
with `--json`. Trace and step limits apply per shot. The first unsuccessful
shot stops the batch. Use `--samples` for one shot and omit `--shots` in
an interactive `--session`.

`llvqm examples/qlink/host/Hit.llq examples/qlink/host/Decide.lean -o hit`
and `qlink Hit.oq Decide.oq -o hit` select the same program. Use `--entry`
to specialize another definition. The linker verifies the object and its
imports, then reconstructs the selection from typed descriptors and the
checked arguments. For [compiled selections](Objects.md#entry-selection-at-link-time)
the linker can use the [host main](../LLVQM/Control/HostMain.lean) generated
by Lake. Lean supplies each control definition's mangled symbol. The
linker matches these against the defining modules' generated C and calls
their initializers in import order. Each definition supplies its own
callbacks. Shared dependencies initialize once. A bare `.olean` can supply
type information, but a native dependency needs its generated C. Rebuild
that module and its users with `llvqm -c` if the link reports missing code.

For a portable entry, including one in a module with unused host calls,
the driver embeds the checked data. No user code or user initializer is
linked. A single saved `.llcir` or `.llqir` works as input too. The selected
program's original angles and capacity are checked before optimization.
`lake build` generates the [portable main](../LLVQM/Control/PortableMain.lean)
once. The linker combines its C code with the UTF-8 data for this entry,
its bindings and the qubit limit. A saved version 2 graph therefore needs
no Lean source elaboration at link time. Where the target Lean SDK provides
`libinitialize_minimal.a`, the linker uses its reduced initializer for
this closed driver. This avoids retaining the full compiler in a portable
executable. Programs that call Lean functions retain the full initializer.

For either driver, `-v` prints `qlink embed` and the chosen C file.
An SDK missing a generated main, an unfamiliar symbol layout or a host
selection requiring general elaboration uses the original `lean --stdin`
path. With `-save-temps`, `main.lean` is equivalent source for inspection.
The `unit*.c` files are the actual compilation inputs, including the
entry-specific configuration and retained executable index.

The driver compiles up to four independent C or QIR inputs concurrently.
The final link waits for their completion and uses the original input order.
The driver can also prepend [coherent stages](LogicalLTO.md) to the
entry. Use [`-fhost-lto`](HostLTO.md) to optimize the generated native
units together, independently of the logical optimizer.
Host calls remain attached to the original Lean values across gate edits.
An internal `*.host.json` file from `-save-temps` describes instruction
positions and opaque calls. It cannot be loaded as portable IR.

Copy only the executable to a compatible machine. It uses the target
system libraries without an SDK, Lean installation or Python interpreter.
The small read-only index in both version 1 and version 2 programs records
the CPU, OS, minimum macOS version where applicable, ABI, entry, host
references, optimization settings and static instruction count. Read it
offline from a checkout without executing the file.

```sh
qobjdump --json hit
```

Compare the [reported index](Binutils.md) with `hit.temps/index.json`. The index is present even
with `-g0`. Source paths and detailed changes belong in the optional
[debug companion](Debugging.md#version-2-stops). Checksums detect damage
and mismatched files. They do not authenticate the producer.

On macOS, `-arch arm64` or `-arch x86_64` selects the host CPU. A version 2
cross link needs the matching distribution of Lean 4.36.0. The driver checks
its headers and library slices and builds the LLVQM runtime from Lake's C
inputs using the target compiler. Use the same `.oq` and `.aq` inputs as
for the native link. For example on Apple Silicon with the Intel distribution
unpacked into `$intel_sdk`, run the following command.

```sh
qlink Hit.oq -L. -ldecisions -arch x86_64 --lean-sdk "$intel_sdk" \
  -mmacosx-version-min=15.0 -o hit-intel
```

The deployment target defaults to `MACOSX_DEPLOYMENT_TARGET` or the build
host's macOS version. The linker checks the resulting binary header
against the requested target before replacing an existing output.
Generating a binary does not establish that it runs on the oldest OS
named in the header. Linux uses the native toolchain.

### Repeated macOS SDK links

With `--lean-sdk`, `-v` reports how many LLVQM runtime objects were reused
and compiled. The cache under `.lake/build/llvqm-macos-<cpu>` stores one
entry per archive member. Each link reads the Lake response file, checks
the target libraries and preprocesses the runtime with the selected
compiler. Reuse requires matching preprocessed bytes, compiler identity,
Lean toolchain, SDK path, target and flags, including the deployment target.
The linker verifies the stored object's SHA-256 before copying it into a
private build directory. It always assembles the selected archive anew.
For a portable link, the linker can restrict the archive to the import
closure recorded by Lake in `PortableMain.setup.json`. It keeps the
original member order and cache slots. Missing or incompatible dependency
information selects the complete runtime.

Only this SDK runtime uses the object cache. The linker still checks
`.oq` and `.aq` inputs and compiles the selected user units and driver.
Missing or damaged entries trigger compilation. A read-only SDK can link
without writing the cache. Set `LLVQM_MACOS_CACHE=0` for a full rebuild
that neither reads nor updates the cache. `-###` previews the plan without
probing the compiler or filling the cache.

## A · Check the split build

Run from a source checkout with [the native tools](Guide.md#link-a-standalone-executable).

```sh
lake build
export PATH="$PWD/bin:$PATH"
src="$PWD/examples/qlink"
work="$(mktemp -d)"
(
  cd "$work" || exit 1
  llvqm "$src/Bell.llq" "$src/Prepare.llq" -o main-first
  llvqm "$src/Prepare.llq" "$src/Bell.llq" -o lib-first
  llvqm -c -MD "$src/Bell.llq" "$src/Prepare.llq"
  qlink Bell.oq Prepare.oq --entry bell -o split
  for app in main-first lib-first split
  do
    "./$app" --samples .25,.75
    "./$app" --samples .75,.25
  done
)
```

All three builds printed `11` and `00`, in that order. The
[driver tests](../tests/test_driver.py) also check that `-###` creates no
outputs and failed builds preserve existing files. On
[levels.llq](../examples/levels.llq) the default and `-O0` IR were byte
identical. The gate counts for `-O0` through `-O3` were 7, 5, 4 and 2.
The [separate checker](Verification.md#separate-checker-executable)
validates the [wire grouping](Verification.md#gate-reordering-at--o3)
used at `-O3`. The driver selects among the accepted proposals.

## B · Transfer a trusted Lean host

[Hit.llq](../examples/qlink/host/Hit.llq) measures a qubit repeatedly and
calls [`decideHit`](../examples/qlink/host/Decide.lean) after each draw.
Use Python 3.12 and the Lean toolchain in `lean-toolchain`. Run these commands
from the project root. The internal Python interface accepts one version 2
source with a `#run` and its local, top-level Lean helper modules.

```sh
lake build
lake build LLVQM:static
export PYTHONPATH="$PWD/python"
work="$(mktemp -d)"
python3 - "$work" <<'PY'
from pathlib import Path
import sys
from llvqm import host_aot

src = Path("examples/qlink/host")
host_aot.generate(src/"Hit.llq", [src/"Decide.lean"], Path(sys.argv[1])/"units")
PY
```

The `units` directory contains `modules.json` and three C files for the
helper, consumer and single driver. Copy this directory to the link
environment. The linker needs the matching Lean toolchain and the target
LLVQM runtime. It does not read the original application sources or their
`.olean` files. Treat these inputs as executable code. The hashes detect a
damaged transfer and give no assurance of authorship.

```sh
python3 - "$work" <<'PY'
from pathlib import Path
import sys
from llvqm import host_aot

root = Path(sys.argv[1])
host_aot.link(root/"units", root/"hit")
PY
env -i "$work/hit" --inputs '{"want":true}' --samples .75,.25
env -i "$work/hit" --inputs '{"want":true}' --samples .25
printf '2\n1\n1\n1\n2\n1\n1\n1\n2\n' | env -i "$work/hit" \
  --inputs '{"want":true}' --samples .75,.25 --trace-limit 12 --session
```

The first two runs printed `0` and `1`. The session ended after 12 steps
with `bits=[false]` and two draws. Measurements occurred at zero-based
event indices 2 and 7, and host calls at 4 and 9. The final observation,
including the trace, equalled the uninterrupted run. The
[native tests](../tests/test_host_aot.py) delete the original application
tree before linking, copy just the executable to the run directory and
empty the executable search path. A diamond import checks that the shared
module initializes once per process. The same tests exercise
[host-v2.llc](../examples/host-v2.llc) with 25, 29 and 2⁸⁰ + 2.

## Link inputs for the object format

* The source frontend emits a module-specific `Hit.controlProgram` with its
  closed Lean values. The generated driver is the sole owner of `main`.
  Lean initializes imports before their users. For the example the user
  order is `Decide`, `Hit`, `LLVQMHostMain`.
* The observed C references include `initialize_Decide`, `l_decideHit___boxed`,
  `initialize_Hit`, `l_Hit_controlProgram___redArg` and the LLVQM frontend
  and standalone initializers. These spellings are compiler details.
  Keep module, declaration, type and dependency identities in the object
  design. The compiler resolves the Lean name in its original scope.
* Changing only equality to inequality in `Decide` preserved its type and
  changed the output for `.75,.25` from `0` to `1`. Two clean builds of the
  original example in different directories produced identical bytes for
  all three C files and the dependency record. This observation covers
  this fixture and toolchain. The full reproducibility matrix remains open.
* The program lowers the selected declaration on startup and executes
  [the existing interpreter](../LLVQM/Control/Interpreter.lean) with the
  Lean runtime linked in. A callback stays outside portable IR and the
  [device export path](ClassicalControl.md#direct-export). The native
  checks exercise compiled code. The Lean audit covers the stated
  [semantic results](Verification.md#general-classical-control).

## Mac target check

Use the same `units` directory for both architectures. Set `intel_sdk` to
the unpacked Intel [Lean 4.36.0 distribution](https://github.com/leanprover/lean4/releases/tag/v4.36.0).
On an Intel build host use its native prefix for `--arch x86_64` and the
unpacked Apple Silicon SDK for `--arch arm64`.

```sh
python3 ci/check_host_macos.py "$work/units" --sdk "$(lean --print-prefix)" \
  --arch arm64 --min-macos 15.0 -o "$work/hit-arm64"
python3 ci/check_host_macos.py "$work/units" --sdk "$intel_sdk" \
  --arch x86_64 --min-macos 15.0 -o "$work/hit-x86_64"
```

[The check](../ci/check_host_macos.py) rebuilds the LLVQM target archive
from the generated C listed by `lake build LLVQM:static`. It checks SDK
version, CPU slices, deployment target and dynamic dependencies before
publishing the executable. The JSON result lists the archive names and
file size. In addition to `libllvqm_LLVQM.a`, the link uses the target
archives for `leancpp`, `Init`, `Std`, `Lean`, `leanrt`, `cadical`, `Lake`,
`LeanExport`, `gmp`, `uv`, `ssl` and `crypto`. Both outputs depend dynamically
on the system `libc++.1.dylib` and `libSystem.B.dylib` only.

The macOS 13.0 trial reported that `libgmp.a` and `libuv.a` require 15.0.
The probe treats linker warnings as errors. A wrong CPU, missing SDK or
incompatible deployment target left the previous output intact.

## Evidence and remaining runs

The check used the working tree based on `04b1ce6`, including the control
changes and the split-build work from the `780216c` worktree. The host ran
macOS 27.3.1 on Apple Silicon, Lean 4.36.0 (`611c117`), Python 3.12.16,
LLVM 23.1.7 for version 1 and Apple clang 21.0.0 with the macOS 27.3 SDK
for the explicit Mac links. The deployment version in a binary is distinct
from the OS version used for testing.

| Build host | Target | Result for the two-module example | Remaining check |
| --- | --- | --- | --- |
| Apple Silicon | Apple Silicon | Linked at 15.0, 107,833,904 bytes. Ran on 27.3.1. | Isolated target and oldest supported OS |
| Apple Silicon | Intel Mac | Linked at 15.0, 115,482,024 bytes. CPU and imports checked. | Run the transferred file on Intel hardware |
| Intel Mac | Intel Mac | Build host unavailable | Repeat both steps with the Intel SDK |
| Intel Mac | Apple Silicon | Build host unavailable | Repeat with the arm64 SDK and run on Apple Silicon |
| Linux x86_64 | Linux x86_64 | Build host unavailable | Run `ci/check.sh native` on x86_64 Linux and inspect `ldd` and the required glibc versions |

Repeat the fixed-sample commands on each target with the executable alone.
The deployment matrix, LTO combinations and isolated target runs belong
to the later integration checks. No version 2 ABI guarantee follows from
these experiments.
