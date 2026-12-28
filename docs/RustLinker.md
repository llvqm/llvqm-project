# A Rust linker for LLVQM

**Design and implementation · baseline `0c65d74a17e0` (v0.1.3 toolchain).** Keep
`qlink`, `llvqm qlink` and the default `llvqm INPUT…` command. For a host
executable, give a private Rust program the generated translation units,
target and expected executable index. It builds and checks a candidate in
a private directory. The driver alone installs the result.

The [experimental Rust crate](../native/qlink/Cargo.toml) implements
steps 1–3 and the packaging part of step 4. Use `--linker=rust` for QIR and LLQ 2 / LLC 2 executables,
including Lean callbacks, [host LTO](HostLTO.md) and macOS cross-CPU
links. A source build defaults to `--linker=lean`, which executes the
compiler plan directly. The old `--linker=python` spelling selects the same
plan for compatibility. Neither invokes Python. The offline native bundle
defaults to `--linker=rust`. If selected, the helper must be present and
the link must succeed.

## Use the Rust linker

New developer archives include the helper. From the extracted directory
run `bin/qlink --linker=rust examples/parity-v2.llcir -o parity` with
the pinned Lean toolchain on PATH. No Rust installation is needed.

For a source checkout, with Cargo, a built checkout and the
[host prerequisites](Guide.md#link-a-standalone-executable), run the following.

```sh
cargo test --locked --manifest-path native/qlink/Cargo.toml
cargo build --locked --manifest-path native/qlink/Cargo.toml
export PATH="$PWD/bin:$PATH"

# Two QIR parts and their common C host
llvqm -c examples/qlink/Prepare.llq examples/qlink/Read.llq
qlink --linker=rust Prepare.oq Read.oq --stage prep --entry outputPair -o pair
./pair --samples .25,.75

# Portable control data
llvqm --linker=rust examples/first-hit-v2.llqir -o portable

# LLQ 2 with a Lean callback provided by an archive
llvqm -g -c examples/qlink/host/Hit.llq examples/qlink/host/Decide.lean
qar rcs libdecisions.aq Decide.oq
qlink --linker=rust -g -Og -save-temps Hit.oq -L. -ldecisions -o hit
./hit --inputs '{"want":true}' --samples .75,.25 --trace-limit 12

PYTHONPATH=python:tests python3 -m unittest -v test_rust_link
```

Expect `11` from `pair`. The last shot returns `0` after two measurements
and two calls to `decideHit`. Use `-###` to preview the jobs without
running the compiler or writing outputs. When the direct input headers
do not identify the selected dependencies, the preview labels a
representative callback plan. Use `-v` for the actual commands.

In a checkout, the [driver adapter](../Driver/RustLink.lean) looks first for
`.lake/build/bin/llvqm-link` and then for `native/qlink/target/debug/llvqm-link`.
Set `LLVQM_RUST_LINKER` to select a specific helper instead, for example
a release build. A native distribution uses the helper in its own inventory.
The driver never runs Cargo. The helper is only needed
at link time. The [comparison tests](../tests/test_rust_link.py) use the
debug build and check saved intermediates, executable indexes, output
bits, traces, session steps and preservation of existing files on error.

### Build a developer archive

Build on the developer host with Python 3.12, the pinned Lean toolchain,
system build tools and rustup. Rust and its documentation are build
dependencies. The [packaging helper](../ci/linker_bundle.py) builds
the release profile with an explicit native target and the locked crate
graph. Preload the dependencies with `cargo fetch --locked` in
`native/qlink` to build with `CARGO_NET_OFFLINE=true`.

Choose `linux-x86_64`, `macos-arm64` or `macos-x86_64` to match this
machine. The following commands create a local snapshot without claiming
a release commit. Use `--commit "$(git rev-parse HEAD)"` in place of
`--snapshot` for a clean, committed build.

```sh
host=macos-arm64
out=$(mktemp -d)
root=$(python3 -c 'from ci.package import ROOT; print(ROOT)')
pin=$(python3 -c 'import tomllib; print(tomllib.load(open("native/qlink/rust-toolchain.toml","rb"))["toolchain"]["channel"])')
rustup toolchain install "$pin" --profile minimal --component rust-docs
python3 ci/package.py "$out/$root.tar.gz"
python3 ci/linux_bundle.py "$out/$root.tar.gz" --snapshot --platform "$host" --output "$out/bin"
python3 ci/linux_bundle.py "$out/$root.tar.gz" --snapshot --platform "$host" --check "$out/bin/$root-$host.tar.gz"
```

The [bundle recipe](../ci/linux_bundle.py) builds from the extracted
source, checks all payload digests and modes, then tests an installation
under a different path. The macOS archive is for development. Signing
and notarization are deferred. The Linux checker also supports published
archives that predate the Rust helper.

For a standalone installation, keep the extracted directory intact.
For embedding the linker in a matching LLVQM installation, copy every
entry in `BUNDLE.json` under `rustLinker.files`, preserving relative
paths and SHA-256 digests. Give the helper mode 0755 and notices 0644.
The linker has no private Lean tree. Select the helper for the developer
CPU even for a cross-link. The inventory includes the protocol, Rust
version, binary dependencies, host tools, crate versions, checksums and
licenses. Keep the notices with the component.

The private `--link-native` entry point in the Lean executable passes
a staged `llvqm.link/1` request to the adjacent helper. The smoke test
replays a real link with Python and Cargo absent from PATH, then runs
the application alone with an empty PATH. The public commands use Lean
for argument handling, selection and emission. The [distribution tests](NativeDistribution.md)
exercise the public CLI in both native layouts.

### Full LTO and macOS target SDKs

Reuse the objects and library from the previous example. Both LTO flags
are independent. The first command keeps the QIR stages separate. The
second enables logical composition before LLVM optimizes the host code.

```sh
qlink --linker=rust -fhost-lto -save-temps Prepare.oq Read.oq \
  --stage prep --entry outputPair -o pair-lto
qlink --linker=rust -flto -fhost-lto -save-temps Hit.oq -L. -ldecisions -o hit-lto
cat hit-lto.temps/host-lto.json
```

On macOS, use `-arch arm64` or `-arch x86_64` for the target CPU.
The following commands build Intel programs on Apple Silicon. Set
`intel_sdk` to the root of the Intel Lean SDK matching `lean-toolchain`.
QIR uses Clang directly. Version 2 requires `--lean-sdk` when changing
CPU and also accepts it for native builds targeting an older macOS.

```sh
qlink --linker=rust -arch x86_64 -mmacosx-version-min=15.0 -fhost-lto \
  Prepare.oq Read.oq --stage prep --entry outputPair -o pair-intel
qlink --linker=rust -arch x86_64 -mmacosx-version-min=15.0 -fhost-lto \
  --lean-sdk "$intel_sdk" Hit.oq -L. -ldecisions -o hit-intel
```

The [macOS SDK provider](../Driver/ControlSDK.lean) checks the Lean
version, platform and library slices and rebuilds or reuses the LLVQM
runtime for the requested minimum. Rust uses the developer's
`xcrun --sdk macosx clang` with the target headers and archives. The
build never launches a target SDK program or the linked application.
Linux builds target the native CPU. Cross-OS links are unsupported.
For the five build/run routes see the [host matrix](HostMatrix.md).

## Scope

[`bin/qlink`](../bin/qlink) reaches [`Main.lean`](../Main.lean).
The [native driver](../Driver/Native.lean) dispatches to
[`HostLink.lean`](../Driver/HostLink.lean), sharing checked inputs and lowering
with [`-S`](../Driver/Stages.lean). The Python API keeps its own
[adapter](../python/llvqm/rust_link.py). [`native/qlink.c`](../native/qlink.c) runs shots **inside the
generated executable**. Keep that C code and the existing system linkers.

```text
LLVQM driver                Rust llvqm-link              Host tools
  imports and selection
  checker and lowering
  emit C / QIR + index
                    ──────► validate request
                            plan ordered jobs
                            compile units ─────────────► clang / leanc
                            verify QIR aggregate ──────► llvm-link, opt
                            link for target ───────────► compiler driver and ld
                            inspect image and LTO output
  verify candidate ◄─────── program + artifact list
  write debug map, temps,
  program and dependencies
```

| Responsibility | Owner after the change |
| --- | --- |
| Public options, response files, diagnostics, exit status, output conflicts and publication | [Lean driver](../Driver/Native.lean), checked against the [released CLI](NativeCompatibility.md). |
| Source order, `.oq` and `.aq` imports, ABI profiles, entry and stage selection, specialization, callbacks and module initializers | Shared LLVQM frontend. Keep Lean's module reader and the existing object contracts. |
| Checking, binding, logical composition and `-flto`, optimization, numeric lowering, QIR and C emission, debug locations | LLVQM compiler and [checker](Verification.md#separate-checker-executable). |
| Ordered native inputs, compiler and linker arguments, bounded parallel execution, `-fhost-lto`, target runtime selection, executable and LTO product checks | Rust linker. The host toolchain still generates the machine code. |

Only a host executable link and its preview use the helper. Keep `-c`,
`-S` (including host IR emission), `-M`, `--check-abi`, `--abi-profile`,
`qar`, inspection, simulation, JIT and device-file emission independent of
Rust. No change to Qleisli, qlirgo or their process interfaces is needed.

### Why start after specialization?

The same import and ABI checks protect compilation, inspection and linking.
Moving them out of the common path would require two implementations or
make a source-only operation depend on Rust. In particular, keep these
rules in one place.

* Lean resolves module names and freezes external artifacts during
  [preflight](ABI.md#loader-and-migration). The archive reader supplies
  only requested members during the same header walk. Each member's
  `digest` covers all bytes. Importers pin `linkDigest`, which survives
  stripping optional debug data. The native linker never reopens an
  original module by name.
* Only explicit translation units contribute defaults. Lean evaluates
  `--entry` and ordered `--stage` expressions after verification. Saved
  `.llqir` and `.llcir` use the existing data path. A host callback stays
  with its typed Lean definition. A host layout is never portable IR.
* Check the original stage contracts before optimization. Preserve the
  one-time prefix on cyclic control entries and the two independent LTO
  flags. The [logical linking proofs](Verification.md#coherent-linking)
  have no claim about native code generation.

The native CLI emits C, QIR and metadata before launching the helper.
The optional Python implementation uses the same protocol for independent
comparisons.

## Private interface

Build one host executable, `llvqm-link`, from the crate under
`native/qlink/`. The driver starts it once per selected host link.
Its lifetime bounds the build and its child processes. A subprocess lets
the same test fixture drive it from Python and Lean without exposing a
Lean heap object, closure, C ABI or Rust library to either caller.

For a build, the driver creates a fresh directory beside the destination
and uses it as the child's working directory. It writes input bytes once
under `in/`. The helper writes only under `out/` and never receives the
publication path. Send one UTF-8 JSON value on stdin and close the pipe.
The following request specifies a local Linux build. Use the actual
compiler paths and the target in the saved index on the build host.

```json
{
  "schema": "llvqm.link/1",
  "action": "build",
  "target": {"os": "linux", "cpu": "x86_64", "minimum": null},
  "input": {"kind": "qir/1", "parts": 2},
  "hostLto": false,
  "saveTemps": true,
  "verbose": false,
  "tools": {
    "clang": "/opt/llvm/bin/clang",
    "llvmLink": "/opt/llvm/bin/llvm-link",
    "opt": "/opt/llvm/bin/opt"
  }
}
```

* `qir/1` takes `in/host.c` and exactly `parts` files named `in/partN.qir`
  with zero-based, consecutive indices. Count the units **after** logical
  optimization. For the two-part example below, `-flto` changes the count
  from two to one. Require a positive count and preserve numeric order.
* The `control/2` request takes a `portable` boolean and an ordered `units` array of
  logical names matching [`standalone.build`](../python/llvqm/standalone.py).
  Read `in/unitN.c` by position. The last unit is `LLVQMHostMain`.
  A portable link has only that unit. A callback link includes the selected
  modules and their native dependency closure. The driver supplies
  `tools.leanc` and `tools.runtime` (the LLVQM archive). Only portable
  programs may also supply `tools.minimalInit`. The helper checks the
  Lean toolchain in the index against the repository pin and requires
  a distinct output for each host reference. It links the generated
  code without reconstructing callbacks or calling module initializers.
* Both modes take `in/index.json` with the expected
  [`llvqm.executable/1` index](../python/llvqm/executable.py). It is already
  embedded in the generated driver C. Match target, runtime and host LTO
  with the request. Require empty host references for portable and QIR
  links and nonempty ones for callback links. Keep the expected
  value in the parent for an independent comparison.
* For an explicit macOS Lean SDK the control tools are `xcrun`, `sdk`,
  `runtime` and `archives`. The last field is the SDK provider's ordered
  list of static archives. A reduced initializer may appear first for a
  portable entry. The archive paths and SDK root are absolute for builds.
* The driver resolves `LLVM_BIN` to tool paths. With `hostLto: true`
  it passes an optional `LLVQM_LTO_LINKER` override as the top-level
  `ltoLinker` path. Keep the build host distinct from the target.
  On macOS pass `-arch` and `-mmacosx-version-min` through `target` and
  require a matching `--lean-sdk` for cross-CPU control links. Construct
  argument vectors in Rust. Never execute a shell command from a request.
  Reject unknown protocol versions, duplicate keys, inconsistent modes
  and missing units before starting any compiler.
  Preserve original input names for diagnostics only.

For the archived callback above, replace the QIR request's `input` and
`tools` fields with the following values using local absolute paths.

```json
{
  "input": {"kind": "control/2", "portable": false, "units": ["Hit", "Decide", "LLVQMHostMain"]},
  "tools": {"leanc": "/opt/lean/bin/leanc", "runtime": "/src/llvqm/.lake/build/lib/libllvqm_LLVQM.a"}
}
```

On success return one JSON value on stdout. The QIR example request yields
the following response with names relative to `out/`.

```json
{
  "schema": "llvqm.link-result/1",
  "status": "ok",
  "program": "program",
  "artifacts": ["host.bc", "part0.bc", "part1.bc", "linked.bc", "linked.ll", "program.s"]
}
```

With `saveTemps: false` only `out/program` remains and `artifacts` is
empty. For saved control links the parent already holds `units.json`,
`main.lean` and the exact C inputs. With host LTO and saved temps,
control links also return `unitN.bc` in order. Both QIR and control
links then append `host-lto.o` and `host-lto.json` to the artifact list.
A preview returns
`status: "preview"` and the ordered `jobs` array.
Each job contains `phase`, `argv`, `stdin` and `output`. Paths in jobs are
relative to the working directory. The driver supplies tool paths separately
from the generated arguments.

The parent checks the exact expected files for the selected mode, rejects
paths outside the work area and combines retained outputs with its original
inputs and logical snapshots. The protocol is private to one distribution.
It adds no fields to ABI v1, saved IR or the executable index.

## Link plan and failure handling

Separate the pure planner from the executor. Each job records its inputs,
ordered arguments, stdin source, prerequisites and expected outputs.
For `action: "preview"` use symbolic paths and conditional units where
selection is still unknown. Return the plan to the driver for `-###`
without requiring input files, a work directory, a tool probe or a cache
write. For `-v` the driver sets `verbose`. Return a `jobs` array in plan
order on both success and failure. The driver renders it on stderr.

1. **Compile.** Run at most four independent jobs. For QIR use stdin
   for both the C host and the IR so absolute paths stay out of bitcode.
   For control programs preserve `-ffp-contract=off` and the
   [single-unit compile and link](../python/llvqm/host_aot.py) when
   eligible. Wait for all prerequisites and use input order for linking
   and error selection, independent of completion order.
2. **Link.** For QIR, run `llvm-link host.bc part0.bc … -o linked.bc`
   then `opt -passes=verify`. With saved temps, also retain textual
   LLVM IR and assembly. Normally Clang consumes `linked.bc` with
   `-lm`. For control, link the ordered units with the selected LLVQM
   and Lean runtime libraries. Only portable control can use the reduced
   initializer. Leave [SDK archive preparation and caching](HostLink.md#repeated-macos-sdk-links)
   with the SDK provider. Never run tools from the other CPU's SDK.
3. **Host LTO.** When requested, pass individual bitcode files through
   the compiler driver to the target linker. Keep the QIR aggregate for
   verification. Require a real full-LTO object of the correct type and
   CPU even without saved temps. Preserve the [LTO record](HostLTO.md)
   and fail if the requested linker is unavailable.
4. **Verify.** Without running the program, require one read-only index
   in ELF `.llvqm` or Mach-O `__TEXT,__llvqm`. Check section bounds,
   length, checksum, architecture, deployment target and equality with
   the full expected index. During migration use the independent
   `executable.verify` on the staged file as a second check.
5. **Publish.** Only after success may the parent produce the final
   debug companion from the actual executable bytes, validate and publish
   [saved temps](../python/llvqm/driver.py), [replace the executable and
   companion](../python/llvqm/debug_info.py), then install dependency files.
   Preserve existing protection for user-modified temp directories.
   Each rename is separate. There is no multi-file atomicity guarantee.

On failure the helper exits nonzero. The response contains `status: "error"`
and an `error` object with `phase`, zero-based `job`, `toolStatus` and
`diagnostic`. The job number and exit status are nullable. Capture tool streams
separately from protocol stdout. The driver renders the public diagnostic
and exit code. Treat a crash, truncated response, unexpected output or
failed verification as a failed link. Reap outstanding jobs and discard
the private directory. Never retry by evaluating the entry again, disabling
LTO or falling back to Python.

## First implementation test

Run from a built checkout with the [host prerequisites](Guide.md#link-a-standalone-executable).
The current toolchain produces both the fixture and the reference program.

```sh
root=$PWD
work=$(mktemp -d)
(
  set -eu
  cd "$work"
  "$root/bin/llvqm" -c "$root/examples/qlink/Prepare.llq" "$root/examples/qlink/Read.llq"
  "$root/bin/qlink" Prepare.oq Read.oq --stage prep --entry outputPair -save-temps -o pair
  test "$(./pair --samples .25,.75)" = 11
  test "$(./pair --samples .75,.25)" = 00
  mkdir -p candidate/in
  cp pair.temps/host.c pair.temps/part0.qir pair.temps/part1.qir pair.temps/index.json candidate/in/
)
```

Start the helper in `$work/candidate` with the local target and tool
paths. For this fixture the index must report entry `outputPair`, seven
static instructions, no host references and both LTO flags off.
Compare `host.bc`, both part bitcodes and `linked.bc` byte for byte on the
same toolchain. Compare `linked.ll` after dropping the temporary
`ModuleID` line as in [`_host`](../python/llvqm/qlink.py). Compare the
decoded index and both sample results. The final binary can contain
platform-specific signatures and need not be byte-identical.

### Baseline observations

These checks ran on Apple Silicon with the current tools, before any Rust
implementation. The replay started from the saved compilation inputs and
used a fresh output directory.

| Fixture | Observation |
| --- | --- |
| Two-part QIR above | Recompiling C and QIR and relinking matched all four bitcode files, normalized LLVM IR, assembly, the expected index and both samples. |
| [Portable control](../examples/first-hit-v2.llqir) | Relinking just the generated runner with the target libraries reproduced both complete traces for `want=true`, with samples `.25` and `.75,.25`. |
| [Host callback](HostLink.md#link-a-version-2-program) | Relinking `Hit`, `Decide`, `LLVQMHostMain` in that order matched both traces. The second took 12 steps with callbacks at 4 and 9 and returned `0`. |
| [Bell](../examples/qlink/Bell.llq) with `Prepare` and `Read` in `libpair.aq` | The ABI report contained only `Prepare` and `Bell`. Adding `-I.` with a loose `Prepare.oq` made the link fail before native compilation. The existing executable, debug map and temps stayed unchanged. |

## Implementation sequence

1. **QIR replay (implemented).** [Plan](../native/qlink/src/plan.rs)
   the jobs, [execute](../native/qlink/src/execute.rs) them and
   [verify](../native/qlink/src/image.rs) the native image. Compare the
   preview against [`_host_commands`](../python/llvqm/qlink.py).
2. **Driver integration and control (implemented).** The executable branch
   shares `_host_sources` with `-S`. In `standalone.build`, pass the units
   produced by `_driver` after appending the index. Compare against the existing
   [driver](../tests/test_driver.py), [control](../tests/test_standalone.py)
   and [reproducibility](../tests/test_reproducible.py) tests. Inject
   missing tools and child failures with pre-existing outputs.
3. **LTO and targets (implemented).** [Verify the full LTO object and
   record its inputs](../native/qlink/src/lto.rs). Test all four combinations of
   [logical](../tests/test_logical_link.py) and [host LTO](../tests/test_host_lto.py).
   Use the [five build/run pairs](HostMatrix.md) including both macOS
   cross-links. Repeat from unrelated directories with spaces. Verify
   non-link commands with the helper absent.
4. **Distribution (packaging implemented).** The
   [developer archive](#build-a-developer-archive) includes the host helper
   and its component inventory. [macOS signing](https://github.com/llvqm/llvqm-project/issues/213)
   is a separate follow-up.

Before switching defaults, compare repeated runs of the same fixtures.
Time frontend work, transfer and process startup, compilation, native
linking, verification and total wall time separately. Separate cold and
warm SDK caches. The [v0.1.3 measurements](https://github.com/llvqm/llvqm-project/blob/0c65d74a17e0/docs/releases/v0.1.3-toolchain.md)
include work outside Rust's scope. They cannot predict a speedup.
