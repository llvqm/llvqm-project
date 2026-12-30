# Building and running the same Lean host on three systems

The [host workflow](../.github/workflows/host-matrix.yml) exercises five
developer and execution pairs for [issue 166](https://github.com/llvqm/llvqm-project/issues/166).
Its `host-matrix` artifact contains the compatibility table for that exact
source snapshot in `summary.json` and the five underlying records.
Use a successful run for the revision you intend to test. An unchecked row
or a link without a run cannot establish compatibility.

## Compatibility contract

All rows use the version from [lean-toolchain](../lean-toolchain), Lean 4.36.0,
the SDK built from the same LLVQM sources, `llvqm.abi/1`, `llvqm.oq/1` and
the `control/2` standalone runtime. [Object ABI profiles](ABI.md) are
developer-specific. A library produced on one Mac can be linked on that
same development host for either target. Importing it into a different
Lean installation requires a compatible profile. The target app has no
dependency on a developer SDK.

| Developer | Run on | Target runtime and minimum | Builder uses |
| --- | --- | --- | --- |
| Apple Silicon | Apple Silicon | arm64 macOS 15.0 | Native Lean SDK |
| Apple Silicon | Intel Mac | x86_64 macOS 15.0 | Intel Lean SDK |
| Intel Mac | Intel Mac | x86_64 macOS 15.0 | Native Lean SDK |
| Intel Mac | Apple Silicon | arm64 macOS 15.0 | Apple Silicon Lean SDK |
| Linux x86_64 | Linux x86_64 | x86_64 ELF, recorded glibc requirement | Native `leanc` |

The macOS minimum is a deployment target verified from the load commands.
Each record identifies the actual OS release that ran the program. For
Linux, `image.glibc` is the highest numeric GLIBC version referenced by
the executable. It cannot establish the oldest compatible distribution.
See `image.shared` for direct dependencies, `image.interpreter` for the
loader and `runtime.libraries` for the SDK archive digests. The build and
execution CPU are independent of the quantum device selected by `-march`.

## Reproduce the build

Use Python 3.12, the [standalone link dependencies](HostLink.md) and the same
source files on each machine. On macOS install the command line tools and
unpack the Lean distribution for the other CPU into `other_sdk`. This
directory must contain the target `include/lean/version.h` and static
libraries. [The CI helper](../ci/host_sdk.sh) gives the exact release file
names and SHA-256 values. The target SDK's tools are never launched.
From the project root use a new output directory for each run.

```sh
lake build
lake build LLVQM:static
python3 ci/check_hosts.py build --cross-sdk "$other_sdk" --output transfers
```

On Linux omit `--cross-sdk "$other_sdk"`. A Mac can also omit this option
for its native row only. On both Mac routes the script explicitly supplies
`--lean-sdk`, even for the native CPU. This selects runtime objects built
for the requested deployment target. A prebuilt archive targeting a newer
OS cannot be linked unchanged into a program targeting an older one.

To exercise the [Rust linker](RustLinker.md#use-the-rust-linker), build
the helper and add `--linker rust` to `ci/check_hosts.py build`. The
manual workflow also accepts `linker: rust` and builds the helper on
each developer host. The default is `lean`. Current runs record the direct
compiler plan as `lean` even when the old `--linker python` option is
given to the harness. Reconciliation preserves historical Python records
and rejects a mixture of linkers across the five routes.

Each output directory such as `transfers/macos-arm64-to-macos-x86_64`
contains `build.json` and 14 compressed programs. The manifest records
the source digest, SDK profile, compiler, target, linker, clean source
directories, hashes of inputs and generated stages, link times, file sizes,
byte differences and retained indices. The link time is wall time for one
`qlink` invocation, including validation, any runtime rebuild and the final
link. The 13 host links use `-v -g -save-temps`. The portable link uses
`-v -O1 -fhost-lto`. Times from CI are descriptive measurements.

For each macOS LTO setting, `first` disables the [SDK cache](HostLink.md#repeated-macos-sdk-links)
to provide an independently rebuilt reference. `second` uses fresh application
inputs with the cache enabled. It can populate missing SDK objects. `reuse`
and `objects` must reuse the entire SDK runtime. The `runtimeObjects` field
records the two counts from the driver. It is `null` on Linux, which links
the native Lake archive. Compare rows with the same settings and check
the counts before comparing timings.

### One representative link

[Main.llq](../examples/qlink/matrix/Main.llq) imports [Feedback.llq](../examples/qlink/matrix/Feedback.llq)
which imports [Decision.lean](../examples/qlink/matrix/Decision.lean).
Run this example with `bin` on PATH.

```sh
src="$PWD/examples/qlink/matrix"
work=$(mktemp -d)
(
  cd "$work" || exit 1
  llvqm -g -c "$src/Main.llq" "$src/Feedback.llq" "$src/Decision.lean"
  qar rcs libFeedback.aq Feedback.oq Decision.oq
  mkdir -p moved/lib
  cp libFeedback.aq moved/lib/
  cp Main.oq moved/
  cd moved || exit 1
  qlink --check-abi Main.oq -Llib -lFeedback
  llvqm -S -O1 -g Main.oq -Llib -lFeedback --entry 'retry (input Bool "want")' -o retry.llqir
  qlink -O1 -g -flto -fhost-lto -save-temps Main.oq -Llib -lFeedback --stage preparePair -o app
  qobjdump --json app
  ./app --inputs '{"keep":false}' --samples .25,.9
)
```

The portable `retry` entry emits an LLQIR 2 loop with no host call.
The other entry calls `Decision.agrees` and `differs` in order. Both
functions have the same type and opposite results on identical arguments.
For `keep=true` the output strings are `000` and `110` for the sample
sequences `.75,.1` and `.25,.9`. For `keep=false` they are `011` and `101`.
In each case the last bit indicates whether the two measured bits differ.

## Reproduce the target run

Transfer the matching directory to the target. Use only trusted builds.
The harness checks each file before starting it, then executes it alone
in a fresh directory with an empty PATH and a private HOME. Both measurement
paths and both `keep` values run continuously and with a stop after every
instruction. The ordered gate, host, measurement and branch events,
sample consumption, result bits and resumed prefixes are checked.

From the same source snapshot on macOS run the following. Do not install
Lean on a fresh execution runner. The harness uses macOS `sandbox-exec`
to deny network access and reads from the checkout and developer tools.
The policy includes every installed `/Applications/Xcode*.app` and the
resolved location of each blocked path. Before launching the first program
the harness checks an allowed read, then checks a file under every existing
rule outside and inside the sandbox. It checks the directory itself if
there are no regular files. A missing denial stops the run.

```sh
python3 ci/check_hosts.py run transfer --output macos-arm64-to-macos-x86_64.json
```

On Linux use a new network namespace as a non-root user. The Ubuntu CI
runner starts the namespace and drops privileges before running the
Python harness or the program.

```sh
sudo unshare --net -- setpriv --reuid="$(id -u)" --regid="$(id -g)" --clear-groups \
  /usr/bin/python3 ci/check_hosts.py run transfer --output linux-x86_64-to-linux-x86_64.json
```

For local development `run --local-smoke` checks behavior with an empty PATH
without claiming network isolation. It cannot supply a passing matrix row.
Save the five execution records in one directory. From a checkout of their
revision, compare them without running any program or contacting a service.

```sh
python3 ci/check_hosts.py check records/*-to-*.json --output summary.json
```

## Reading the evidence

- Each route uses `-O1` and the four combinations of logical LTO (`L`) and
  host LTO (`H`). `L1H0` means `-flto -fno-host-lto`. Each pair starts
  from two independent absolute paths. The builder compares the actual
  bytes of all three `.oq` files, the archive, their generated C, the
  runner C, saved portable IR and its debug map, host layouts, optimizer
  records and any LLVM bitcode inputs. Absolute paths are kept in the
  measurement record, outside the inputs being compared.
- One additional set of inputs is compiled per developer host. `reuse`
  links the same consumer and archive in all settings and on both Mac
  targets. `objects` uses the three individual objects. The original
  files must keep their bytes, inode and modification time. Every row
  checks for transitive implementation drift. With both SDKs present
  the tests also supply a wrong version header and an actual archive for
  the opposite CPU. Existing output must survive each rejection.
- The five routes give 40 clean builds, 20 archive relinks and 5 raw-object
  links. Logical LTO removes a pair of CX gates and reduces the static
  instruction count from 11 to 9. Changing host LTO alone must preserve
  logical instructions, stops and call order. The retained index, target
  requirements and dynamic results must match across repeated builds.
  `comparisons` counts differing bytes in the final programs, identifies
  recognized metadata regions and leaves unexplained bytes unattributed.
  Final executable bytes can vary. A debug companion includes the digest
  of its own executable and is checked against that executable.
- Each route also selects `retry (input Bool "want")` from the same
  compiled archive. The build checks the choice of driver and SDK
  initializer. The target runs this portable program in isolation with
  two measurement draws, then repeats it with ten one-step resumptions.
  The five final traces must agree.

## Distribution scope

The v0.1.3 release candidates are the source archive and the supplementary
Linux x86_64 bundle. The Mac rows above test building, linking and running
standalone programs. They do not qualify a macOS installer.

Version 0.1.4 was skipped. Repeat the [Developer ID signing and
notarization checks](https://github.com/llvqm/llvqm-project/issues/213)
on the v0.1.5 packages. [Issue 209](https://github.com/llvqm/llvqm-project/issues/209)
tracks the distribution tests for three packages in four environments.
Apple Silicon and Intel Mac each run their native package. Linux x86_64
and WSL2 on Windows x86_64 must use the *same* Linux archive and SHA-256.
The standalone programs transferred here are test inputs for issue 166.
[The four GCC tasks](GCC.md) use a separate workload.
