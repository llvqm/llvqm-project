# LLVM link-time optimization for native executables

Use `-fhost-lto` on the final `llvqm` or `qlink` command to ask LLVM to
optimize the host code across translation units. Use `-flto` for the
separate optimization of the logical quantum program across stages.
Each option defaults to off. The last setting for each wins independently,
including `-fno-host-lto` and `-fno-lto`. You can reuse the same
`.oq` and `.aq` inputs for all four settings.

The same flags work with the [Rust linker](RustLinker.md#full-lto-and-macos-target-sdks).
Build the helper once and add `--linker=rust` to the final link command.

| Flags at executable link | Logical optimization boundary | Host inputs to LLVM full LTO |
| --- | --- | --- |
| Neither | Within each stage | None |
| `-flto` | Across compatible stages | None |
| `-fhost-lto` | Within each stage | Runtime driver and each selected part |
| `-flto -fhost-lto` | Across compatible stages | Runtime driver and selected merged program |

The logical optimization level still controls which gate rewrites can run.
For example, `-Og -fhost-lto` keeps the original IR stops in order and
optimizes the native implementation. Add `-g` for source locations.
Use host LTO only for native executable links. Omit it for device files,
intermediate output and compile-only steps.

## Link a program with a Lean host

Start in a built source tree. This example uses the trusted
[measurement loop](../examples/qlink/host/Hit.llq) and its
[Lean helper](../examples/qlink/host/Decide.lean).

```sh
export PATH="$PWD/bin:$PATH"
src="$PWD/examples/qlink/host"
work=$(mktemp -d)
(
  cd "$work" || exit 1
  llvqm -g -c "$src/Hit.llq" "$src/Decide.lean"
  qar rcs libdecisions.aq Decide.oq
  qlink -### -Og -g -fhost-lto Hit.oq -L. -ldecisions -o hit
  qlink -v -Og -g -fhost-lto -save-temps Hit.oq -L. -ldecisions -o hit
  ./hit --inputs '{"want":true}' --samples .75,.25 --trace-limit 12
  cat hit.temps/host-lto.json
)
```

The trace ends with result `0` after twelve steps. The two measurements
occur at indices 2 and 7, and the two host calls at indices 4 and 9.
The `host-lto full` line in both plans names `Hit`, `Decide` and
`LLVQMHostMain`. The generated driver initializes the selected modules.
When a version 2 entry uses only portable data, the driver is the sole
LTO input, even if the same library also defines host functions.

`-###` reads direct object indexes without evaluating the entry or opening
an archive. For source inputs and unresolved entries it shows a placeholder
for the conditional user units. Use `-v` to see the actual selection,
compiler arguments and the `host-lto verified` line after the target linker
has produced a native object.

## Inspect the link

For version 1 the driver compiles `host.c` and each `partN.qir` separately.
For version 2 it compiles the generated C of selected Lean modules and
the runner. The native linker receives the individual bitcode files with
LLVM full LTO enabled. Machine-code SDK archives stay native.
Every build checks the target and object type of the linker's native LTO
product before publishing the executable. The
[embedded index](HostLink.md) retains the two optimization settings as
`optimization.lto` and `optimization.hostLto`.

With `-save-temps`, the `OUTPUT.temps` directory also contains

| File | Meaning |
| --- | --- |
| `host-lto.json` | Target, ordered bitcode input names and modules, output name and SHA-256 digests |
| `host.bc`, `partN.bc` | Version 1 bitcode files passed to the native linker |
| `unitN.bc` | Version 2 bitcode files in the same order as `units.json` |
| `host-lto.o` | Native object emitted by LLVM during the link |

Version 1 also retains `linked.bc`, `linked.ll` and `program.s` for
inspection. These are derived from the aggregate verified by `opt`
before final linking. The linker output in `host-lto.o` shows the actual
code after full LTO. For host-dependent version 2 inputs the
`*.host.json` snapshots support comparisons of logical instructions
and stops. They cannot be executed as portable IR.

## Target tools

Use the [native prerequisites](HostLink.md#link-a-version-2-program).
On macOS, the matching Clang and linker must support LLVM full LTO.
Version 2 uses the pinned `leanc` by default and the system Clang with
the selected target SDK for [cross-linking](HostLink.md).
On Linux, install the LLD matching the system LLVM installation for
version 1, for example `lld-18` with `clang-18` on Ubuntu 24.04.
Version 2 uses the Lean toolchain's LLD.

To select a particular compatible linker, set `LLVQM_LTO_LINKER` to its
absolute path. An unavailable compiler, unsupported linker or missing LTO
product stops the build before replacing an existing executable. Install
the matching tools or explicitly link with `-fno-host-lto`.
