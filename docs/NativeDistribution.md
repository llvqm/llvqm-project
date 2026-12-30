# Offline native distributions

The [manual workflow](../.github/workflows/native.yml) has separate
development and final installation checks. Only the protected
[Mac workflow](../ci/macos/Distribution.md) signs and notarizes approved
distributions. Neither workflow publishes a release. An Actions artifact
may still be under review even when the four jobs have passed. Use the
authenticated record for the version on
[GitHub Releases](https://github.com/llvqm/llvqm-project/releases).

## Hosts and prerequisites

| Target | Native host | System dependencies |
| --- | --- | --- |
| `linux-x86_64` | Ubuntu 24.04 x86_64, glibc 2.39 | GNU dynamic loader, libc, libm, libdl, pthread, librt, libresolv, libgcc_s, libstdc++, libatomic, libcrypto.so.3 and libz |
| `macos-x86_64` | Intel, macOS 15 or newer | Apple system libraries and frameworks |
| `macos-arm64` | Apple Silicon, macOS 15 or newer | Apple system libraries and frameworks |

Each `BUNDLE.json` lists the actual image dependencies, CPU, search paths
and minimum ABI. The driver and checker contain statically linked Lean
code. The source frontend loads the shared Lean libraries from the same
toolchain as its modules. Sharing this directory across applications saves
the duplicate frontend, libraries, and module files. Keeping the checker
separate preserves its data-only interface.

LLC 1 and LLQ 1 source execution need no compiler, LLVM, Python, network
access, Lake, elan, mathlib or device SDK. Keep both `bin` and the other
directories in the distribution. Check `bin/llvqm --capabilities` for the
driver version, commands, formats, layout, default linker and build identity.
The developer bundle and optional Python library have their own prerequisites.

| Operation | Additional tools |
| --- | --- |
| Run, compile or verify LLC and LLQ, inspect objects, export textual QIR, produce Kingston and Forte files | None |
| Assemble investigations for `reduce` and `reproduce`, generate H2 bitcode | LLVM tools |
| Run ORC, including qJIT and JIT comparisons | LLVM with Clang, system headers and a host linker |
| Emit `-S --stage llvm`, `bitcode` or `asm`, or link a standalone LLQ 1 application | LLVM with Clang and the host C toolchain |
| Link a standalone version 2 application | Matching Lean 4.36.0 `leanc` and native libraries, or a [target SDK](RustLinker.md#full-lto-and-macos-target-sdks) with the macOS build tools |

The runtime frontend is sufficient for source execution. Host linking is
an optional development operation. The included Rust helper runs on the
build host and requires no Cargo at runtime.

## Install v0.1.5 after publication

Use the files attached to the official release. The v0.1.4 candidate
was never released. Its checksums and installation results apply only
to those earlier files.

Verify the signed tag with a trusted release key. Compare the published
`index.json` digest with the one in the signed release record. For your
host, take `packages[host].binding.archiveSha256` from that index as
`expected`. Check the digest before opening the product. The source archive
`llvqm-0.1.5.tar.gz` is identified by `sourceSha256`.

| Host | File | Installed root |
| --- | --- | --- |
| Linux and WSL2 | `llvqm-0.1.5-linux-x86_64-native.tar.gz` | `llvqm-0.1.5-linux-x86_64-native` under the extraction directory |
| Intel | `llvqm-0.1.5-macos-x86_64.pkg` | `/Library/LLVQM/0.1.5/x86_64` |
| Apple Silicon | `llvqm-0.1.5-macos-arm64.pkg` | `/Library/LLVQM/0.1.5/arm64` |

For Linux and WSL2, set `archive` to the filename in the table and use
the checksum and extraction commands below. On a native Mac, use the
package for the machine's architecture. The system installer requires
administrator privileges. Start in the download directory.

```sh
set -e
cpu=$(uname -m)
pkg="llvqm-0.1.5-macos-$cpu.pkg"
printf '%s  %s\n' "$expected" "$pkg" | shasum -a 256 -c -
pkgutil --check-signature "$pkg"
spctl --assess --type install "$pkg"
sudo installer -pkg "$pkg" -target /
root="/Library/LLVQM/0.1.5/$cpu"
"$root/bin/llvqm" --version --json
"$root/bin/llvqm" run "$root/examples/parity.llc"
```

The last command should print `1`. Keep the installed directory together
when relocating. The installer contains no post-install script and
leaves your shell profile unchanged. An unsigned preview or rehearsal
is unsuitable for this procedure.

## Produce and inspect test archives

Use a native build host with Git, Python 3.12, zstd, rustup with the
[locked toolchain](../native/qlink/rust-toolchain.toml) and rust-docs, a
system C toolchain and binutils or Xcode command line tools. Linux also
needs the OpenSSL and zlib development headers. Start from a clean checkout. Select
the host and the exact Lean 4.36.0 archive in [host_sdk.sh](../ci/host_sdk.sh).

```sh
host=linux-x86_64
out=$(mktemp -d)
python3 -B ci/native_bundle.py build --host "$host" --revision "$(git rev-parse HEAD)" \
  --sdk-archive "$LEAN_SDK_ARCHIVE" --output "$out/payload"
```

The builder checks the entire SDK archive before unpacking it. It builds
from the generated source tarball and retains that archive, `record.json`,
`capabilities.json` and the native tarball. The record contains both sizes
in bytes and the SHA-256 values for the archive, manifest, capabilities,
source, common installation and component. Local developers can substitute
`--local-sdk` for `--sdk-archive "$LEAN_SDK_ARCHIVE"` to try the toolchain
selected by Lean. The resulting `sdkArchiveVerified: false` prevents that
build from entering the offline matrix.

Get the expected SHA-256 from the separately authenticated record for
the selected host. For a rehearsal, verify the binding from the trusted
Actions run, including the artifact ID and the hash of `record.json`.
An adjacent checksum file on its own cannot authenticate the download.
Use a fresh, empty destination. From the directory holding the test archive,
set `archive` and `expected` to its file name and expected digest.

```sh
set -e
# On macOS use shasum -a 256 -c - instead of sha256sum -c -
printf '%s  %s\n' "$expected" "$archive" | sha256sum -c -
install_dir=$(mktemp -d)
tar xzf "$archive" -C "$install_dir"
root="$install_dir/${archive%.tar.gz}"
"$root/bin/llvqm" --version --json
"$root/bin/llvqm" run "$root/examples/parity.llc"
```

Run the extraction only after a successful digest check. The parity example
prints `1`. The installation can be moved as a unit. No toolchain discovery
or first-run build is required. Mac test archives and the final stapled
installers have separate records and inventories.

## Check both layouts locally

Save the SHA-256 of `record.json` from the trusted build separately before
moving the payload. Set `record_sha256` to that digest, `revision` to the
full commit and `payload` to the directory holding the four build outputs.
Run the following from the matching checkout on the same kind of host.

```sh
work=$(mktemp -d)
python3 -B ci/native_qualification.py local --artifacts "$payload" \
  --record-sha256 "$record_sha256" --revision "$revision" --output "$work/evidence"
```

The command verifies the archive, relocates the product and exercises
both installation layouts under a temporary directory. It saves the
individual logs, [CLI comparisons](NativeCompatibility.md), manifest,
build record and `report.json`. Local reports use
`llvqm.native-local-test/1` and have no workflow or artifact ID.
The four-job matrix rejects local reports.

## Windows through WSL2

Use an x86_64 Windows host. In PowerShell, follow the
[Microsoft WSL commands](https://learn.microsoft.com/en-us/windows/wsl/basic-commands)
to set up Ubuntu 24.04. Restart Windows if prompted. For an existing
Ubuntu 24.04 installation check its version first.

```powershell
wsl.exe --install -d Ubuntu-24.04
wsl.exe --list --verbose
# Only when conversion from version 1 is needed
wsl.exe --set-version Ubuntu-24.04 2
wsl.exe --list --verbose
wsl.exe -d Ubuntu-24.04 --exec uname -m
```

Require `2` in that distribution's VERSION column and `x86_64` from
`uname`. Inside Ubuntu use the exact `linux-x86_64` archive and recorded
digest from the Linux job. Apply the Linux steps on the Linux filesystem.
Test a mounted file as well.

```sh
dir="/mnt/c/Users/Public/LLVQM inputs"
mkdir -p "$dir"
cp "$root/examples/select.llc" "$dir/select example.llc"
"$root/bin/llvqm" run "$dir/select example.llc"
```

There is no native Windows, MSVC or WSL1 target.

## Embed the same backend

The packaging commands below run on the native host in the matching source
tree. Set `payload` to the directory of verified build outputs and `archive`
to the native tarball file name. Use absolute paths without symlinks.

```sh
stage=$(mktemp -d)
standalone=$(python3 -B ci/native_bundle.py extract "$payload/$archive" \
  --record "$payload/record.json" --output "$stage/unpacked")
python3 -B ci/native_bundle.py check "$standalone"
private=$(python3 -B ci/native_bundle.py embed "$standalone" \
  --distribution "$stage/combined")
python3 -B ci/native_bundle.py check --embedded "$private"
"$private/bin/llvqm" run "$private/examples/select.llc"
```

`combined/lean` holds the common files and Lean notices exactly once.
An existing directory is accepted only if every path, mode, size and
digest agrees with the approved toolchain. `combined/libexec/llvqm`
contains the LLVQM component and its notices. Its manifest changes only
the layout and the relative common directory. Ship the combined tree
without the original tarball or a second SDK. Keep Qleisli and QPTL modules
outside both inventories. Exchange `.llc` and `.llq` files with LLVQM.
An incompatible, extra or missing module is an installation failure.

## Assess the evidence

Build once on [each native runner](https://docs.github.com/en/actions/reference/runners/github-hosted-runners).
The four independent jobs test both layouts after relocation and retain
their logs even if another host fails. For each layout the shell test runs
through a symlink with an empty tool path. The test job also produces
`standalone-cli.json` and `embedded-cli.json` using the 50 offline cases
from the [command comparison](NativeCompatibility.md). Python runs the test
harness outside the installed product. The join step checks each transcript
in order, verifies both backend identities against the manifest and compares
each case with the released reference again. The Windows job starts on
`windows-2025` with [setup-wsl v7.2.0](https://github.com/Vampire/setup-wsl/tree/4c48163d9f981914dd8caa0fc335fe19cca5bff4).
Pin the distribution commit that includes the compiled action entry point
`build/distributions/index.mjs`. On a partial rerun, the matrix uses each
report's original run attempt and job ID.
GitHub [does not guarantee nested virtualization](https://docs.github.com/en/actions/concepts/runners/github-hosted-runners).
If provisioning fails, retain `infrastructure.txt`. On the same trusted
main commit, supply the original build run ID as `previous_run` and
enable `isolated_windows` to use a dedicated `llvqm-wsl2` runner. Restrict
that runner to reviewed workflows. This mode retests all four environments
with the same artifacts. For final checks keep the original signing run
and index digest in `products_run` and `release_sha256` as well.

Review `matrix.json` and the four `report-*` artifacts together. They bind
the source and package digests to workflow runs, job IDs, runner OS and
architecture, both inventories, negative tests, logs and WSL2 evidence.
Send the reviewed Linux archive, digest and both execution reports to
the maintainers of [Qleisli #1422](https://github.com/MGYamada/Qleisli/issues/1422)
and [qlirgo #361](https://github.com/MGYamada/qlirgo/issues/361) at handoff.
Coordinate the shared Lean inventory with
[Qleisli #1423](https://github.com/MGYamada/Qleisli/issues/1423).

An offline pass covers only the recorded bytes. Changes from rebuilding,
relocating binaries, signing or stapling require fresh inventories and
evidence for the final installation. Keep the release decision, authenticated
release record and publication separate from this test workflow.
