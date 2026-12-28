# Compiled modules and entry selection

Use a trusted Lean and LLVQM installation to build and consume `.oq` modules.
Each file retains the definitions, types, deferred entries and generated C
of one translation unit. `qar` packages the same files in an indexed `.aq`.
The source language determines the IR version. The object format is shared
by LLC 1, LLQ 1, LLC 2, LLQ 2 and their Lean helper modules.

## Link without the sources

Run from a checkout after `lake build` with `bin` on your path.

```sh
export PATH="$PWD/bin:$PATH"
llvqm -c examples/qlink/Bell.llq examples/qlink/Prepare.llq
llvqm Bell.oq Prepare.oq -o forward
qlink Prepare.oq Bell.oq -o reverse
./forward --samples .25,.75
./reverse --samples .25,.75
```

Both applications print `11`. Either input can instead be its original
source. The compiler orders the imports, including a compiled consumer's
dependency on a source being built now. A source replacing an imported
object must reproduce its recorded link identity. Pass `--root DIR` to keep
hierarchical module names. For a single `-c` input, `-o DIR/Name.oq` selects
the output name. For multiple inputs the outputs use the input basenames
in the working directory.

- `-c` elaborates each `#run` and `#circuit` with the surrounding private
  definitions, notation, instances and configuration. It saves a typed
  function and the original range for each selection. A library can have
  zero, one or several defaults. None runs during object creation.
- A normal link counts defaults only in explicitly named inputs. Exactly
  one wins in either order. Modules reached through `import`, `-I` or
  `-L/-l` can supply definitions without competing for the entry.
- For zero defaults, add an entry or pass `--entry EXPR`. For several, the
  diagnostic lists modules and ranges. Pass `--entry` or supply dependencies
  via the search path. An override uses public names in the importing scope
  and leaves all defaults unevaluated.
- `-S` can also emit each source's own result for a source-only batch.
  `-S` with objects uses the linked selection. A single `--entry` overrides
  the batch. Use `-o -` to print one result. `-### -S` reads the indices of
  directly named objects to preview the output name without executing an
  entry or opening a library. Defaults in source files remain conditional
  until the sources have been elaborated.

## Entry selection at link time

Run `qlink -v` to see which selection steps ran. `-###` describes the
possible steps without running a selection. Neither optimization stores
evaluation results between invocations.

- For LLQ 1, `shared Lean import` means the explicitly named `Circuit`
  stages and final entry use one Lean import. Each runs in order, with
  its own IR, source locations and independent checker invocation. A
  failed selection stops the sequence. General Lean expressions and
  modules with initializers keep their individual imports.
- For LLC 2 and LLQ 2, `selected compiled entry` means the driver read
  the typed definitions from the verified, frozen objects. It recognizes
  a compiled `#run` or a direct control name with literal `Nat`, `Bool`
  and typed input arguments. The same rule applies to `--stage`. The
  [reader](../LLVQM/Control/ObjectEntry.lean) accepts standard instance
  dictionaries and lowers with the ordinary Lean control lowerer. The
  driver still cross-checks the selected entry and host call graph.
  Portable IR goes through `llvqm-checker`.
- Computed arguments, custom instances, external `.olean` dependencies
  and unfamiliar module extensions can require the full Lean frontend.
  The driver uses that path for diagnostics if the shorter selection
  cannot lower the program. Live host execution loads the actual functions.

## Choose a control program

```sh
llvqm -c examples/parity.llc examples/parity-v2.llc
llvqm -S parity.oq
llvqm -S parity-v2.oq
llvqm run parity.oq
llvqm run parity-v2.oq --inputs '{"n":"6"}'
llvqm run parity-v2.oq --inputs '{"n":"7"}'
llvqm inspect parity-v2.oq --entry 'parity (input Nat "count")'
```

The runs print `1`, `0` and `1`. `parity.llcir` stores the evaluated LLC 1
constant. `parity-v2.llcir` keeps a checked LLC 2 loop with a `Nat` input.
Changing only the latter source's header to `llq 2` and its extension to
`.llq` produces the same graph. Keep each import graph in one language
version. A plain `.lean` helper can be shared between versions. At link time,
an [LLQ 1 stage](LogicalLTO.md#reuse-an-llq-1-stage-in-llq-2) can prepare
the wires for an independent LLQ 2 entry.

For a controller that uses a Lean function, try the
[measurement loop](../examples/qlink/host/Hit.llq) and its
[helper](../examples/qlink/host/Decide.lean).

```sh
llvqm -c examples/qlink/host/Hit.llq examples/qlink/host/Decide.lean
qar rcs libdecisions.aq Decide.oq
llvqm --check-abi Hit.oq -L. -ldecisions
llvqm inspect Hit.oq -L. -ldecisions
llvqm run Hit.oq -L. -ldecisions --samples .75,.25 --inputs '{"want":true}'
```

The final command prints `0` after two measurements. `--session` supports
the same [pause and resume protocol](ClassicalControl.md) as a source.
A library of control functions can itself be compiled with `-c` and placed
in the archive. Import its module in the client. A library search loads
only requested modules. The caller can select a public `control def` with
`--entry` using constants or typed input ports.

The object records each callback's defining module, resolved Lean name,
type, call-site spelling and range. The typed descriptor refers to the
resolved constant. The loader checks the pinned dependency graph, including
the implementation of a helper whose public type stayed the same. During
selection, `inspect` reports `entry`, `hosts` and `hostReferences`. The
driver compares the indexed paths to the paths in the lowered program
before sending a shot to the controller.

Only the selected syntactic call graph determines portability. An unused
host helper elsewhere in the same library does not prevent `-S` or export.
A host call in an `if false` arm of a selected function still requires
the host. The diagnostic includes the path to that callback. Portable
IR contains no Lean callable, host address or generated C. `run`, `verify`
and `inspect` accept host-only objects. Both `llvqm` and `qlink` can
[link the selected program](HostLink.md#link-a-version-2-program) with
its Lean callbacks and their module initializers into one executable.
The link selects the host CPU. Neither `-c` nor `qar` chooses the target.

## Storage and integrity

[`qnm`, `qobjdump` and `qsize`](Binutils.md) read indexed objects and
archives without running any initializer. Use `qstrip -o COPY INPUT`
for a copy without optional debug data. Existing importers can link
against either copy under the [same SDK profile](ABI.md).

An object is an ordinary Lean module under its [producer profile](ABI.md).
The standard Lean serializer stores one `ByteArray` under the persistent
extension `LLVQM.ABI.ObjectData`. Importing a module leaves this payload
out of its consumers' extension data. There is no executable-specific CPU
selection at `-c`. The Lean build profile still describes the development
environment needed to load the module.

The `llvqm.oq/1` payload has the following order.

| Field | Encoding |
| --- | --- |
| Magic | 16 bytes given by `_MAGIC` in [objects.py](../python/llvqm/objects.py) |
| Index size and C size | Two little-endian unsigned 64-bit byte counts |
| Checksum | 32 bytes of SHA-256 over the complete serialized file excluding this field |
| Index | UTF-8 JSON with sorted keys |
| C | Exact bytes from Lean `-c`, including the module initializer |
| Debug path | 4096 bytes, zeroed when absent, otherwise `R` for relative or `S` for SDK-relative, then a UTF-8 path and zero padding |

The index mirrors the Lean literals for the module, ABI, dialect, public
declarations and types, references, control calls and entry locations.
It adds the source basename, imports, initializer and C size and digest.
Positions are one-based with an exclusive end. Build with `-save-temps`
to keep the emitted `sources/Name.c` beside the other intermediates.

`--check-abi` reports `digest` for the entire distributed file and
`linkDigest` for the same file with an empty debug slot and its checksum
recomputed. Dependencies pin the latter. Both are equal for a normal build.
Archives check both identities for each selected member. Copies differing
only in optional debug information can coexist. With the same source layout,
tools and dependency identities, a rebuild in another directory produces
the same object, C, archive and saved IR bytes.

### Rebuild in two directories

From the project root with `bin` on `PATH`, build the same source twice.
The two compiler invocations below receive different absolute filenames.

```sh
work=$(mktemp -d)
for tree in first second; do
  mkdir -p "$work/$tree/src"
  cp examples/levels.llq "$work/$tree/src/"
  (
    cd "$work/$tree" || exit 1
    llvqm -c -g -save-temps "$PWD/src/levels.llq"
    qar rcs liblevels.aq levels.oq
    llvqm -S -g -O3 -save-temps "$PWD/src/levels.llq"
  )
done
diff -qr "$work/first" "$work/second"
```

The comparison includes the unpacked generated C, the objects in both
builds, the archive, the saved IR, its [debug companion](Debugging.md)
and the optimization decisions. Keep the same source bytes, relative
layout, SDK, toolchain, flags and bindings. Lean commands that read the
clock, the filesystem or other external inputs can change the result.

Use the project directory as the working directory. A relative source
path stays relative. For an absolute name, the compiler records the path
from `--root` when applicable, then tries the working directory and the SDK.
SDK paths in companion files carry `sdkRelative: true` and resolve against
the reader's SDK. Other absolute names reduce to the basename. For a
separate source tree with identically named files, use absolute arguments
and `--root` so `A/Gates.llq` and `B/Gates.llq` remain distinct.
Diagnostics during compilation still use the original arguments.

After moving the outputs, use `--file src/levels.llq --line 14` on the
saved IR to stop at the merged rotation. A breakpoint can also use the
absolute spelling of the recorded path under the new working directory.
Neither lookup requires the source file.

### Check an object

`llvqm.objects.Object.read(path)` reads the index, C and canonical core
without invoking Lean. The compiler also compares the index to the imported
module's literals and validates its dependencies. These checks detect
corruption and incompatible builds. They provide no publisher authentication.
Only use trusted modules. Normal Lean commands and imported initializers
can perform effects. Keep source secrets out of generated code and metadata.
