# Inspect compiled artifacts and prepare distribution copies

The four tools below work offline. They do not execute a circuit, a
host function or an imported module's initializer. They need the LLVQM
tools and Python. Reading saved IR uses the standalone data checker.
No user source, developer SDK, system linker or target CPU is required.

| Tool | Object `.oq` or library `.aq` | Saved `.llqir` or `.llcir` | LLVQM executable |
| --- | --- | --- | --- |
| `qnm` | Public symbols, types, references and host uses | Use `qobjdump` | Selected entry |
| `qobjdump` | Module indices, dependency digests and host references | Instructions and control flow | Retained index with target, ABI, host calls and optimization settings |
| `qsize` | File size and generated C bytes, including a breakdown per member | File size and static instruction count | File size and static instruction count |
| `qstrip -o COPY` | Remove the optional debug paths | Copy the checked IR without its debug file | Copy the executable without its debug file |

The readers take one or more inputs. Use `--json` for a versioned report.
They read every member of an archive. Only indexed objects and indexed
Mach-O or ELF executables are supported. Earlier unindexed modules need
a rebuild from source.

## Find the caller and check the shipped library

Run from a checkout after `lake build`. Build a debug library and compile
its consumer before stripping.
The application uses the [measurement loop](../examples/qlink/host/Hit.llq)
and [Lean helper](../examples/qlink/host/Decide.lean).

```sh
export PATH="$PWD/bin:$PATH"
llvqm -g -c examples/qlink/host/Decide.lean
qar rcs libdebug.aq Decide.oq
llvqm -g -c examples/qlink/host/Hit.llq -ldebug

qnm Hit.oq libdebug.aq
qobjdump --json Hit.oq libdebug.aq
qsize Hit.oq libdebug.aq
qstrip -o release/Decide.oq Decide.oq
qstrip -o libplain.aq libdebug.aq

qlink --check-abi Hit.oq -lplain
qlink -g Hit.oq -lplain -o hit
qobjdump hit
qstrip -o release/hit hit
qnm release/hit
qsize release/hit
./release/hit --inputs '{"want":true}' --samples .75,.25
```

`qnm` reports the control function `firstHit` and its host reference
`decideHit`, defined by `Decide`. The executable retains the entry
`firstHit` and seven static instructions. The last command runs the
trusted example and prints `0` after two measurements. The application
also links with `qlink Hit.oq -Irelease -o direct`. Preserve each object's
logical module name when choosing paths for a separate distribution.

`qnm` marks public definitions with `D`, control definitions with `C`,
external references with `U`, direct host uses with `H` and executable
entries with `E`. An `H` row names the caller, the resolved Lean function,
its type and its module. A control function can reach a host through
other functions. Follow the `calls` and `hosts` arrays in `qobjdump` to
inspect those edges. The same symbol can have several use sites.

## Read saved IR

```sh
qobjdump examples/first-hit-v2.llqir
qsize --json examples/parity-v2.llcir examples/first-hit-v2.llqir
```

`qobjdump` walks the stored blocks once, preserving labels and branch
targets. In the listing, `q[0]` denotes a wire, `m0` denotes a version 1
result slot and `%bit` denotes a version 2 local. The branch in block 1
passes the next set of arguments to block 2 or back to block 1. The
reader never follows that back edge. Each file has seven
static instructions. Each block contributes its operations and one
terminator, including a constant return. Unspecialized objects have no
such count. `qsize` uses a dash in text output and omits the corresponding
field in JSON. Archive size counts on-disk bytes, while member sizes count
uncompressed bytes.

The JSON report uses the schema `llvqm.qnm/1`, `llvqm.qobjdump/1` or
`llvqm.qsize/1`. Its `files` array follows argument order. Each record
gives `file`, `format` and `bytes`. Symbol rows appear in `symbols`. Detailed
reports expose the checked `ir` or recorded `index`. The size fields include
`staticInstructions` when known. Objects report `generatedCBytes`,
`indexBytes`, `debugSlotBytes` and the used `debugPathBytes`, including
the path tag. For libraries, `qsize` and `qobjdump` provide individual
records under `members` in logical module order.

## What stripping preserves

`qstrip` requires a separate named output. For objects, archives and IR,
keep the same filename suffix. The default operation is `--strip-debug`
(also `-g`). It leaves the input and its companion unchanged. The new
copy is staged before replacing its destination. If an unrelated file
occupies the destination's debug path, choose another output name.

An [object](Objects.md#storage-and-integrity) reserves a fixed-size slot
for the debug path. Clearing it preserves the file size. The copy keeps
the Lean module, generated C, initializer, source basename, declaration
ranges and ABI data. Its checksum becomes the original `linkDigest`.
Libraries are rebuilt in deterministic order, updating each member's
distribution checksum. A precompiled consumer still pins the same link
identity. Supplying both versions with `-ldebug -lplain` or
`-lplain -ldebug` prefers the available debug map for identical code.

Debug information for IR and executable outputs lives in a separate
[`.debug.json` companion](Debugging.md#what-the-companion-contains).
`qstrip` copies the main file byte for byte, leaving the executable's
embedded index and signature intact. Native symbols, paths embedded
by user code and other application data remain in the copy.

These checks establish file integrity. To check the actual dependency
graph against a compatible SDK, use [`qlink --check-abi`](ABI.md). A change
to a dependency's generated C changes its link identity even if all
public types stay the same. Rebuild the importers named in the mismatch
diagnostic. Only compile, link and run artifacts from trusted sources.
