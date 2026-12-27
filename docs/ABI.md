# LLVQM ABI v1

The ABI covers [compiled LLC and LLQ modules](Objects.md) of both language
versions and their Lean helpers. [Native host linking](HostLink.md#link-a-version-2-program)
describes the additional runtime and SDK checks for version 2 executables.

The compiler embeds an ABI v1 manifest in each new `.oq`. Both `qlink` and
the source compiler check imported objects before elaborating the consumer.
To inspect a build without running a circuit or invoking LLVM, run these
commands from the project directory after `lake build`.

```sh
bin/llvqm -c examples/qlink/Bell.llq examples/qlink/Prepare.llq
bin/qlink --check-abi Bell.oq -I .
bin/qlink --abi-profile > profile.json
```

The check prints JSON with the schema, local profile ID and an `objects`
array. Each entry contains its resolved file, whole-object digest and
manifest. Indexed objects also expose `linkDigest` and `index`. This
example includes both `Bell` and its import `Prepare`.
You can also pass both objects directly. A failed check exits with a
diagnostic on standard error. The profile command prints the ID and
inventory for the local SDK without requiring any objects.
For [offline inspection](Binutils.md) without importing code, use
`qobjdump --json Bell.oq`. Its index can be read even if the local
SDK profile has changed and a rebuild is needed before linking.

## Static library format

`qar` writes a ZIP file with the suffix `.aq`. Its UTF-8 `manifest.json`
has schema `llvqm.aq/1` and a `modules` array sorted by logical name.
Each record contains a `module` array of name components, a `path` such as
`objects/A/Gates.oq` for `["A", "Gates"]`, and the `digest` of the exact
uncompressed object bytes in ABI v1 SHA-256 notation. The `linkDigest`
field identifies the object with its optional debug path cleared. Older
members use the same digest for both purposes. Paths and module
names must be unique. The writer uses fixed ZIP timestamps and stores the
original objects unchanged.

The loader checks the index, verifies each requested member's complete
digest and compares link identities across providers.
During a header scan Lean requests a missing member only after resolving
the import against explicit inputs and search paths. The archive reader
checks and extracts it, then the same traversal continues through its
imports. Each scan visits a shared dependency once. No initializer runs
during this exchange. `-v` shows the individual imports and their providers.
The normal ABI checks apply to the resulting imports. A consumer pins the
identity of each imported object independently of its archive location.
The ABI report names the provider as `libpair.aq!objects/Prepare.oq`.
Archive members require a manifest even when linking with `--allow-legacy`.
Only use libraries from trusted sources. The index provides integrity
checks and does not establish who published the code.

## What a producer can promise

Each persistent `.oq` is a single, ordinary Lean object. A newer
`qlink` that supports the producer's **Lean build profile** can reuse the
object without its source when the recorded dependency graph still matches.
The linker can change independently of the Lean compiler and SDK.

| Change | V1 rule |
| --- | --- |
| Move the library to a different directory | Accept if the logical module names and dependency identities are preserved. |
| Update the CLI, optimizer, QIR emitter or native runtime | Reuse objects if the new tool still supports the recorded profile and circuit contract. Regenerate native code. |
| Change an imported definition, even with identical public types | Rebuild the affected importers transitively. Unrelated modules remain reusable. |
| Add or remove only the optional `-g` data | Reuse existing importers. The archive must record the new member digest. |
| Change the Lean build, host profile or SDK snapshot | Use the matching producer environment or rebuild from source. Direct import in a different profile has no v1 guarantee. |
| Change LLVM version or native target | LLVM is downstream of specialization. Generate fresh code with a supported backend. Native executables retain their platform requirements. |

The [Lean reference](https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/)
describes how elaboration records declarations, environment state and a
compacted heap in an object. A public type alone cannot describe what a
consumer used. For example, a module can prove `enabled = true` by `rfl`
if an import defines `def enabled : Bool := true`. Replacing `true` with
`false` preserves the type and invalidates that proof. Macro expansion,
instances and inlining can also depend on implementation details.

## Two compatibility checks

### 1. Loading Lean modules

The [profile implementation](../python/llvqm/abi.py) targets the pinned
Lean 4.36.0 distribution. Its inventory maps logical names to SHA-256
digests in lowercase hex. The records cover the following inputs.

* `build/lean`, `build/commit` and `build/target` hash the UTF-8 bytes of the
  Lean version, Git revision and platform target reported by the kernel.
* `bin/lean` and the files under `lib/lean/` ending in `.olean`, `.olean.server`,
  `.olean.private`, `.ir.sig`, `.ir`, `.so`, `.dylib` or `.dll` use paths
  relative to the Lean installation.
* `sdk/LLVQM.olean` and the other artifacts in the implicit LLVQM import
  closure use module paths relative to the SDK root.

The LLVQM release is recorded separately for diagnostics. Installation
paths, timestamps and downstream LLVM tools stay outside the ID. The first
check hashes the installed Lean files. A local cache under `.lake/build`
reuses the inventory while the file list and stat identities match.
External modules and the SDK are hashed directly. Keep the toolchain and
SDK fixed during a build. Custom native plugins, external files read by
Lean code and other ambient inputs are outside the v1 contract.

The inventory starts with the ASCII bytes `llvqm.profile/1` followed by
a zero byte. Sort records by the UTF-8 bytes of each unique logical name.
Append each name's byte length as an unsigned 32-bit big-endian integer,
its bytes, then the 32-byte SHA-256 digest of the artifact. Use the SHA-256
of the resulting inventory as the profile ID. In JSON, use the prefix
`sha256:` followed by 64 lowercase hexadecimal digits for profile IDs and
artifact digests in the manifest. Archive the output of `--abi-profile` with
the SDK to help identify changes.

Keep the corresponding SDK modules available unchanged while supporting
that profile. Today's implicit `import LLVQM` makes its transitive imports
part of the SDK. A future smaller SDK can reduce that surface for newly
compiled libraries. Existing objects still need their original imports.

Each manifest records the logical name, kind and digest of each direct
import outside the profile. Follow external `.olean` imports recursively
until reaching the profile or an `.oq` with its own dependencies. Store one
record per module, sorted by name components. An indexed object contributes
its link digest. Other single files contribute the digest of their exact
bytes. For a split module use the inventory algorithm
above with the domain `llvqm.parts/1` followed by a zero byte. The keys are
the loaded part names from `olean`, `olean.server`, `olean.private`, `ir.sig`
and `ir`. The linker verifies each marked object in the graph independently.

For example, if `App.oq` imports `Gates.oq`, changing the gates requires
recompiling `App.llq`. A freshly elaborated `--entry` may use the new
`Gates.oq` directly. No precompiled consumer is being reused in that case.

### 2. Linking specialized circuits

Keep [FamilyV1 and EntryV1](../LLVQM/Family.lean) as Lean interfaces
within a profile. Arbitrary Lean values, dependent arguments, proofs and
closures stay in that environment. Specialization produces a checked
[`llvqm.ir/1` flow](../LLVQM/Flow.lean). Validate it again on receipt.

For a concrete circuit, v1 fixes the following observable conventions.

* The interface specifies the ordered wires, qubit count, ordered parameter
  names, coefficient assumptions and ordered output registers with widths.
  Every free angle must be bound before numeric execution. Numeric angles
  use radians.
* Each shot starts with all wires in the zero state. Wire zero is the low
  bit of the simulator index. Stages share the same numbered wires and run
  in command order. Each prefix stage must have the final entry's qubit
  count, one block, no output bits, measurements, resets or branches.
  The caller must account for any workspace wires.
* The final entry owns feedback and readout. Return bits in the declared
  register and output order. Measurement slot IDs are internal. A coherent
  stage preserves phase, including under control. Matching widths alone
  cannot establish circuit equivalence.

The generated `llvqm_part_N` symbols, C state layout, LLVM bitcode and
Lean object layouts remain implementation details. V1 offers no public
C calling convention or shared-library ABI. Exact random sequences and
byte-identical native binaries are outside the contract.

## Metadata inside a Lean object

For a module named `Quantum.Bell`, the compiler emits one reserved
ordinary Lean declaration named `LLVQM.ABI.Manifest.Quantum.Bell`. Its type
is `String` and its body is a literal containing UTF-8 JSON. Use structural
Lean name components for the suffix. Reject user declarations under the
reserved prefix. A second literal under `LLVQM.ABI.Index` describes the
module's declarations, controls and defaults. Lean serializes the
[distribution payload](Objects.md#storage-and-integrity) as a persistent
environment extension. Each module remains one self-contained file.

This example abbreviates the digests and shows one external dependency.

```json
{
  "schema": "llvqm.abi/1",
  "minor": 0,
  "module": ["Quantum", "Bell"],
  "producer": {"llvqm": "0.1.1", "lean": "4.36.0"},
  "profile": "sha256:<profile digest>",
  "imports": [
    {"module": ["Quantum", "Prepare"], "kind": "oq", "digest": "sha256:<artifact digest>"}
  ],
  "requires": ["llvqm.ir/1"]
}
```

The manifest records dependencies. The `requires` list contains the
language's IR version, or is empty for a Lean helper. Each `-c` object
retains the typed `#run` and `#circuit` selections under module-specific
names in `LLVQM.ABI.Entries`. They run only after selection. Older
ABI v1 modules without the new index can provide public definitions
under a compatible profile. They offer no automatic default.

The public Lean definitions keep their qualified names. An explicit
`--entry` selects a fresh Lean expression or control application
against the checked imports. An application that
needs a replaceable component should bind it at this step or exchange a
specialized circuit with a declared interface. Compiling a Lean `import`
into the application creates the stronger dependency described above.

## Loader and migration

1. Use trusted inputs and select the matching Lean toolchain. Lean must
   be able to read the object header before the embedded manifest becomes
   available. The digest checks identity and cannot authenticate a producer.
2. [Preflight](../Main.lean) inspects `ModuleData.constants` with
   `Lean.readModuleData`. It reads the literal without evaluating the
   declaration or running an initializer. The loader rejects malformed or
   duplicate manifests, wrong module names, missing SDK imports, unsupported
   majors, unknown required features and profile mismatches. Minor revisions
   may add optional fields.
3. The driver compares the records against the resolved Lean import graph
   before elaborating each consumer. Lean consumes the same temporary copies
   of external artifacts that passed inspection. All stages share a profile
   and one identity per module. A digest mismatch reports the import chain,
   expected and resolved records and the importer to rebuild.
4. For an object build the compiler reads back the declaration and import
   table before replacing the output. For an executable the linker imports,
   specializes and validates the selected circuit, generates fresh QIR and
   links the runtime. A failed check preserves the existing output.

An unmarked `.oq` is a legacy object. Rebuild it from its source for a
verified build. For a trusted, same-toolchain migration only, pass
`qlink --allow-legacy` to link with a warning for each unverified object.
The flag cannot bypass an invalid manifest. Both `-c` and `--check-abi`
require marked objects throughout the graph.

For a future toolchain migration, a matching older process could specialize
the complete old Lean dependency graph and emit checked `.llqir` for a
newer backend. This preserves concrete instances within the supported IR
subset. It cannot transport an arbitrary Lean generator or satisfy a Lean
`import` in another profile.

## Validation and release criteria

[ABI tests](../tests/test_abi.py) cover current producer and consumer
behavior. [Linker tests](../tests/test_flow.py) cover specialization and
native execution. Before promising compatibility across releases, also
perform the following checks.

* Archive producer-built objects and an SDK inventory. A newer linker must
  consume those exact bytes without sources, including a family with two
  specializations, a coherent stage and an adaptive readout.
* Test relocation, relative module roots and dependency-order compilation.
  A changed transitive dependency with identical public types must trigger a
  rebuild diagnostic. A change outside the import graph must not.
* Test missing and malformed manifests, unknown features, wrong profiles,
  module renames and legacy objects. Confirm failures precede consumer
  elaboration and leave existing outputs untouched.
* Compare fixed-sample outputs, register order, branch paths and coherent
  phase against the reference semantics. Exercise the supported profiles
  and backend versions separately.
