# Inspect source before execution

Use these commands from the source root after `lake build`. They work with
LLC 1, LLQ 1, LLC 2 and LLQ 2. The first line selects the language and
version. Pass `-` to read one source from stdin.

```sh
bin/llvqm -E examples/bell.llq examples/parity-v2.llc
bin/llvqm -fsyntax-only examples/qlink/Prepare.llq
bin/llvqm -fsyntax-only examples/qlink/Bell.llq examples/qlink/Prepare.llq
bin/llvqm -fsyntax-only examples/qlink/host/Hit.llq examples/qlink/host/Decide.lean
```

## What `-E` prints

Each section begins with the original file name. LLVQM reads imports and
parses the commands in scope, before checking ordinary definitions and
entries. It shows the implicit import and the entry operation for the
dialect. It preserves ordinary Lean expressions, comments between commands
and references to imported modules. An `open` or `open scoped` directive
activates the corresponding syntax, including imported notation.

- In `bell.llq` the displayed entry is `LLVQM.emitEntry bell`. The body
  still contains `measureAll #v[a, b]`. A `#circuit` with a configuration
  shows both arguments.
- In LLC 1, `#run true` displays an application of `LLVQM.LLC.compile`.
  `-fsyntax-only` rejects it because the argument must be a circuit.
- Version 2 displays control definitions with comparisons expanded to
  primitive operations. In `parity-v2.llc`, `while k != 0 do` becomes
  `while !(k == 0) do`. The input `n` stays open, the loop stays intact,
  and explicit `host` calls stay visible.

The display is for reading. It has no round-trip or standalone Lean
contract. A malformed command or unresolved import stops expansion.
LLVQM writes the sections to stdout only after the batch succeeds.

## What `-fsyntax-only` checks

Import resolution follows Lean module names. The default root for each
source is its parent. Use `--root DIR` for a nested module tree, `-I DIR`
for prebuilt dependencies and `-L DIR -lNAME` for an archive. An explicitly
supplied source takes precedence over an older object. An import is still
required. The driver uses the same module and ABI checks for imported
objects as compilation. It prepares any required source modules in a
private temporary directory and discards them on success or failure.
No command in this pass publishes an object, debug companion, dependency
file, IR or executable.

Each library may omit an entry. For a supplied entry the checker verifies
the expression, its argument types, the required instances and the type of
a `#circuit` configuration. Use `--entry EXPR` to check an additional LLQ 1
selection. A source `#run` or `#circuit` remains subject to checking.
If a single LLQ 1 file supplies multiple defaults, select one with
`--entry`. LLC retains its classical declaration restrictions. After an
error, the checker continues with independent files and skips consumers
of failed modules.

For version 2 the checker inspects every `control def`, including unused
helpers. It reads elaborated types and host signatures and builds a
temporary graph using typed placeholders for literal values. It checks
calls, return layouts, mutable locals, branches, loop bodies and quantum
operands without binding runtime inputs, iterating a loop, taking a
measurement or applying a host callback.

```sh
printf '%s\n' 'llc 1' '#run true' | bin/llvqm -E -
printf '%s\n' 'llc 1' '#run true' | bin/llvqm -fsyntax-only -
printf '%s\n' 'llq 1' '#run (LLVQM.Circuit.fail "cannot select" : Circuit Bool)' \
  | bin/llvqm -fsyntax-only -
```

The second command reports a type error. The third succeeds because the
entry has the right type. Ordinary compilation or `run` evaluates that
entry and reports `cannot select`. Value-dependent checks such as register
widths, device eligibility and portability of an evaluated circuit belong
to the later stages. See also [the control languages](Guide.md#llc-2-and-llq-2-control).

Use trusted Lean sources and dependencies. Parsing and type checking rely
on Lean's import initialization, macros, elaborators, tactics and reduction
of types. They provide no isolation from arbitrary metaprogramming. The
LLQ 1 editing pass type-checks `#eval`, `#eval!` and `run_cmd` bodies without
running the commands. Unsupported commands are diagnosed.

## Read a diagnostic

By default the terminal shows the source, the one-based line and column,
a half-open range, and an excerpt when available. An error in `--entry`
uses the argument text itself. A missing configuration on `#circuit plain`
suggests `#run plain` or `#circuit plain with <config>`.

```sh
bin/llvqm -fsyntax-only -fdiagnostics-color=never examples/family.llq --entry loadV1
bin/llvqm -fsyntax-only -fdiagnostics-format=sarif-stderr examples/family.llq \
  --entry loadV1 2>selection.sarif
bin/llvqm -O3 -march=forte -fdiagnostics-format=sarif-file examples/feedback.llq
```

The examples intentionally request invalid selections or device features.
The diagnostic options follow the
[GCC conventions](https://gcc.gnu.org/onlinedocs/gcc/Diagnostic-Message-Formatting-Options.html).

- `-fdiagnostics-color=auto` checks the terminal. `always` and `never`
  force the choice. `-fdiagnostics-color` and `-fno-diagnostics-color`
  are the short forms for those two choices.
- `-fdiagnostics-format=text` is the default. `sarif-stderr` (alias
  `sarif`) emits one [SARIF 2.1.0](https://docs.oasis-open.org/sarif/sarif/v2.1.0/os/sarif-v2.1.0-os.html)
  log to stderr. `sarif-file` explicitly requests `BASENAME.sarif`
  in the current directory, for example `feedback.llq.sarif`.
  These options leave normal stdout and the command exit status intact.
  For `qjit` this includes the compact error in each JSON response.
  The SARIF log also records per-request errors with available ranges.
- Both displays count Unicode code points. The end column is exclusive.
  SARIF encodes paths as URIs. `llvqm:argument/--entry` and `llvqm:stdin`
  identify input outside a source file. Color escapes are excluded.

Source ranges travel separately from the portable IR. A decomposed gate
keeps the original range. If two rotations merge, the diagnostic lists
the contributing sites in `locations` and `relatedLocations`. If equal
continuations meet after a branch, each possible site has role
`candidate` and no one candidate becomes the primary location. If no
location survives, the diagnostic gives the known stage, block and
instruction. Block and instruction indices are zero-based. Use
[`-g`](Debugging.md#debug-a-compiled-output) to carry the mapping across
separate invocations. A device compilation can use the in-memory mapping
even when `-g` is off.
