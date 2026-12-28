# Optimize across coherent stages

Both `llvqm` and `qlink` accept `-flto` at link time. By default
(`-fno-lto`) the optimizer works on each `--stage` and the final entry
separately. With `-flto` the linker first checks the parts, binds angles
and composes the selected logical programs. The requested `-O` level
then applies to the combined program. `-O0` and `-Og` keep the original
gate order. The independent [`-fhost-lto` switch](HostLTO.md) controls
LLVM full LTO when building an executable. The last setting of each
switch wins. A device link accepts logical LTO only.

## Compare the same two objects

Start in the project root after `lake build`, with the [native tools](Guide.md#link-a-standalone-executable)
installed. The [preparation](../examples/qlink/lto/Prep.llq) ends with a CX.
The [readout](../examples/qlink/lto/Read.llq) begins with the same CX.

```sh
export PATH="$PWD/bin:$PATH"
src="$PWD/examples/qlink/lto"
work=$(mktemp -d)
(
  cd "$work" || exit 1
  llvqm -g -c "$src/Prep.llq" "$src/Read.llq"
  qar rcs libprep.aq Prep.oq
  for flag in -fno-lto -flto; do
    qlink -O1 "$flag" -g -fopt-info -save-temps Read.oq -L. -lprep \
      --stage prep --entry read -o "pair$flag"
    "./pair$flag" --samples .75,.1
    "./pair$flag" --samples .25,.9
    qsize "pair$flag"
  done
  qlink -O1 -g Read.oq -L. -lprep --entry inlinedPair -o inlined
  qsize inlined
)
```

Each program starts a shot on two zeroed qubits, measures twice and
returns `00` or `11` for the respective sample rows. Use the same
procedure with `Prep2.llq`, `Read2.llq`, `Prep2.oq`, `Read2.oq` and
`--stage prep2 --entry read2` for [LLQ 2](../examples/qlink/lto/Read2.llq).
The `inlinedPair` control is specific to the LLQ 1 example.

| Link at `-O1` | CX instructions | Static instructions |
| --- | ---: | ---: |
| Separate stages, either version | 2 | 9 |
| `-flto`, either version | 0 | 7 |
| One Lean expression (`inlinedPair`), LLQ 1 | 0 | 7 |

Only the first two rows compare different optimizations of the same
part boundary. Using the [original preparation](../examples/qlink/Prepare.llq)
with its trailing `barrier` keeps both CX instructions even with `-flto`.
Measurements, resets, barriers, host calls and control-flow edges remain
boundaries at every level.

Inspect `pair-flto.temps/part0.bound.llqir` and `part1.bound.llqir`
for the inputs and `bound.llqir`, `optimized.llqir` and `opt-trace.json`
for the merged unit. Without logical LTO each part keeps its own prefixed
files. [`-g`](Debugging.md) records the original part and instruction
where available. A host-only part uses a `.host.json` diagnostic view.
Use [`qobjdump`](Binutils.md) for the executable's minimal index.

## Compose saved programs and resume

Each `--stage` on source or object inputs selects a Lean expression,
in argument order. With a saved `.llqir` main program, pass a saved
`.llqir` path for each prefix. Both forms share the same checks.

```sh
src=examples/qlink/lto
llvqm -O1 -flto --stage "$src/Start.llqir" "$src/EntryLoop.llqir" -o repeat
printf '1\n1\n9\n' | ./repeat --session --inputs '{"want":true}' \
  --samples .75,.25 --trace-limit 20
```

The final record has two draws, eleven steps and result `[true]`.
The prefix X runs once. The H in the entry runs twice. For an incoming
edge to the original entry the linker creates a new entry, forwards its
inputs and keeps all old branch destinations. Here the new entry is
block 42 and the retry still targets block 41. A resumed shot continues
at the saved instruction. A new shot starts at block 42.

## Reuse an LLQ 1 stage in LLQ 2

The [LLQ 1 preparation](../examples/qlink/lto/Prep.llq) acts on two
wires. Write the reader in its own file `Measure.llq` without importing
the preparation module.

```lean
llq 2

control def readPair : Bool × Bool := do
  let a ← qubit
  let b ← qubit
  let x ← measure a
  let y ← measure b
  return (x, y)

#run readPair
```

```sh
llvqm -c examples/qlink/lto/Prep.llq Measure.llq
qlink Prep.oq Measure.oq --stage prep -flto -O3 -o pair
./pair --samples .25,.9
```

This prints `11`. Stage expressions can specialize an LLQ 1 family, for
example `--stage 'ring 6'`. In a mixed link the LLQ 2 modules supply the
entry. A stage naming a control definition selects its LLQ 2 graph. Other
stage expressions use the LLQ 1 graph. Each graph has its own import and
ABI checks. Only the checked gates and barriers cross this boundary, on
the original wire numbers. The linker rechecks the translated instructions
as LLQ 2 before optimization. Saved IR stages work the same way.

## Contracts

* A version 1 entry takes version 1 stages. A version 2 entry can use
  coherent stages of either version. Supply the same number of numbered
  qubits in every part. Supply compatible coefficient models for exact
  composition. Bind all angles with `--bind NAME=ANGLE`. Each original
  operand must be valid even if a later rewrite could erase it.
* A prefix has one block, no outputs and only gates and barriers. A version 2
  prefix also has no runtime inputs and must end with `return []`.
  Measurements, resets, classical operations, jumps, failure and host
  calls in a prefix are rejected before optimization.
* The final version 2 entry can use ports, loops and trusted Lean callbacks
  on a host. The [HostRead](../examples/qlink/lto/HostRead.llq) example
  uses `--stage prep2` and `--inputs '{"keep":true}'`. The generated driver
  rebuilds the prefix over the original Lean callbacks and rechecks the
  optimized gate edits. [Device limits](ControlDevices.md) still apply to
  device output.
* `-S --stage NAME` selects a compiler snapshot. Compose parts at the
  final link and use `-save-temps` to retain their before and after images.
  See the [scope of the logical proofs](Verification.md#coherent-linking).
