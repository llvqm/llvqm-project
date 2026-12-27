# Profile-guided placement

Use `llvqm profile` to count visits to each block, both outcomes of every
measurement and both arms of every branch. The same interpreter collects
the counts for LLQ 1 and portable LLQ 2. A device build can combine these
counts with a calibration and a noise model. It still checks every syntactic
branch on the device, including an arm that never ran.

## Try a different placement

From the project root after `lake build`, run the [feedback circuit](../examples/device/feedback.llq)
on ten rows. Nine of them take the arm with X. The two sample values on each
row supply the draws for the first and second measurements.

```sh
work=$(mktemp -d)
src=examples/device/feedback.llq
bin/llvqm profile "$src" --samples .75,.25 \
  --samples .25,.25 --samples .25,.25 --samples .25,.25 \
  --samples .25,.25 --samples .25,.25 --samples .25,.25 \
  --samples .25,.25 --samples .25,.25 --samples .25,.25 \
  -o "$work/counts.json"

set -- --calibration examples/cost/h2-calibration.json \
       --noise-model examples/cost/h2-noise.json \
       --profile-use "$work/counts.json"

bin/llvqm -march=h2 -mtune=kingston -save-temps -v "$@" \
  "$src" -o "$work/default.bc"
bin/qlink -march=h2 -mtune=kingston -save-temps -v "$@" \
  --prefer-estimated "$src" -o "$work/preferred.bc"
```

Both builds target H2. `-mtune=kingston` changes the structural ranking,
leaving the H2 instruction set, placement constraints and readback checks
in force. Loading all three files keeps the structural selection. Add
`--prefer-estimated` to put the estimated cost first, breaking ties by the
same structural order. `-fprofile-use=FILE` is an alias for `--profile-use FILE`.

With the [synthetic weights](../examples/cost/h2-calibration.json) and
[unit factors](../examples/cost/h2-noise.json), H costs 1 on wire 0 and 3
on wire 1. X costs 5 on wire 1 and 1 on wire 0. Measurements cost zero
in this example. If the fraction of shots executing X is `p`, the comparison
for these two assignments is as follows.

| Physical wires in logical order | Score | 10% | 90% |
| --- | --- | ---: | ---: |
| A, `[0, 1]` | `1 + 5p` | 1.5 | 5.5 |
| B, `[1, 0]` | `3 + p` | 3.1 | 3.9 |

The first build selects A. The second selects B. Exchange the two rows'
multiplicities to test 10%, where both select A. With complete connectivity,
calibrated driver searches also try a wire permutation when the budget
allows. Both priority modes use the same proposals. A regular search
without a calibration retains its existing proposal policy.

[The Kingston test](../tests/test_profile_cost.py) fixes the two proposals
before routing a second circuit. The checked programs have worst-path
two-qubit counts of 2 and 5, yet the same estimated scores as the table.
The test checks both OpenQASM files and their independent readbacks. A third
proposal with a duplicate physical wire fails eligibility and earns no score.

## Reproduce a decision

```sh
bin/llvqm profile --replay "$work/preferred.bc.temps/device.json" \
  -o "$work/comparison.json"
bin/llvqm build "$src" --target h2 --budget 3 --json "$@" \
  --prefer-estimated -o "$work/build" > "$work/build.json"
bin/llvqm verify-build "$work/build.json"
bin/llvqm profile --replay "$work/build.json" -o "$work/from-build.json"
```

`-save-temps` stores `search.cost` in `device.json`. The [build manifest](Build.md)
keeps it under `devices.DEVICE.search.cost`. The record contains the
original structural order, estimated order, selected candidate, preference,
candidate identifiers, scores and terms, input snapshots and hashes. Each
score explains both rankings in `structuralReason` and `estimatedReason`.
`profile --replay` recomputes the ranking offline from a single comparison,
device record or build manifest. It uses the pinned device profile and
requires no original calibration files, source evaluation or simulation.
`verify-build` additionally reconstructs eligible physical programs,
recomputes the costs and checks the selected file against its receipt.

## Loops and interrupted shots

```sh
printf '2\n1\n7\n0\n7\n' | bin/llvqm profile examples/first-hit-v2.llqir \
  --inputs '{"want":true}' --samples .75,.75,.25 --session -o "$work/loop.json"
bin/llvqm profile examples/first-hit-v2.llqir --placements '[[1],[0]]' \
  --calibration examples/cost/h2-calibration.json \
  --noise-model examples/cost/h2-noise.json \
  --profile-use "$work/loop.json" --prefer-estimated -o "$work/loop-cost.json"
```

Here block 1 runs three times. The final measurement succeeds after two
retries. `--session` reads additional step counts for one live shot. Reading
a zero or observing a snapshot leaves the counters unchanged. A running
shot at EOF or at `--max-steps N` contributes to `cutoff`. A failed shot,
including one that ran out of samples, contributes to `failed`. These
observations remain separate from `completed`. A profile command can
succeed with zero completed shots, but estimating a cost then fails.

The `--placements` example compares assignments for the existing native
operation names. Each placement lists physical wires in logical order.
The operation lists are identical up to renaming, so the given order breaks
structural ties. The recorded mode is `analysis`. This estimate emits no
device file and gives no hardware eligibility verdict. A cyclic program
keeps its loop, with no inferred trip bound. Device emission requires an
acyclic program and the checks for that target.

For generated draws use `--shots N --seed S` in place of the explicit
rows (default one shot and seed 0). The Python API exposes cumulative
per-shot counters via `ControlSession(..., profile=True)` in the reference
interpreter. `llvqm.execution_profile.collect` aggregates just the last
observation per shot. The counters are independent of the trace limit
and require space proportional to the number of blocks and sites.
The frequency artifact binds the checked IR, runtime inputs and exact
`--bind NAME=ANGLE` pairs. Use the same input and bindings for placement.

## Data and units

- `llvqm.frequency/1` contains reference counts. `blocks` includes unvisited
  blocks. `outcomes` distinguishes `zero` and `one` even for two edges to the
  same successor. Entering a block counts one visit, including the entry of
  a fresh shot. Structural consistency includes flow conservation for completed
  shots. A schedule that duplicates a nonempty source block across paths
  needs finer counters and is rejected for estimates.
- `llvqm.calibration/1` identifies a device, its pinned `revision`, a dataset
  `id` and its `origin` (`synthetic` or `measured`). Each `operations` row
  names one native operation, its ordered physical `wires` and its `weight`.
  `llvqm.noise/1` has its own `id` and a `factors` table keyed by operation
  name for that same device revision. Use nonnegative integers or exact
  decimal strings in both tables. Supply all weights and factors, including
  those for operations in unobserved arms. Barriers carry no score.
- `llvqm.placement-cost/1` sums, for each block, the native operation
  multiplicity times weight times factor times the number of completed-shot
  visits. It divides the sum by the number of completed shots. The rank
  uses exact rational arithmetic. `estimatedCost` is for display and
  `exact` preserves the rational score. The units are those of the chosen
  model. Even with measured calibration data this is an estimate for
  comparing placements. It gives neither a hardware success probability
  nor a worst-case running time.
