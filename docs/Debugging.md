# Debug an adaptive circuit

Use the same draws when comparing paths. From the repository root, stop before the third measurement.

```sh
bin/llvqm debug examples/adaptive.llq --samples .25,.25,.25 --break measure --occurrence 3
bin/llvqm debug examples/adaptive.llq --samples .25,.75,.25,.75 --break measure --occurrence 3
```

The first run returns `000`. Its third measurement is `d` on wire 3 at line 18.
The second returns `111`. It measures `c` on wire 2 at line 14 and then `d`.
In both runs the snapshot precedes the selected operation. The probability, bit,
branch destination and output are observations from a complete replay with the
supplied draws. A reset also consumes a draw. Missing draws stop the replay.

Use `--step N` to start at event N (zero based), `--break gate|barrier|measure|reset|branch|jump|return`
to find a kind of instruction, and `--wire` or `--line` to filter stops.
`--occurrence` counts matches from one, including the starting event.
`--back 1` moves one event earlier after the search. For parameters, supply
`--bind theta=pi/3`. Without explicit draws the seed defaults to 0.
`--json` writes a replay record with the checked IR, bindings, samples,
event list, result and one state window. It can contain source paths and lines.

## Python

```python
from llvqm import Debugger

session = Debugger("examples/adaptive.llq", [.25, .75, .25, .75])
before = session.until("measure", occurrence=3)
assert before["event"]["source"]["wireName"] == "c"
assert before["state"]["draws"] == 2
branch = session.step()
assert branch["event"]["kind"] == "branch"
assert session.back() == before
saved = session.record()
assert Debugger.replay(saved).result == session.result
```

`until` starts at the next event by default. Pass `include_current=True` to include
the cursor. `seek(0)` goes back to the start. Each move recomputes the same
trajectory from the input, skipping the need to invert a measurement or cache
all state vectors. `Debugger.replay` uses the stored IR and checks the events and
result again. It does not execute a stored source path.

The interpreter needs a full vector for the current simulation, limited to
20 qubits by default. Each snapshot returns up to 256 complex pairs by default.
Wire q is bit q of the array index. Use `--max-amplitudes 16 --offset 256`
or `session.seek(index, offset=256)` on a sufficiently wide circuit to inspect
another range. Text shows the nonzero entries in the requested window.
An amplitude limit of 0 is useful for inspecting only the control flow.

## Source positions and limits

Lean DSL calls and QIR instructions report one-based lines and columns.
A DSL branch points to the measurement that created the continuation. The
wire name is a display hint for a direct call such as `measure c`. The validated
wire number identifies the operation. Shared blocks with conflicting sites,
generated IR and inputs without positions use zero-based block and instruction
indices. The terminator follows the last operation in its block. Pass a dictionary
as `locations=` to `load` or `compile_source` to collect locations without changing
the portable IR. These locations also help explain rejected build candidates.

This debugger observes a local floating-point simulation. A replay describes
one sampled path and cannot establish equivalence across all possible inputs.
No device job is submitted.
