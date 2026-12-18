# Circuit and compilation costs

`llvqm inspect` and `llvqm.metrics.metrics(ir)` retain the whole-graph
counts. `two_qubit` counts gates with exactly two operands, once per
stored block. `path_two_qubit_max` is the maximum along a single
control-flow path. A block adds its own count to the larger of the
already computed successor costs. The same suffix may be used by many
predecessors but appears only once on a path. Measurements, resets,
barriers and three-wire gates do not count as two-wire gates.

`path_depth_bound` schedules each operation after the previous operations
on its wires and synchronizes the wires of a barrier without charging a
gate. Measurement and reset each cost one layer. A block boundary starts
a fresh schedule. These are structural bounds over the DAG. They include
all syntactic branches and make no prediction about device calibration,
latency, probability or subsequent vendor optimizations.

```python
from llvqm import load, trace
from llvqm.core import PASSES
from llvqm.metrics import Compilation, metrics

with Compilation() as stats:
    source = load("examples/rotations.llq")
    result, records = trace(source, PASSES, timings=stats.passes)
print(metrics(source), metrics(result))  # gates 4 → 3, depth bound 5 → 4
print(stats.report())
```

The elapsed times include kernel transport. Adjacent inverse-cancellation
rules share a stack and run as one pass. The timing list reflects those
actual runs, including repeated rotation passes. Replay records contain
no clock or memory readings.

With `python/requirements-metrics.txt` installed, the memory sampler
records the largest observed sum of resident bytes for the compiler
process and its descendants over the compilation interval. Samples are
20 ms apart by default. Short-lived peaks may fall between samples, and
shared pages can count in more than one process. A missing dependency
or denied access produces a null peak and an explanation. Neither the
sampling thread nor timing data participates in candidate selection.
