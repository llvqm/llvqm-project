# Checking a device file

`Artifacts.stage` gives each candidate a private file on the destination
filesystem. A codec supplies the writer, a projection of the exact target
program, an independent reader and device checks. Write and projection
receive separate copies of the program. The reader receives only the bytes
read from disk. A candidate passes when the following agree.

1. The projected and reconstructed instruction trees have the same types,
   operands, parameters, measurement destinations, branches and output order.
2. Each device check returns `checked`. A missing capability is unverified.
3. The bytes to publish still have the checked SHA-256 hash.

Publishing moves that file to its final name. It never calls the writer a
second time. Receipts belong to the active staging directory and can only
be used once. Recheck an existing output with `recheck`, its target program,
the corresponding codec and the saved receipt. This also detects an older
device revision or a changed file with identical decoded instructions.

## What rounding covers

The exact input to a conversion is a rational number of radians plus a
rational multiple of π. The checker encloses π using Machin's formula and
the alternating series for arctangent. It increases precision until both
endpoints round to the same finite binary64 value. If zero, a periodic
boundary or a rounding midpoint remains ambiguous after 8192 bits, the
result stays unverified. The absolute error bound is rounded upward in
the output unit, after any declared axis reduction.

A successful comparison covers the encoded value. It gives no bound on
the device's analog implementation or noise. The serialized forms are
individually inspected outside the Lean proof boundary.
