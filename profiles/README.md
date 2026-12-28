# Offline device contracts

Each JSON file pins one reproducible subset of an input language and cites its sources.
The revision date identifies the LLVQM snapshot. It makes no assertion about a
live queue, availability, calibration, noise, fidelity or acceptance of a future job.
The initial state contract assumes a fresh circuit with every reserved wire in
the zero state. Unknown preparation rules out a clean auxiliary wire.

The first integer in an instruction entry is its arity. Each following item
is either a closed interval in the profile unit or null for an unrestricted
angle. Two-wire operands are ordered. An empty edge set allows no pairs.
The checker verifies the snapshot digest, including the units, coupling,
feedback capabilities and readout. Inspect a profile with
`from llvqm.profiles import profile, isa` and `isa(profile("kingston"))`.

* **Kingston** uses the physical OpenQASM 3 subset of the pinned
  [IBM configuration](https://github.com/Qiskit/qiskit-ibm-runtime/blob/79c926321a4a93a7793b99caac4605a04ed7b110/qiskit_ibm_runtime/fake_provider/backends/kingston/conf_kingston.json).
  It restricts CZ to 352 directed tuples. The
  [dynamic circuit rules](https://quantum.cloud.ibm.com/docs/en/ibm-quantum-compute/execute-dynamic-circuits)
  exclude measurement, reset and nested conditionals inside a branch. The older
  Composer route remains a separate, unplaced ISA.
* **Forte** uses the [API v0.4 input object](https://docs.ionq.com/api-reference/v0.4/jobs/create-job)
  with the native gateset. The LLVQM subset restricts GPi and GPi2 phases to
  one turn and ZZ to the first quarter turn. The
  [native matrices](https://docs.ionq.com/features/getting-started-with-native-gates)
  define ZZ(t) as exp(−iπt Z⊗Z). Readout is implicit at the end. A
  [wire-order artifact](https://qiskit-community.github.io/qiskit-ionq/_modules/qiskit_ionq/ionq_job.html)
  puts wire 0 first. A decimal histogram key encodes wire 0 in its least
  significant bit. Pass the encoding explicitly, even for a two-character key.
* **H2-1** uses a finite, statically allocated QIR 2.0 subset checked offline
  with LLVM and the [native H2 reader](../Driver/H2Read.lean). The Python API
  and integration tests also run [Quantinuum's checker](https://github.com/Quantinuum/quantinuum-qircheck)
  from `python/requirements-h2.txt` with Python 3.12. Set
  `LLVM_BIN` if LLVM is outside the search path. A successful LLVQM QIR parse
  alone is insufficient. For instance the integration fixtures distinguish
  an unsupported SX call and duplicate output record labels on different paths.
  The small adaptive sample is kept in LLVM text so each run assembles, verifies
  and disassembles the actual bitcode on the host.

The minimal inputs are in [tests/fixtures/targets](../tests/fixtures/targets).
Run `ci/check.sh all` to exercise every adapter without contacting hardware.
