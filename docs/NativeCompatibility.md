# Native CLI compatibility with v0.1.3

[The comparison record](../ci/compatibility/v0.1.3.json) contains 56 invocations
from the released [v0.1.3 sources](https://github.com/llvqm/llvqm-project/releases/tag/v0.1.3),
revision `b9539f8f5d3eb0e0d12f3f67a054fbc84284544d`. The source archive's
SHA-256 is `16ec2a8c249cbe40d55ca5dca33da888e2d4f6b3659764449ea088822e2e1caf`.
The record gives the arguments, fixture hashes, exit codes, comparison
rules and result digests. A new run measures the native driver against this
fixed reference. A passing run covers the cases below. It cannot certify
an untested host or a different build.

| Command | Observations checked | Requires external tools |
| --- | --- | --- |
| driver | `-E`, `-fsyntax-only`, `-M`, `-S`, `-c -g -MD`, response file, Lean helper import, ABI and object agreement | No |
| `compile` | Changed parity and dependent selection produce exact LLCIR. Hidden quantum operations and missing readouts fail without replacing output | No |
| `verify` | Both LLCIR results, an imported helper, LLCIR 2 and SARIF location, severity and rule for missing readout | No |
| `run` | Source and changed bits, ordered pair, typed failure, data-only rejection, sampled LLQIR, feedback, portable LLQ 2 and step limit | Only `--jit` |
| `inspect` | Bell inspection JSON | No |
| `opt` | Optimized IR bytes and a usable trace | No |
| `replay` | Replayed IR bytes agree with both implementations and optimization output | No |
| `export` | OpenQASM and textual QIR bytes | No |
| `check-isa` | Physical OpenQASM rejection and JSON findings | No |
| `qjit` | Runtime family, sampled result, reference and decoded value | LLVM and host compiler |
| `debug` | Bindings, events, samples, cursor and result | No |
| `reduce` | Omitted gate investigation, size, diagnostic flag and signature | `llvm-as` |
| `reproduce` | Matching signature after copying the investigation | `llvm-as` |
| `build` | Selected device and files, artifact digest, verdict, shot agreement and bits | No |
| `verify-build` | Replay a newly produced device build, compare JSON | No |
| `report` | Offline HTML, embedded path bits, schema, files, verdict and content policy | No |
| `profile` | Logical shot and profile JSON | No |
| `qlink` | Object to Forte artifact bytes, host executable and sampled execution | Only the host executable cases |
| `qar` | Archive construction and member listing | No |
| `qnm` | Object symbols and actual size | No |
| `qobjdump` | Fields, module, size and agreement with the object digest | No |
| `qsize` | Debug data presence, size and removal | No |
| `qstrip` | A readable object without debug paths | No |

The `reduce` and `reproduce` cases use `--mode omit`. Investigations in
`--mode jit` also need the host compiler and the rest of the LLVM tools.

[The harness](../ci/native_compat.py) compares text verbatim and JSON after
sorting keys and encoding with compact separators. It hashes the JSON encoding
of the observation, which for exact output files is the SHA-256 string of the
bytes. Diagnostics use the specified stream, exit code and stable message
fragment or SARIF fields. JSON run results cover exits 0 and 3, frontend
failures use 1 and trying to execute an evaluated LLCIR result uses 2.

Build records advance from `llvqm.build/3` to `llvqm.build/4` to carry
control-flow evidence. The test checks these versions separately and compares
their common results. Build times, process sizes, absolute paths, toolchain
digests and emitted native code can vary by host. Those checks use the
explicit fields above or consistency with the current installation. The
development and installed drivers also report `--capabilities`, including
their build IDs and any external tools required for other modes.

## Run the comparison

Use a fresh file for each result. For the full test start in a built checkout
with the pinned Lean, LLVM and a host compiler available. The test runner
uses Python and sets `LLVQM_PYTHON` to a missing executable in the native
driver's environment. The [distribution checks](NativeDistribution.md)
also run a separate shell test. Both installed offline checks clear PATH and
set `LLVM_BIN` to a missing directory to disable automatic LLVM discovery.

```sh
lake build
out=$(mktemp -d)
python3 -B ci/native_compat.py --output "$out/full.json"
python3 -B ci/native_compat.py --driver "$root/bin/llvqm" --offline \
  --output "$out/standalone.json"
python3 -B ci/native_compat.py --driver "$private/bin/llvqm" --offline \
  --output "$out/embedded.json"
```

Here `root` and `private` refer to the installed standalone and embedded
components. The offline comparison uses an empty `PATH`, a fresh home
directory and invalid ambient toolchain paths. It runs 50 cases and omits
exactly `qjit`, `orc`, `executable`, `launch`, `reduce` and `reproduce`.
The compatibility record includes the backend identity and the list of
differences. A missing command, a changed fixture or an unexpected exit
fails the check.

To reproduce the reference, unpack the released source archive into a clean
directory and build it with the v0.1.3 prerequisites. Set `old` to that
build tree and `archive` to the published tarball. Use the original Python
environment and LLVM tools for this step. The harness checks the archive
digest and every archived source file before recording the old CLI.

```sh
python3 -B ci/native_compat.py --reference "$old" --archive "$archive" \
  --output "$out/reference.json"
cmp ci/compatibility/v0.1.3.json "$out/reference.json"
```
