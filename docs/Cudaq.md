# CUDA-Q C++ export

This optional output uses the [CUDA-Q 0.17.0 SDK](https://github.com/NVIDIA/cuda-quantum/releases/tag/0.17.0).
Generating the source requires only the usual LLVQM installation. Both
writers check the graph and bind angles locally. Version 1 runs the exact
optimizer on a coherent circuit. Version 2 emits the checked control graph
directly. Neither writer contacts a simulator or sends a job.

```sh
bin/llvqm export examples/bell.llq --to cudaq -o bell.cpp
nvq++ --target qpp-cpu bell.cpp -o bell-cpu
./bell-cpu
# On a host with a supported NVIDIA GPU
nvq++ --target nvidia --target-option fp64 bell.cpp -o bell-gpu
./bell-gpu
```

In Python, `llvqm.export(ir, "cudaq", bindings)` returns UTF-8 source
bytes. Specify `--to cudaq` explicitly on the CLI. The default remains
IR. Other targets, OpenQASM consumer settings and projective requests
are errors. A failed export leaves any existing output untouched.

For a family, first specialize the size and data through the ordinary
Lean entry. A concrete checked `.llqir` file contains the coefficient
declaration and the terminal readout.

```sh
bin/llvqm compile examples/phase-family.llq \
  --entry 'measured 4 #v[true,false,false,false] with stage 3 4' -o measured.llqir
bin/llvqm export measured.llqir --to cudaq -o measured.cpp
```

## Version 2 control

Use the [portable control graph](ClassicalControl.md#direct-export) for
mid-circuit measurement, reset, input-dependent branches and unbounded
loops. The C++ kernel follows the [CUDA-Q 0.17 guidance on adaptive kernels](https://nvidia.github.io/cuda-quantum/0.17.0/using/examples/sample_vs_run.html).
It returns one vector of public bits per shot through `cudaq::run`.

```sh
bin/llvqm export examples/first-hit-v2.llqir --to cudaq -o retry.cpp
nvq++ --target qpp-cpu retry.cpp -o retry
./retry true

bin/llvqm export examples/feedback-v2.llq --to cudaq --input-bits 16 -o feedback.cpp
nvq++ --target qpp-cpu feedback.cpp -o feedback
./feedback 3
```

The example main counts 1,024 returned vectors and prints
`sample PUBLIC_BITS COUNT` per distinct result. An empty result prints
`-`. The feedback example returns the parity of the measurements and
the measured spectator, so each result should be `00` or `11`.
The kernel updates the same wires across loop iterations. The program
counter is read once per iteration and each edge saves its arguments
before updating the next frame. Each measurement is converted to a Boolean
at its instruction. Public bits follow the declared register order.

* Supply fixed values with `--inputs '{"rounds":"3"}'` to remove those
  ports. Pass remaining inputs in declaration order as `true`, `false`
  or canonical unsigned decimal strings. Bind gate parameters with
  `--bind`. Angle literals use the checked binary64 realization.
* Set `--input-bits N` for open natural inputs. The checker verifies
  [all arithmetic bounds](ClassicalControl.md#direct-export) on this
  domain, including back edges. Unbounded values, host calls and explicit
  `fail` terminators prevent export.
* Define `LLVQM_CUDAQ_LIBRARY` to omit main. Call
  `llvqm_run(shots, ...)` to enforce the certified input domain before
  invoking `llvqm_control`. The internal kernel assumes valid inputs.
  There is no step budget, pause protocol or amplitude readout in the
  generated executable. Use a [live session](QJIT.md#version-2-control)
  for those operations.
* Barriers emit no operation. A zero-wire global phase uses one auxiliary
  wire for the scalar gate decomposition. A purely classical program
  needs no wire. Successful emission is independent of a target's support
  for classical operations, adaptive execution and return types.

## Version 1 interface and readout

- `__qpu__ void llvqm_apply(cudaq::qview<> q)` applies the coherent
  operator to the caller's distinct wires in logical order. Supply exactly
  the number of wires in the header comment. Define
  `LLVQM_CUDAQ_LIBRARY` to omit the example main when including the file
  in a larger CUDA-Q translation unit.
- `llvqm_state()` allocates zero-initialized wires and calls the kernel.
  The host requests [state amplitudes](https://nvidia.github.io/cuda-quantum/latest/using/examples/executing_kernels.html#get-state)
  by passing the bits of index i to `state.amplitude` in wire order.
  The weight of q[k] is 2ᵏ. This avoids assuming the simulator's storage
  order. The output is `amplitude i real imaginary`.
- `llvqm_read()` measures the complete register after the coherent call.
  The host prints `sample full-key public-key count` for 1024 shots. The
  leftmost character is q[0]. `llvqm_public(raw)` resolves measurement
  IDs, constants, repeated results and omitted wires in the declared
  public register order. An empty public result is printed as `-`.
  Rows are grouped by full key. Sum their counts for each public key.
  No extra wire permutation is inserted.

## Version 1 domain and exact correspondence

The example supports 1 through 20 wires. It accepts the standard complex
profile and the complex embedding of a checked `llvqm.dyadic/k` stage
for k ≥ 3. The kernel validates the stage and bound angles before
optimization. Only the declared passes run with their required laws
(see [Verification](Verification.md)). The finite field realization is
outside this simulator interface.
Unconditional jumps are allowed. Barriers fence LLVQM optimization and
are omitted from the generated C++ because they have no operator.
Feedback, reset and gates
after measurement are rejected, including gates that could cancel in
optimization. Supply every binding before export. Each closed angle is
a sum of rational radians and a rational multiple of π. Lean reduces the
π coefficient exactly using each argument's phase-preserving period before
C++ emission. In particular, controlled Rz has period 4π. If a nonzero π
term remains, the rational radian part must have magnitude at most 16,
to avoid losing the π term when adding large radians in C++. Both reduced
coefficients, including any derived halves, must be dyadic with absolute
numerator and denominator at most 2⁵³. Expressions retain those fractions
and `M_PI` in C++. This excludes an implicit conversion of an arbitrary
exact angle to a decimal literal.

| LLVQM | CUDA-Q operation in execution order |
| --- | --- |
| id, X, Y, Z, H, S, T, SWAP, Rx, Ry, Rz | Omit id and use the corresponding gates |
| sdg, tdg, sx | r1(−π/2), r1(−π/4), or H then S then H |
| p, cp | r1 or its controlled form |
| cx, cy, cz, ch, ccx, crx, cry, crz | The corresponding controlled gate with controls first |
| cswap | Three controlled X operations with the outer control on each |
| U(θ, φ, λ) | r1(λ), ry(θ), r1(φ) |
| cu(θ, φ, λ, γ) | Controlled U decomposition and r1(γ) on the control |
| gphase(a) | r1(a), X, r1(a), X on wire 0 |
| u3 | U with three global phases −θ/2, −φ/2 and −λ/2 |

The gphase sequence multiplies both basis states by exp(i a). Keeping
that scalar matters when the kernel itself is controlled. The mapping
describes ideal operations. The simulator evaluates the expressions in
floating point, including the approximation of π. Numerical tests do
not prove the writer correct or qualify hardware. The Lean statements
cover the input operators and exact optimization under their stated
hypotheses. See [Phase](Phase.md) for the scalar convention.

On macOS with Xcode, if the packaged driver cannot find SDK headers or
read the platform stubs, set `SDKROOT=$(xcrun --show-sdk-path)`, export
`CUDAQ_SYSROOT_PATH="$SDKROOT"` and `NVQPP_LD_PATH=/usr/bin/ld`, then
add `-isysroot"$SDKROOT"` to the CPU compiler invocation.

## Reproduce the simulator checks

Build LLVQM with `lake build`, activate its Python environment and put the
SDK's `nvq++` on PATH. On macOS also export the variables above. Run each
target separately from the source root.

```sh
python3.12 ci/check_cudaq.py --target qpp-cpu > cpu.json
python3.12 ci/check_cudaq.py --target nvidia > gpu.json
```

The [runner](../ci/check_cudaq.py) compiles the generated translation
units in a temporary directory and runs them locally. Besides the version 1
checks, it compares the version 2 retry parity and feedback correlations
against their expected distributions. It also compiles
a separate caller of `llvqm_apply` under `cudaq::control` and checks the
actual state precision and processor. It requests
[FP64 on NVIDIA](https://nvidia.github.io/cuda-quantum/latest/using/backends/sims/svsims.html).
Exit 0 denotes a pass, 1 a failed check or execution, and 3 an unavailable
compiler or target. A missing target leaves the case list empty. No
simulator is required by the ordinary test suite.

## Recorded control run

The [CPU report](cudaq/qpp-cpu-control.json) records all 17 cases and
external coherent control on macOS arm64 in FP64. The compiler came
from the [CUDA-Q 0.17.0 release](https://github.com/NVIDIA/cuda-quantum/releases/tag/0.17.0)
(`install_cuda_quantum_darwin-0.17.0.arm64`). The installer matched the
release SHA-256 digest
`b6dac5b01ad11b163413d07f46628166658c820c8524764fccb9ccacd4204fb2`.
This build prints a commit in `nvq++ --version` without a version number.

| Kernel | Observed in 1,024 shots | Expected |
| --- | --- | --- |
| `first-hit-v2`, want true | 320 even and 704 odd | A fair retry has odd length with probability 2/3. |
| `feedback-v2`, 3 rounds | 529 results of `00` and 495 of `11` | The two bits agree, each outcome has probability 1/2. |

The runner checks legal keys, sample totals and absolute frequency errors
below 0.125. Counts vary across runs. The control cases have only been
tested here with `qpp-cpu`. The older NVIDIA report below covers version 1.

## Recorded version 1 simulator runs

Both runs used the [CUDA-Q 0.17.0 C++ SDK](https://github.com/NVIDIA/cuda-quantum/releases/tag/0.17.0)
for CUDA 13 on Ubuntu 26.04.1 x86_64 with CUDA 13.5 and driver 620.70.10.
The NVIDIA run used one A100 80GB PCIe. The external caller checked
`state.get_precision()` and `state.is_on_gpu()` for each target.

For [issue #112](https://github.com/llvqm/llvqm-project/issues/112), the
[LLVQM source tree at 50b69b7](https://github.com/llvqm/llvqm-project/tree/50b69b7756a7d4f3ae642f5f26bcb4bf1db04ed6)
generated the C++ and expected amplitudes on macOS arm64. A portable
version of the runner read these inputs on Linux, compiled each translation
unit with `nvq++` and ran the same numerical and readout checks there.
The SHA-256 hashes of all 15 generated cases and the coherent kernel match
the [earlier CPU record](https://github.com/llvqm/llvqm-project/blob/50b69b7756a7d4f3ae642f5f26bcb4bf1db04ed6/docs/cudaq/qpp-cpu.json).
Sample counts can vary between runs.

| Target and record | Precision | Absolute amplitude tolerance | Outcome |
| --- | --- | --- | --- |
| [qpp-cpu](cudaq/qpp-cpu.json) | FP64 verified | 10⁻¹⁰ | All 15 cases and external control passed. Maximum error 1.89 × 10⁻¹⁵. |
| [nvidia](cudaq/nvidia.json) | FP64 verified | 10⁻¹⁰ | All 15 cases and external control passed. Maximum error 1.78 × 10⁻¹⁵. |

The checks compare ordered complex amplitudes without adjusting any
phase. Each sampled circuit uses 1024 shots. Deterministic outcomes must
account for every shot. For each QFT circuit all four keys must occur,
with each frequency strictly within 0.125 of 0.25.

| Input or circuit | Required result |
| --- | --- |
| Zero, X₀, X₁, both | Indices 0, 1, 2, 3 and full keys `00`, `10`, `01`, `11` respectively |
| X₀ with reversed public slots | Index 1, full key `10`, public key `01` |
| X₀ then CNOT 0→1 or 1→0 | `11` or `10`, respectively |
| Positive two-wire QFT on `10` with final SWAP | (1, i, −1, −i)/2. Reversing the sign or omitting SWAP must fail this comparison even though the probabilities agree. |
| Measured C₁, C₄, C₈ after X₀ | At index 1, the amplitudes are (1+i)/√2, −1, 1 respectively |
| Controlled C₄ on a plus control, measured in the X basis | Full key `10000` and public key `1`. The separate coherent caller must also end at index 1. |
| All 29 source gates in one three-wire circuit | Match every amplitude of the original flow in the Lean executor. The raw samples have empty public output. |

Both targets rejected the wrong-sign and missing-SWAP circuits as the
positive QFT. For controlled C₄, all 1024 shots produced `10000` with
public result `1` on each target. The maximum amplitude error of the
separate external control test was 6.66 × 10⁻¹⁶ on CPU and 5.55 × 10⁻¹⁶
on GPU.
