# CUDA-Q C++ export

This optional output uses the [CUDA-Q 0.17.0 SDK](https://github.com/NVIDIA/cuda-quantum/releases/tag/0.17.0).
Generating the source requires only the usual LLVQM installation. It reads
checked, concrete IR, binds angles, checks the export profile and runs the
ordinary exact optimizer. It never contacts a simulator or sends a job.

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

## Interface and readout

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

## Domain and exact correspondence

The example supports 1 through 20 wires. It accepts the standard complex
profile and the complex embedding of a checked `llvqm.dyadic/k` stage
for k ≥ 3. The kernel validates the stage and bound angles before
optimization. Only the declared passes run with their required laws
(see [Verification](Verification.md)). The finite field realization is
outside this simulator interface.
Unconditional jumps are allowed. Feedback, reset, barriers and gates
after measurement are rejected, including gates that could cancel in
optimization. Supply every binding before export. Each closed angle is
a sum of rational radians and a rational multiple of π. Both reduced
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
