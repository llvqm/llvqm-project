# LLVQM 0.1.0 for Linux x86_64

## Run a circuit

Extract the archive and run the following from its top-level directory on a
glibc-based x86_64 Linux system with Python 3.12 available as `python3`.
The native executable is prebuilt. The portable circuit examples only need
the Python standard library for these commands.

```sh
bin/llvqm --version
bin/llvqm run examples/bell.llqir --samples .25,.25
bin/llvqm run examples/adaptive.llqir --samples .25,.75,.25,.75
```

Expect `llvqm 0.1.0`, `11` and `111`. To use another Python path, set
`LLVQM_PYTHON` to the absolute path of a Python 3.12 executable. Keep the
whole directory together, including the hidden `.lake` directory. To run
the CLI elsewhere, add `$PWD/bin` to `PATH` from the extracted root.

## Compile Lean circuit source

For trusted `.llq` files, put Lean 4.36.0 on `PATH`. If you have elan,
install the pinned toolchain once. LLVQM's own modules are already built.

```sh
elan toolchain install "$(cat lean-toolchain)"
bin/llvqm run examples/bell.llq --samples .25,.25
```

Lean source and entry expressions can run code. Use only trusted inputs.

## Compile and verify offline device files

On Ubuntu 24.04 install `python3.12-venv`, `build-essential`, `clang-18` and
`llvm-18`. Install the adapters in a local virtual environment.

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install -r python/requirements.txt \
  -r python/requirements-h2.txt -r python/requirements-metrics.txt
.venv/bin/python -m pip check
export LLVM_BIN=/usr/lib/llvm-18/bin
bin/llvqm build examples/bell.llqir --target all --jit --samples .25,.25 \
  --report bell.html --json > bell.json
bin/llvqm verify-build bell.json
```

Expect three rechecked files. Keep the build directory with the JSON
record. Open `bell.html` locally to inspect the results in English or
Japanese. These checks use pinned IBM Kingston, IonQ Forte and Quantinuum
H2-1 profiles. No hardware job is submitted.

For the Python API, use `PYTHONPATH=python .venv/bin/python` from the
extracted root. Read the [guide](https://github.com/llvqm/llvqm-project/blob/v0.1.0/docs/Guide.md)
and [build reference](https://github.com/llvqm/llvqm-project/blob/v0.1.0/docs/Build.md).

## Distribution

Built for Linux x86_64 on Ubuntu 24.04 with Lean 4.36.0. The launcher
`bin/llvqm` uses the ELF executable `.lake/build/bin/llvqm`. The package
includes compiled LLVQM modules, Python code, report assets, runtime C
source, profiles and examples. Python, the Lean toolchain, LLVM, Clang
and third-party Python adapters are external dependencies.

The source release is `llvqm-0.1.0.tar.gz` with SHA-256
`4880f047379a1b2d7d12ac2fc928fa65c467e1ae18636348ba9b3640410da324`.
For the full source tree, tests, and Lean proofs, see the
[release](https://github.com/llvqm/llvqm-project/releases/tag/v0.1.0).
The prebuilt files supplement the source distribution described in its documentation.

See LICENSE and NOTICE for LLVQM, plus third-party/lean/LICENSE and
third-party/lean/LICENSES for the compiler and runtime notices.
