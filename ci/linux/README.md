# LLVQM @VERSION@ for Linux x86_64

## Run a circuit

Extract the archive and run the following from its top-level directory on a
glibc-based x86_64 Linux system. The native Lean driver and checker are
prebuilt. The commands below work without Python, Lean or Lake on PATH.

```sh
bin/llvqm --version
bin/llvqm run examples/bell.llqir --samples .25,.25
bin/llvqm run examples/adaptive.llqir --samples .25,.75,.25,.75
```

Expect `llvqm @VERSION@`, `11` and `111`. Keep the
whole directory together, including the hidden `.lake` directory. To run
the CLI elsewhere, add `$PWD/bin` to `PATH` or symlink `bin/llvqm`.

## Compile Lean circuit source

For trusted `.llq` files, put Lean @LEAN@ on `PATH`. If you have elan,
install the pinned toolchain once. LLVQM's own modules are already built.

```sh
elan toolchain install "$(cat lean-toolchain)"
bin/llvqm run examples/bell.llq --samples .25,.25
```

Lean source, compiled `.oq` modules, `.aq` libraries and entry expressions can run code. Use only trusted inputs.
Run `bin/llvqm -c examples/bell.llq` to create `bell.oq` in the current
directory, or add `-o build/Bell.oq` to set the output path.
Use `bin/llvqm -c A.llq B.llq` to generate `A.oq` and `B.oq` in dependency order.
Each object carries an LLVQM ABI v1 manifest. Run
`bin/qlink --check-abi bell.oq` to check compatibility without LLVM.
Linking performs the same checks automatically. Rebuild older objects that
lack a manifest.

With `clang`, `llvm-link`, `opt` and the system C development tools installed,
run `bin/llvqm examples/bell.llq -o bell` to produce a standalone simulator.
Run `./bell --samples .25,.25` to print `11`. Omit `-o bell` for `a.out`.
Use `bin/llvqm examples/qlink/Prepare.llq examples/qlink/Bell.llq -o app`
to compile both sources into temporary objects and link them in one step.
To reuse the preparation module from a static library, run these commands.

```sh
bin/llvqm -c examples/qlink/Prepare.llq examples/qlink/Read.llq
bin/qar rcs libpair.aq Prepare.oq Read.oq
bin/llvqm examples/qlink/Bell.llq -L . -lpair -o app
```

Use `bin/qnm libpair.aq`, `bin/qobjdump app` or `bin/qsize app` for
offline inspection. `bin/qstrip -o copy/app app` leaves the original
file and any debug companion intact.

Add `--linker=rust` to the final link command to use the prebuilt
`.lake/build/bin/llvqm-link`. The default in this developer archive is
`--linker=lean`.
Both use the same host tools. There is no Cargo or rustup requirement
on the installation host. For example, with the Lean toolchain installed
run `bin/qlink --linker=rust examples/parity-v2.llcir -o parity`.

At link time `-flto` enables logical optimization across coherent
`--stage` inputs. `-fhost-lto` separately enables LLVM full LTO of the
executable. Version 1 needs a matching LLD, such as `lld-18` with
`clang-18`. Use `@FILE` to read quoted arguments in place.

Use `bin/llvqm -S examples/bell.llq` to save `bell.llqir` without running LLVM.
Use `bin/llvqm -S --stage qir examples/bell.llq` to write `bell.qir`.
With the native build tools, `--stage all` also saves linked LLVM IR,
bitcode and host assembly.
Use `bin/llvqm -### examples/bell.llq -o bell` to preview the build.
Replace `-###` with `-v -save-temps` to build and keep the intermediate
files in `bell.temps/`.
To link a saved circuit without an external Lean compiler, run
`bin/llvqm examples/bell.llqir -o bell`. See `bin/qlink --help` for link options.

## Link a version 2 program

Keep `leanc` from the pinned Lean toolchain and the system development
tools on `PATH` when linking. The archive includes LLVQM's static runtime.

```sh
bin/llvqm -c examples/host-v2.llc
bin/qlink -Og host-v2.oq -o factor
./factor --inputs '{"n":"25"}'
./factor --inputs '{"n":"29"}'
```

Expect `1` and `0`. Only `factor` and the target system libraries are needed
to run it. For a portable version 2 definition use `-S` to save data IR.
Definitions that call Lean hosts require a native link to carry their code.

## Compile and verify offline device files

Use `bin/llvqm -march=h2 examples/device/feedback.llq -o feedback.bc`
for a loop-free LLQ 2 controller. `bin/llvqm profile --help` describes
how to collect frequencies and replay placement comparisons offline.

On Ubuntu 24.04 install `build-essential`, `clang-18` and `llvm-18`.

```sh
export LLVM_BIN=/usr/lib/llvm-18/bin
bin/llvqm build examples/bell.llqir --target all --jit --samples .25,.25 \
  --report bell.html --json > bell.json
bin/llvqm verify-build bell.json
```

Expect three rechecked files. Keep the build directory with the JSON
record. Open `bell.html` locally to inspect the results in English or
Japanese. These checks use pinned IBM Kingston, IonQ Forte and Quantinuum
H2-1 profiles. No hardware job is submitted.

For the optional Python API install Python 3.12 with venv support and run
these commands from the extracted root.

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install -r python/requirements.txt \
  -r python/requirements-h2.txt -r python/requirements-metrics.txt
.venv/bin/python -m pip check
PYTHONPATH=python .venv/bin/python
```

Read the [guide](https://github.com/llvqm/llvqm-project/blob/@COMMIT@/docs/Guide.md)
and [build reference](https://github.com/llvqm/llvqm-project/blob/@COMMIT@/docs/Build.md).

## Switch models in a running host

With the pinned Lean and LLVM tools above, run the trusted example once
and send three requests through the same host.

```sh
bin/llvqm qjit examples/runtime-family.llq --samples .25 \
  --request '{"model":"R3"}' --request '{"model":"Rinf"}' --request '{"model":"R3"}'
```

The three JSON lines have stages 3, 4 and 3. Their `decoded` fields are
`[false]`, `[true]` and `[false]`. See the [qJIT guide](https://github.com/llvqm/llvqm-project/blob/@COMMIT@/docs/QJIT.md)
for the coefficient models and the Python session API.

## Distribution

Built for Linux x86_64 with Lean @LEAN@. The launcher
`bin/llvqm` uses the ELF executables `llvqm`, `llvqm-checker` and `llvqm-link` in
`.lake/build/bin`. The package includes compiled LLVQM modules, Python
code, report assets, runtime C source, profiles and examples. This developer
archive uses the system OpenSSL command for digests. Building objects and
reading compressed archive members use the C toolchain, OpenSSL and zlib
development headers. The optional Python API and native compiler integrations
have separate dependencies as described above.

Built by [ci/linux_bundle.py](https://github.com/llvqm/llvqm-project/blob/@COMMIT@/ci/linux_bundle.py)
from commit `@COMMIT@`. The source archive
`llvqm-@VERSION@.tar.gz` has SHA-256
`@SOURCE@`. Keep that archive for rebuilding.
`BUNDLE.json` includes its hash and a SHA-256 for each payload file.
The `rustLinker.files` inventory lists the whole Rust linker component
for embedding at the same relative paths, including its notices.
For a published download compare the archive against the separate
[release record](https://github.com/llvqm/llvqm-project/tree/main/docs/releases)
before unpacking. A development build can have a different hash from the
published version even when their filenames agree.

See LICENSE and NOTICE for LLVQM and
[third-party notices and rebuilding](third-party/NOTICE.md) for the
compiler, runtime and linked libraries.
