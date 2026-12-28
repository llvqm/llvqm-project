# LLVQM @VERSION@ developer archive for @HOST@

Keep this directory together, including the hidden `.lake` tree. This
development archive has no Developer ID signature or notarization.
Use a matching native Mac. See the minimum system versions in
`BUNDLE.json` under `images` and `rustLinker.image`.

The public commands run the native Lean driver. The optional Python API
uses Python 3.12. This archive also supplies a compiled Rust linker.
No Rust toolchain or first-run download is needed.

```sh
bin/llvqm --version
bin/llvqm run examples/bell.llqir --samples .25,.25
bin/qlink --linker=rust -### examples/bell.llqir -o bell
```

## Build a standalone application

Install a matching LLVM toolset with Clang, llvm-link and opt and the
system developer tools. Set `LLVM_BIN` to the toolset's bin directory.

```sh
bin/qlink --linker=rust examples/bell.llqir -o bell
./bell --samples .25,.25
```

Expect `11`. Compiling source and linking Lean callbacks require the
pinned Lean @LEAN@ toolchain including `leanc`. Use only trusted Lean
sources, objects, archives and entry expressions.

```sh
bin/qlink --linker=rust -fhost-lto examples/parity-v2.llcir -o parity
./parity --inputs '{"n":"7"}'
```

Expect `1`. For a different Mac CPU, add `-arch arm64` or `-arch x86_64`.
Version 2 cross-links also need `--lean-sdk DIR` pointing to the matching
target Lean SDK. The package includes the generated runtime C inputs for
this step. The application only needs the target system libraries.

## Inventory

`BUNDLE.json` records the files and their SHA-256 values. Its
`rustLinker.files` lists the relocatable linker component and notices
for embedding under the same relative paths. See `third-party/NOTICE.md`,
`third-party/rust/crates.json` and `third-party/rust/COPYRIGHT-library.html`.

Source revision `@COMMIT@`. Source archive SHA-256 `@SOURCE@`.
