# LLVQM developer archive third-party notices

LLVQM uses Lean 4.36.0. The Lean executables include the Lean runtime,
GMP, libuv, mimalloc, CaDiCaL and LLVM runtime libraries. Linux provides
glibc. See `lean/LICENSE` and `lean/LICENSES` in the bundle
for the notices supplied with the Lean toolchain.

- [libuv 1.48.0](https://github.com/libuv/libuv/tree/v1.48.0) is pinned by
  [Lean's distribution build](https://github.com/leanprover/lean4/blob/v4.36.0/flake.nix).
  See [LICENSE](libuv/LICENSE), [LICENSE-extra](libuv/LICENSE-extra)
  and the notices from [include/uv/tree.h](libuv/tree-license.txt)
  and [src/inet.c](libuv/inet-license.txt).
- [mimalloc 3.4.5](https://github.com/microsoft/mimalloc/tree/v3.4.5) is pinned by
  [Lean's build configuration](https://github.com/leanprover/lean4/blob/v4.36.0/CMakeLists.txt).
  See [LICENSE](mimalloc/LICENSE). The distributed header credits
  Microsoft Research and Daan Leijen, copyright 2018–2026.

## Rust linker

The prebuilt `llvqm-link` uses the standard library described in
[COPYRIGHT-library.html](rust/COPYRIGHT-library.html). See
[crates.json](rust/crates.json) for each crate's version, license
expression and full notices. The component includes
[Cargo.lock](rust/Cargo.lock) and the [toolchain pin](rust/rust-toolchain.toml).
To rebuild, use rustup with the pinned toolchain in `native/qlink` and
run `cargo build --locked --release`. The bundle recipe uses a native
target triple and verifies the resulting executable's library dependencies.

## Rebuild and relink

Use the exact LLVQM source archive and commit identified in `BUNDLE.json`.
Install Python 3.12 and the [Lean toolchain](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
specified in `lean-toolchain`. In a fresh source extraction run `lake build`.
Lake compiles the Lean modules and links `llvqm` and `llvqm-checker` in
`.lake/build/bin`. Keep
the build tree for the generated C, object files and linker response file.
Use `lake -v build` for the compiler and linker commands.

For a replacement static library such as GMP, work on a private copy
of the toolchain. Lean's [Linux setup](https://github.com/leanprover/lean4/blob/v4.36.0/script/prepare-llvm-linux.sh)
places `libgmp.a` and `libuv.a` under `lib`. Install your compatible
replacement there or rebuild the [toolchain from source](https://github.com/leanprover/lean4/tree/v4.36.0).
Put its `bin` first on PATH and confirm the location with `lean --print-prefix`.
Run `lake -v build` in another fresh extraction to force compilation and
relinking, then run `lake test`. The source distribution includes the
bundle recipe in `ci/linux_bundle.py`. Rebuilt files require their own
verification and release decision.
