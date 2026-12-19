# LLVQM v0.1.1 for Linux x86_64

**PASS** for `llvqm-0.1.1-linux-x86_64.tar.gz`. The [file inventory](../v0.1.1-linux-x86_64-candidate.json),
[smoke test log](smoke.log) and [independent review](../v0.1.1-linux-x86_64-review.json)
cover the exact Linux archive built from [tag v0.1.1](https://github.com/llvqm/llvqm-project/tree/v0.1.1)
at `47d9e4fb3c4546f24463e7473280a8f644838788`. The [source decision](../v0.1.1.md) is separate.

| Artifact | SHA-256 |
| --- | --- |
| Linux archive | `ce6aa273bd7fe79e37e124d82c0cf181ac0704972c46e9f16f361e6e9ec7a5d3` |
| Source archive | `3c0dfe07ada6466da012853683963e8e3f8a0a32b5169a0ac0c0dc0fe8e24e87` |

## Checks

- The [build recipe](../../../ci/linux_bundle.py) ran with `--adapters` on Ubuntu 24.04 x86_64
  using Lean 4.36.0, Python 3.12.3 and LLVM 18.1.3. It checked the 141 files including
  `BUNDLE.json`, the x86_64 ELF executable, compiled modules, source files and third-party notices.
  Four Lean examples recompiled with identical IR after relocation. The Bell JIT,
  HTML report and readback for IBM Kingston, IonQ Forte and Quantinuum H2-1 passed.
- A clean Debian 12 x86_64 container with Python 3.12.16 returned `11` for Bell,
  `10` for ordered readout and `111` for the adaptive circuit without Lean or Lake.
  CLI and Python CUDA-Q exports matched without the SDK installed.
  Both Linux containers used Rosetta on Apple silicon.
- The measured C₄ example with X₀ produced identical IR and CUDA-Q C++ on Linux and macOS.
  All three device files passed `verify-build` in projective mode with residual ζ₈⁴ = −1.
  The compiled `PhaseFamily.olean` includes its build path. A fresh build at the same
  path reproduced its digest. A changed archive requires a fresh review.

## Verify the downloads

From a checkout containing this record, place the two named archives from
[GitHub Releases](https://github.com/llvqm/llvqm-project/releases/tag/v0.1.1)
under `dist/`. The [assessment](../../../evaluation/linux_decision.py) reads the
archives and retained results without executing the Linux binary.

```sh
python3.12 evaluation/linux_decision.py \
  dist/llvqm-0.1.1-linux-x86_64.tar.gz dist/llvqm-0.1.1.tar.gz
```

See the [bundle instructions](../../Verification.md#check-a-linux-x86_64-bundle)
for the build dependencies and relocation checks.
