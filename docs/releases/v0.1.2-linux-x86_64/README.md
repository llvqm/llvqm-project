# LLVQM v0.1.2 for Linux x86_64

**[PASS](../v0.1.2-linux-x86_64-assessment.json)** for `llvqm-0.1.2-linux-x86_64.tar.gz`.
The [inventory](../v0.1.2-linux-x86_64-candidate.json),
[smoke log](smoke.log) and [independent review](../v0.1.2-linux-x86_64-review.json)
identify this archive built from the [source candidate](../v0.1.2.md)
at [`d58f261b`](https://github.com/llvqm/llvqm-project/commit/d58f261b5cfae8f8a79fa46488d6af8437676c6c).

| Item | SHA-256 |
| --- | --- |
| Linux archive | `462f59958d36247693e049385900542171cbcf56b34d964fb38e292d3d1d47c6` |
| ELF executable | `83787fa9568d6984bdce22bcc52c6706d538da2e6045ef7c327e6c8d5c01eef7` |
| Source archive | `1ab29168b828bf071285a129a99d52d98dcde5234f6d6c9a3ef9a8bc432f0dca` |

## Startup

Verify the archive digest before extraction. Use a glibc-based x86_64
Linux host with Python 3.12 on PATH as `python3`. Keep the hidden
`.lake` directory when moving the extracted files.

```sh
tar -xzf llvqm-0.1.2-linux-x86_64.tar.gz
cd llvqm-0.1.2-linux-x86_64
bin/llvqm --version
bin/llvqm run examples/bell.llqir --samples .25,.25
```

Expect `llvqm 0.1.2` and `11`. The bundled README covers Lean source,
LLVM, adapters and [third-party notices](../../../ci/linux/NOTICE.md).
Only run trusted Lean source.

## Verification

- The [builder](../../../ci/linux_bundle.py) ran with `--adapters` on Ubuntu
  24.04 x86_64 with Lean 4.36.0, LLVM 18.1.3 and Python 3.12.3. It checked
  all 149 files including the ELF executable, compiled modules, notices
  and `BUNDLE.json`. The [branch build](https://github.com/llvqm/llvqm-project/actions/runs/51049261577/job/157616909665)
  reported the same archive digest. Other builds can differ, including
  the PR build with its merge commit. Only the listed digest is approved.
- Four examples recompiled to identical IR after relocation. The Bell
  JIT, HTML report and all three device readbacks passed. A running qJIT
  host switched from R3 to Rinf and back and returned bits 0, 1 and 0.
- In a clean Debian 12 x86_64 container with glibc 2.36 and Python 3.12.16,
  the CLI and Python API returned `11`, `10` and `111` for Bell, ordered
  readout and adaptive control. Lean, Lake and LLVM tools were absent.
  Both interfaces exported identical CUDA-Q C++ without the SDK. See the
  [v0.1.2 exception](../v0.1.2.md#cuda-q-exception-for-v012).
  Both local Linux containers used Rosetta on Apple silicon.
- The measured four-wire example emitted identical portable IR and
  CUDA-Q C++ on Linux and macOS. Both systems rechecked nine files across
  exact, projective and optional spare-qubit builds. All three targets
  chose wire 5 in the spare-qubit example. Verification rejected modified
  phase contracts.

## Reproduce the decision

Place the exact source and Linux archives under `dist/` in a checkout with
these records. The [Linux assessment](../../../evaluation/linux_decision.py)
checks identity, files, smoke evidence and the agent decision offline.
It returned `pass` with exit code 0.

```sh
python3.12 evaluation/linux_decision.py \
  dist/llvqm-0.1.2-linux-x86_64.tar.gz dist/llvqm-0.1.2.tar.gz
```
