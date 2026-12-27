# LLVQM v0.1.3 for Linux x86_64

**[PASS](../v0.1.3-linux-x86_64-assessment.json)** for
`llvqm-0.1.3-linux-x86_64.tar.gz`. The [candidate record](../v0.1.3-linux-x86_64-candidate.json),
[smoke log](smoke.log) and [independent review](../v0.1.3-linux-x86_64-review.json)
cover the [branch build](https://github.com/llvqm/llvqm-project/actions/runs/52100231822/job/161099199431)
of [`b9539f8f5d3e`](https://github.com/llvqm/llvqm-project/commit/b9539f8f5d3eb0e0d12f3f67a054fbc84284544d).
The [source assessment](../v0.1.3.md) records the matching inputs.
The PR build embeds a merge commit and has a different archive hash.

| Item | SHA-256 |
| --- | --- |
| Linux x86_64 archive | `6e24627b4c374c141b613f79dbe5832b61bd9ccea44ab204d5304a6b0b83257e` |
| CLI executable | `e60c8e79b90d2337541eb28d06bd1fd5026605cad3f01ed24984d70433dea837` |
| Data checker | `c49766dc1022c115a22577d6a9eb45a8f8f7ae69e75ab5d8aca1c7d68402252e` |
| Source archive | `16ec2a8c249cbe40d55ca5dca33da888e2d4f6b3659764449ea088822e2e1caf` |

## Run an example

Use a glibc-based x86_64 Linux system with Python 3.12 available as
`python3`. Extract the complete directory, including `.lake`. From the
directory containing the archive and its checksum, run the following.

```sh
sha256sum -c llvqm-0.1.3-linux-x86_64.tar.gz.sha256
tar -xzf llvqm-0.1.3-linux-x86_64.tar.gz
cd llvqm-0.1.3-linux-x86_64
bin/llvqm --version
bin/llvqm run examples/bell.llqir --samples .25,.25
bin/llvqm run examples/adaptive.llqir --samples .25,.75,.25,.75
```

Expect `llvqm 0.1.3`, `11` and `111`. The bundled documentation explains
how to point `LLVQM_PYTHON` at an alternative interpreter and install
the [optional build tools](../../../ci/linux/README.md). Compiling
trusted Lean source requires Lean 4.36.0. Native version 2 linking also
needs `leanc` and the system development tools. Open only trusted Lean
source, objects and archives.

## Verification

- The [bundle checker](../../../ci/linux_bundle.py) verified 296 files
  including `BUNDLE.json`, both x86_64 ELF binaries, modes, digests,
  source correspondence and third-party notices. The generated README
  matched the versioned startup instructions. Lean's license files matched
  the pinned SDK. Both executables name `/lib64/ld-linux-x86-64.so.2`
  as their loader. Their highest required GLIBC symbol version was 2.17.
  Compatibility with older distributions requires separate execution tests.
- On Ubuntu 24.04 the relocated CLI and Python API ran the portable examples
  with Lean and Lake absent from `PATH`. With the pinned toolchain, four
  sources reproduced the saved IR. A new standalone program with a Lean
  host function returned `1` for 25 and `0` for 29. The separately linked
  portable parity program returned `1` for 7. These executables ran with
  an empty `PATH`.
- Bell JIT execution, the HTML report and all three device readbacks
  passed. A relocated qJIT process switched between R3, Rinf and R3,
  producing stages 3, 4 and 3 with decoded bits 0, 1 and 0.

## Recheck the decision

Place both matching archives under `dist/`. Run this command from a
checkout with the corresponding records. It checks the retained evidence
offline and can run on another architecture.

```sh
python3.12 evaluation/linux_decision.py \
  dist/llvqm-0.1.3-linux-x86_64.tar.gz dist/llvqm-0.1.3.tar.gz
```

Only the listed archive is approved. The [v0.1.4 distribution work](https://github.com/llvqm/llvqm-project/issues/209)
includes Python-free packaging, WSL2 qualification and the native Mac packages.
