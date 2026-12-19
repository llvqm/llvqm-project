# Retained Linux x86_64 evidence for LLVQM v0.1.0

The [published download](https://github.com/llvqm/llvqm-project/releases/tag/v0.1.0)
has SHA-256 `da1f21fd01a64972109156e66b080e587403907adf5170ee3de037efc07c7135`.
The [original decision](../v0.1.0-linux-x86_64-review.json) names this same digest.
The [reference](../v0.1.0-linux-x86_64-candidate.json) records the commit, source
archive and inventory digests, Lean toolchain download and per-file hashes.
The inventory was reconstructed from the published bytes. The release itself
has no embedded inventory.

- The [archive check](binary-archive-audit.log) found 53 identical source files,
  60 compiled module files, one x86_64 executable, four portable examples,
  the [bundle README](README-linux.md) and two Lean notice files. The tar
  contains no Python bytecode or `__pycache__` entries. All 30 `.olean` and
  30 `.ilean` hashes matched a fresh macOS arm64 build of tag `v0.1.0`
  with the same Lean version. Python can create
  caches when the published version runs.
- The [Debian 12 check](final-test-linux-clean.log) exercised the relocated
  launcher, CLI, Python API and portable examples with no Lean or Lake on PATH.
- The [Ubuntu 24.04 check](final-test-linux-full.log) compared four fresh exports,
  ran the adaptive example through LLVM and rechecked all three device files.
- The [assessment](../../../evaluation/README.md#linux-x86_64) verifies the
  retained logs against the reference. The [tag workflow](https://github.com/llvqm/llvqm-project/actions/runs/50443167144)
  covered the source candidate. Linux CI packaging was added after this tag.

## Historical scripts

The original [build](build-linux.sh.txt), [packaging](package-linux.sh.txt),
[portable test](test-linux-clean.sh.txt) and [full test](test-linux-full.sh.txt)
scripts are retained as text. They assume disposable Linux environments with
prearranged absolute paths. The packer used four already exported files in
`/tmp`, one for each of `bell`, `order`, `adaptive` and `choose`. Use the
[current recipe](../../../ci/linux_bundle.py) for a new build. It generates
the examples itself, includes the [additional notices](../../../ci/linux/NOTICE.md)
and records its inputs. A changed build needs its own decision.
