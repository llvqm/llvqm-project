# Recheck the v0.1.0 decision

The [candidate record](../docs/releases/v0.1.0-candidate.json) is a snapshot of the two successful GitHub Actions runs for the tested source. The [decision](../docs/releases/v0.1.0.md) separates engineering results from the deferred UX comparison. This directory and the decision records stay outside the source archive so recording a decision leaves the candidate bytes unchanged.

## Reproduce the technical checks

Use the checkout containing this assessment, Python 3.12 and the [full dependencies](../README.md#compile-for-three-devices). Use a matching LLVM and Clang and set `LLVM_BIN` as described there. From the checkout root, run the following in a fresh shell. If you already have a trusted candidate archive, skip the first packaging command and verify its SHA-256 against the candidate record before extraction.

```sh
python3.12 ci/package.py
archive="$PWD/dist/llvqm-0.1.0.tar.gz"
python3.12 ci/package.py --check "$archive"
work="$(mktemp -d)"
tar -xzf "$archive" -C "$work"
export SUITE_ROOT="$work/llvqm-0.1.0"
python3.12 -m venv "$work/env"
python="$work/env/bin/python"
"$python" -m pip install -r "$SUITE_ROOT/python/requirements.txt" \
  -r "$SUITE_ROOT/python/requirements-h2.txt" -r "$SUITE_ROOT/python/requirements-metrics.txt"
"$python" -m pip check
(cd "$SUITE_ROOT/proofs" && lake exe cache get)
"$python" "$SUITE_ROOT/ci/check_candidate.py" "$archive" --output "$PWD/dist/checks"
"$python" -m unittest discover -s evaluation -v
```

Use the verification directory printed by the candidate check. Keep its files and run directories together. Substitute that directory for `candidate-ID`.

```sh
evidence="$PWD/dist/checks/candidate-ID"
LLVQM_ROOT="$SUITE_ROOT" "$python" evaluation/decision.py "$archive" "$evidence"
```

The assessment checks source bytes and digests, the recorded CI snapshot, local test counts, permitted axioms and the audited theorem. It reads the saved build and HTML for both examples, checks the receipts, reconstructs each winning proposal and reads the six physical files again. It supports moving an entire evidence directory. It reads the retained Actions results offline. Inspect the linked jobs to confirm their provenance. Hashes require a trusted reference.

The current decision is **HOLD**. Exit 3 means the decision remains open, including when the archive identity cannot be confirmed. A failed engineering gate gives exit 1. The automated tests check these outcomes. The developer study is suspended and no replacement has been selected. The assessment cannot promote a build to a published release.
