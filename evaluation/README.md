# Decide whether a candidate is ready for release

For each release, ask one AI agent to review the exact source archive. Give it the version, archive SHA-256, existing check results and an example of the developer workflow. Ask whether anything blocks release and request a short reason. The release decision requires no timed comparison or extra PR review.

Record the answer in `docs/releases/v<VERSION>-review.json` alongside the candidate record. Use the [v0.1.0 review](../docs/releases/v0.1.0-review.json) as a format example. The five fields are `version`, `archive` (SHA-256), `agent`, `decision` (`approve`, `hold` or `reject`) and `reason`. Record only a decision the agent actually gave. The tool reads this trusted record offline. It cannot authenticate its author. For a changed version or archive, ask again.

| Result | Exit | Meaning |
| --- | --- | --- |
| `pass` | 0 | The agent approved this candidate and all engineering checks passed. |
| `hold` | 3 | Confirmation is pending, invalid or stale, the agent requested a hold, or required evidence is unavailable. |
| `fail` | 1 | A check failed or the agent rejected this candidate. |

Development builds can pass CI while the release decision remains on hold. The command uses only the candidate and review records for the current version. It never creates a tag or publishes a release. A pass gives no quantitative evidence about developer performance relative to LLVM.

## Recheck v0.1.0

The [candidate record](../docs/releases/v0.1.0-candidate.json) captures the two successful GitHub Actions runs for the tested source. The [decision](../docs/releases/v0.1.0.md), the review and this directory stay outside the source archive. Recording a decision leaves the candidate bytes unchanged.

### Reproduce the technical checks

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

The current candidate should return `pass` with exit 0. The [comparison protocol in the archived documentation](../docs/UX.md) remains available as a separate experiment. Its results do not enter the release decision.
