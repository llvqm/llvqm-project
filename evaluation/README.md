# Decide whether a candidate is ready for release

For each release, ask one AI agent to review the exact source archive. Give it the version, archive SHA-256, existing check results and an example of the developer workflow. Ask whether anything blocks release and request a short reason. The release decision requires no timed comparison or extra PR review.

Record the answer in `docs/releases/v<VERSION>-review.json` alongside the candidate record. Use the [v0.1.0 review](../docs/releases/v0.1.0-review.json) as a format example. The five fields are `version`, `archive` (SHA-256), `agent`, `decision` (`approve`, `hold` or `reject`) and `reason`. Record only a decision the agent actually gave. The tool reads this trusted record offline. It cannot authenticate its author. For a changed version or archive, ask again.

| Result | Exit | Meaning |
| --- | --- | --- |
| `pass` | 0 | The agent approved this candidate and all engineering checks passed. |
| `hold` | 3 | Confirmation is pending, invalid or stale, the agent requested a hold, or required evidence is unavailable. |
| `fail` | 1 | A check failed or the agent rejected this candidate. |

Development builds can pass CI while the release decision remains on hold. The command uses only the candidate and review records for the current version. It never creates a tag or publishes a release. After a pass, follow the [publication steps](../docs/releases/README.md). A pass gives no quantitative evidence about developer performance relative to LLVM.

## Assess v0.1.5 native distributions

Run the source assessment below first. For the new native Linux archive
and both Mac installers follow the [distribution workflow](../ci/macos/Distribution.md).
Keep the exact four files (source and three binaries) plus the independently
reviewed `index.json` in one directory. Download the final four `report-*`
artifacts and `offline-matrix` into separate subdirectories of `reports`.
Verify the run URLs, job IDs, commit, artifacts and signing team against
trusted records before retaining the digests. Keep the source and
distribution build commit in `commit` of the source reference. The
development branch and PR observation use `head`.

Save `docs/releases/v0.1.5-native-candidate.json` with these fields.
The record and the approval remain outside the source archive.

| Field | Reviewed value |
| --- | --- |
| `schema`, `version` | `llvqm.native-reference/1`, `0.1.5` |
| `revision` | Full main revision of all three builds |
| `buildRun`, `productsRun`, `run` | Original build, Apple workflow and final four-host run IDs as strings |
| `archive` | SHA-256 of `index.json` binding the original Linux bytes and both stapled installers |
| `sourceSha256`, `teamSha256` | SHA-256 of the source archive and of the expected Developer Team ID without a newline |
| `matrixSha256`, `jobsSha256` | SHA-256 of the final `offline-matrix/matrix.json` and `offline-matrix/jobs.json` |

Give the agent the exact index and three archive digests, four reports
and source result. Record its decision in `v0.1.5-native-review.json`
using the five fields above with `archive` set to the index SHA-256.
Keep the source review separate. Any change to a final file or binding
requires a new review. Run from the source assessment environment.

```sh
LLVQM_ROOT="$SUITE_ROOT" "$python" evaluation/native_decision.py \
  "$assets" "$reports" "$evidence"
```

The assessment reopens the files and repeats the join using the retained
job metadata. Both approvals and all four final installation results must
pass. The legacy Linux assessment applies to the older supplementary
layout. Do not use it to approve the native archive.

## Recheck v0.1.3

Use the [source record](../docs/releases/v0.1.3-candidate.json) and
[Linux record](../docs/releases/v0.1.3-linux-x86_64-candidate.json)
with their matching downloads under `dist/`. Follow the
[technical checks](#reproduce-the-technical-checks) for the source archive.
Replace `candidate-ID` with the verification directory name printed by
`ci/check_candidate.py`.

```sh
LLVQM_ROOT="$SUITE_ROOT" "$python" evaluation/decision.py \
  dist/llvqm-0.1.3.tar.gz dist/checks/candidate-ID
"$python" evaluation/linux_decision.py \
  dist/llvqm-0.1.3-linux-x86_64.tar.gz dist/llvqm-0.1.3.tar.gz
```

The [source assessment](../docs/releases/v0.1.3.md) and
[Linux assessment](../docs/releases/v0.1.3-linux-x86_64/README.md)
apply to separate archives. The Linux archive embeds the build commit.
Use the listed branch build even when the PR build reports the same
source digest. The [toolchain checks](../docs/releases/v0.1.3-toolchain.md)
record the five host routes and the four GCC tasks.

## Recheck v0.1.2

Use a checkout containing the [source record](../docs/releases/v0.1.2-candidate.json)
and [Linux record](../docs/releases/v0.1.2-linux-x86_64-candidate.json).
Follow [the technical checks](#reproduce-the-technical-checks) below with
the exact source archive. Keep the verification directory from that run.
Place both archives under `dist/` and replace `candidate-ID` with its name.

```sh
LLVQM_ROOT="$SUITE_ROOT" "$python" evaluation/decision.py \
  dist/llvqm-0.1.2.tar.gz dist/checks/candidate-ID
"$python" evaluation/linux_decision.py \
  dist/llvqm-0.1.2-linux-x86_64.tar.gz dist/llvqm-0.1.2.tar.gz
```

The [source assessment](../docs/releases/v0.1.2.md) and
[Linux assessment](../docs/releases/v0.1.2-linux-x86_64/README.md)
identify the reviewed bytes. The Linux check reads the retained smoke
test results and can run on a different architecture.

## Recheck v0.1.1

Use a checkout with the [v0.1.1 assessment](../docs/releases/v0.1.1.md)
and matching source. The [candidate record](../docs/releases/v0.1.1-candidate.json)
identifies the two Actions runs. The [agent review](../docs/releases/v0.1.1-review.json)
applies only to the recorded source archive. These records stay outside the archive.

## Recheck v0.1.0

The [candidate record](../docs/releases/v0.1.0-candidate.json) captures the two successful GitHub Actions runs for the tested source. The [decision](../docs/releases/v0.1.0.md), the review and this directory stay outside the source archive. Recording a decision leaves the candidate bytes unchanged.

## Reproduce the technical checks

Use the checkout for the version being assessed, Python 3.12 and the [full dependencies](../README.md#compile-for-three-devices). Use a matching LLVM and Clang and set `LLVM_BIN` as described there. From the checkout root, run the following in a fresh shell. If you already have a trusted candidate archive, skip the first packaging command and verify its SHA-256 against the candidate record before extraction.

```sh
python3.12 ci/package.py
root="$(python3.12 -c 'from ci.package import ROOT; print(ROOT)')"
archive="$PWD/dist/$root.tar.gz"
python3.12 ci/package.py --check "$archive"
work="$(mktemp -d)"
tar -xzf "$archive" -C "$work"
SUITE_ROOT="$work/$root"
python3.12 -m venv "$work/env"
python="$work/env/bin/python"
"$python" -m pip install -r "$SUITE_ROOT/python/requirements.txt" \
  -r "$SUITE_ROOT/python/requirements-h2.txt" -r "$SUITE_ROOT/python/requirements-metrics.txt"
"$python" -m pip check
(cd "$SUITE_ROOT/proofs" && lake exe cache get)
"$python" "$SUITE_ROOT/ci/check_candidate.py" "$archive" --output "$PWD/dist/checks"
LLVQM_ROOT="$SUITE_ROOT" "$python" -m unittest discover -s evaluation -v
```

Keep `SUITE_ROOT` local to the shell. CI exports it when it also builds a Linux bundle.
For a local source assessment, the Linux bundle tests skip when the archive is absent.
Use the verification directory printed by the candidate check. Keep its files and run directories together. Substitute that directory for `candidate-ID`.

```sh
evidence="$PWD/dist/checks/candidate-ID"
LLVQM_ROOT="$SUITE_ROOT" "$python" evaluation/decision.py "$archive" "$evidence"
```

The assessment checks source bytes and digests, the recorded CI snapshot, local test counts, permitted axioms and the audited theorem. It reads the saved build and HTML for both examples, checks the receipts, reconstructs each winning proposal and reads the six physical files again. It supports moving an entire evidence directory. It reads the retained Actions results offline. Inspect the linked jobs to confirm their provenance. Hashes require a trusted reference.

The exact v0.1.0 candidate should return `pass` with exit 0. The [comparison protocol in the archived documentation](../docs/UX.md) remains available as a separate experiment. Its results do not enter the release decision.

## Linux x86_64

The supplementary executable has a separate decision. From the checkout
containing [linux_decision.py](linux_decision.py), put the two named downloads
from [v0.1.0](https://github.com/llvqm/llvqm-project/releases/tag/v0.1.0)
under `dist/` and run

```sh
python3.12 evaluation/linux_decision.py \
  dist/llvqm-0.1.0-linux-x86_64.tar.gz dist/llvqm-0.1.0.tar.gz
```

This offline assessment can run on a different host architecture. It compares
both archive hashes and the source inventory with the release records. It then
checks the ELF architecture, file set, modes, digests, source correspondence,
retained test logs and the agent’s Linux decision. It never executes the binary.
The recheck selects the records, logs and review using the version in the
Linux archive name. Both archives must match those records. Only v0.1.0
uses the external layout. Later versions require the embedded inventory
and third-party notices. Each embedded bundle needs a complete smoke log.
The assessment requires the host and portable version 2 link results,
the qJIT stream and the Rust linker checks when the bundle ships the
corresponding components. Inspection hashes the payload in chunks and
limits members to 256 MiB each, the expanded archive to 512 MiB and inventories
to 4 MiB. It refuses links and extension records without reading them.

The original [Linux record](../docs/releases/v0.1.0-linux-x86_64-candidate.json)
uses an external inventory. The [review](../docs/releases/v0.1.0-linux-x86_64-review.json)
belongs only to that archive. See [the historical checks](../docs/releases/v0.1.0-linux-x86_64/README.md).

For a new release, follow the [Linux build instructions](../docs/Verification.md#check-a-linux-x86_64-bundle)
with `--adapters`. Keep the new candidate file
`v<VERSION>-linux-x86_64-candidate.json` in `docs/releases/` and the corresponding
`smoke.log` in `docs/releases/v<VERSION>-linux-x86_64/`. Review the source record
separately. Ask one AI agent to review the exact Linux archive, its SHA-256,
source identity, startup instructions, notices and checks. Save its actual
five-field decision as `docs/releases/v<VERSION>-linux-x86_64-review.json`.
The same exit codes apply. A changed archive stays on hold until its matching
records exist. CI exercises these checks with newly built files and requires
a stale approval to stay on hold. The assessment does not publish assets.
