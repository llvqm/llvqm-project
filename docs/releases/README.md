# Publish an approved release

Publication is separate from the [release decision](../../evaluation/README.md).
Start only after the source and applicable binary assessments return
`pass` for the exact files and their records are on `main`.
Signing the tag, pushing it and
publishing the release each need the maintainer's authorization.

GitHub immutable releases are enabled for this repository from 2026-12-23.
After publication a release's assets cannot be changed, added or removed, and
its tag cannot move or be used again, even if the release is deleted. The
`protect-release-tags` ruleset also rejects updates and deletions of `v*` tags.
Correct a mistake in a new version.

v0.1.0 to v0.1.2 predate the setting. Their releases stay mutable and their
tags are unsigned lightweight tags. Later releases use signed annotated tags.

## Before the first signed tag

Configure Git to sign with the release key: `user.signingkey`, and for an SSH
key `gpg.format ssh` and `gpg.ssh.allowedSignersFile`. Register the public key
on GitHub as a signing key so that GitHub reports the tag as verified. Keep the
private key outside the repository and outside CI.

## v0.1.5 native release

Version 0.1.4 was skipped. Keep its signed tag and historical records
intact. Regenerate all evidence for the new version. Before tagging,
review outstanding private reports against the exact source and package
contents. Keep undisclosed details in the private review.

Use the [source and native assessments](../../evaluation/README.md#assess-v015-native-distributions)
and [production installation checks](../../ci/macos/Distribution.md).
Keep both decisions, their reference files, the final `index.json` and a
list of checksums under `docs/releases/`. The signed annotated tag must
cover these records. If recording evidence advanced `main`, compare the
entire source package with the assessed source before tagging. Only
changes outside the source inventory may separate the assessed build
commit from the signed record commit.

Prepare a fresh directory with just these assets and their `.sha256`
sidecars. Compare each byte digest to the signed record.

- `llvqm-0.1.5.tar.gz`
- `llvqm-0.1.5-linux-x86_64-native.tar.gz`
- `llvqm-0.1.5-macos-x86_64.pkg`
- `llvqm-0.1.5-macos-arm64.pkg`
- `index.json`

Supply the exact files, manifests, capability records, compatibility
results and both Linux execution reports to the downstream maintainers
before publication. Exclude encrypted workflow artifacts, private logs and
rehearsals. With separate maintainer authorization, sign and verify the
tag as below, create a draft with the entire ten-file set, and reconcile
all ten names and digests before publication. Include the supported hosts,
installation procedure and source changes in the release notes.

## v0.1.6 Kingston hardware check

Before publishing v0.1.6, complete [issue 273](https://github.com/llvqm/llvqm-project/issues/273)
outside public CI. Keep v0.1.6 on hold if the result is missing or
inconclusive. Identify the v0.1.6 candidate revision and source digest.
Build [the Bell example](../../examples/device/bell.llq) with
`--target kingston`, run `llvqm verify-build`, and retain the OpenQASM 3
file and SHA-256. Record the shot count, expected outcomes and thresholds
for correlation and the balance of `00` and `11` before submitting.

With authorization, select `ibm_kingston` explicitly through the IBM
Quantum API. Preserve the physical qubits and readout mapping through
any conversion. Retrieve the completed job's measurements and decode
them in [public bit order](../Native.md#physical-openqasm-30).
Link a sanitized record on the issue with the candidate, circuit, file
digest, backend, execution date, job reference, shots, observed counts
and verdict. Only a passing physical run on the specified backend
satisfies this gate. Keep credentials and account details private.

## Earlier source and supplementary Linux releases

Set `VERSION` to the version without `v`, for example `0.1.3`, and `COMMIT` to
the full ID of the assessed commit on `main`. Keep the four approved files
under `dist/`: both archives and their `.sha256` files. Write the release notes
to `notes.md`.

1. Check the bytes. The two digests must equal the tables in
   `v$VERSION.md` and `v$VERSION-linux-x86_64/README.md`. On Linux use
   `sha256sum`.

   ```sh
   shasum -a 256 "dist/llvqm-$VERSION.tar.gz" "dist/llvqm-$VERSION-linux-x86_64.tar.gz"
   ```

2. Sign the tag, check the signature and push only that tag.

   ```sh
   git tag -s "v$VERSION" -m "LLVQM $VERSION" "$COMMIT"
   git tag -v "v$VERSION"
   git push origin "refs/tags/v$VERSION"
   ```

3. Create a draft that already holds every asset. `--verify-tag` stops if the
   pushed tag is missing.

   ```sh
   gh release create "v$VERSION" --draft --verify-tag --title "LLVQM $VERSION" \
     --notes-file notes.md \
     "dist/llvqm-$VERSION.tar.gz" "dist/llvqm-$VERSION.tar.gz.sha256" \
     "dist/llvqm-$VERSION-linux-x86_64.tar.gz" "dist/llvqm-$VERSION-linux-x86_64.tar.gz.sha256"
   ```

4. Compare the draft with the release record. GitHub reports a SHA-256 for
   each uploaded asset. Delete and recreate the draft if anything differs.

   ```sh
   gh release view "v$VERSION" --json assets --jq '.assets[] | "\(.digest)  \(.name)"'
   ```

5. Publish, then confirm that the release is immutable.

   ```sh
   gh release edit "v$VERSION" --draft=false
   gh release view "v$VERSION" --json isDraft,isImmutable
   ```

CI and the packaging recipes publish nothing. Every step above is run by hand.
