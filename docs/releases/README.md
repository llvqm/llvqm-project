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

## v0.1.4 native release

Use the [source and native assessments](../../evaluation/README.md#assess-v014-native-distributions)
and [production installation checks](../../ci/macos/Distribution.md).
Keep both decisions, their reference files, the final `index.json` and a
list of checksums under `docs/releases/`. The signed annotated tag must
cover these records. If recording evidence advanced `main`, compare the
entire source package with the assessed source before tagging. Only
changes outside the source inventory may separate the assessed build
commit from the signed record commit.

Prepare a fresh directory with just these assets and their `.sha256`
sidecars. Compare each byte digest to the signed record.

- `llvqm-0.1.4.tar.gz`
- `llvqm-0.1.4-linux-x86_64-native.tar.gz`
- `llvqm-0.1.4-macos-x86_64.pkg`
- `llvqm-0.1.4-macos-arm64.pkg`
- `index.json`

Supply the exact files, manifests, capability records, compatibility
results and both Linux execution reports to the downstream maintainers
before publication. Exclude encrypted workflow artifacts, private logs and
rehearsals. With separate maintainer authorization, sign and verify the
tag as below, create a draft with the entire ten-file set, and reconcile
all ten names and digests before publication. Include the supported hosts,
installation procedure and source changes in the release notes.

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
