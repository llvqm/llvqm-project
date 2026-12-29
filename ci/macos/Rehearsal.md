# LLVQM private installer rehearsal

These packages are disposable. Never publish them, install them over a product,
or use their receipts to qualify a release. The LLVQM identifiers and the
installation path under `/Library/LLVQM-Rehearsal/<commit>/<cpu>` are reserved
for these tests. Use a disposable native Mac for each installation test.

| Target | Required process | Dry-run evidence | Private evidence |
| --- | --- | --- | --- |
| `aarch64-apple-darwin` | arm64 on Apple Silicon | `unsigned-receipt-aarch64-apple-darwin` | separate private receipt |
| `x86_64-apple-darwin` | x86_64 on Intel, no Rosetta | `unsigned-receipt-x86_64-apple-darwin` | separate private receipt |

The [two native dry runs](../../evaluation/macos/README.md) of
`b094887792c1d73f343b64ec1c7542aeefdcaf51` checked both architectures
and returned `11`. They predate the separate preflight command below.
Keep each host's signing, notarization and installation status separate.
The [earlier arm64 run](../../evaluation/macos/arm64-15b3c9c.json) covers
only its recorded revision. Store evidence outside the source archive.

## Without credentials

The regular CI jobs use separate native runners, Python 3.12, the pinned Lean
SDK checked by `ci/host_sdk.sh` and the runner's Xcode. Run locally from a clean
checkout with these same prerequisites. Change the target on Intel.

```sh
target=aarch64-apple-darwin # x86_64-apple-darwin on Intel
revision=$(git rev-parse HEAD)
work=$(mktemp -d)
input="$work/input"
python3.12 -B ci/macos_rehearsal.py dry-run --target "$target" \
    --revision "$revision" --output "$input"
shasum -a 256 "$input/receipt.json" "$input/rehearsal.unsigned.pkg"
```

The build uses a fresh source archive, targets macOS 15 and includes the native
checker, driver, notices and a Bell fixture exported from source. The two tools
use the system libraries listed in the receipt. No interpreter, SDK or network
is required to check this fixture and run the internal simulation after expansion.
The dry run verifies the flat package header, ownership, lack of scripts, file
modes, minimum OS, dependencies, hashes and an empty-PATH launch. The installed
directories and executables must be `0755`. The fixture and notices must be
`0644`. Compare the bill of materials with the expanded tree. A root-owned
directory with mode `0700` would hide its contents from ordinary users even
when the build user can run the unpacked CLI. The toolchain
may emit ad hoc signatures. No Developer ID, Keychain lookup, installation or
Apple submission occurs. CI rechecks the freshly staged input and retains only
`receipt.json` and `preflight.json`. That self-check grants no signing approval.

The receipt's build, machine and package digests apply only to the named
target and revision. Missing receipts mean unverified. Each CI job also checks that the other CPU, a modified copy and a missing
Application identity fail before a credential lookup. The unit tests cover
translation and the separation of the two workflows.

## Review the input and optionally sign locally

Review the source, target, inventory, both hashes and Bell result. Set
`receipt_sha256` and `unsigned_sha256` from the independent review. Use a
clean checkout of that revision and a private working directory. The
preflight checks the source archive, the staged files, a separate copy of
the package and the expanded launch on this native host.

```sh
set -- --target "$target" --revision "$revision" --input "$input" \
    --receipt-sha256 "$receipt_sha256" --unsigned-sha256 "$unsigned_sha256"
python3.12 -B ci/macos_rehearsal.py preflight "$@" --output "$work/preflight"
```

The default preflight has no credential access. For a signing check, configure
`LLVQM_TEAM_ID`, `LLVQM_DEVELOPER_ID_APPLICATION` and
`LLVQM_DEVELOPER_ID_INSTALLER` privately. The latter two must be the full names
of valid identities for the same team. Keep keys in the Keychain. Do not
print the environment or put any credentials in the checkout. Use
`--credentials signing` to check just the two identities. Only an explicit
`--credentials all` also checks access to the notary service with
`LLVQM_NOTARY_PROFILE` and a read-only history request.

After operator approval for these bytes, use the following commands locally.
The second command contacts the timestamp service, signs the checker and
driver with the hardened runtime, signs the flat installer, verifies the
signatures and timestamps, reopens it and runs both tools. No notary profile
is read, no package is submitted and nothing is installed. This command
refuses CI execution.

```sh
python3.12 -B ci/macos_rehearsal.py preflight "$@" --credentials signing \
    --output "$work/identity-check"
python3.12 -B ci/macos_rehearsal.py sign-local "$@" --output "$work/signed"
shasum -a 256 "$work/signed/rehearsal.signed.pkg"
```

Keep the signed package and `signing.json` private. A local signing receipt
has stage `local-signing`, with notarization and installation pending.
The local procedure below can use these exact signed bytes. The protected
workflow at the end instead starts from the reviewed unsigned input and
records a separate signing and submission.

## Notarize a previously signed rehearsal on the local Mac

Use a trusted checkout of this procedure and the exact private artifacts
from `sign-local`. It is safe to run the check on an earlier recorded
rehearsal. Take the two SHA-256 values from an independent review of the
signed package and its signing record. A checksum copied from an untrusted
download cannot establish approval. Run on the matching native host.

```sh
set -- --target "$target" --revision "$revision" --input "$work/signed" \
    --signing-sha256 "$signing_sha256" --signed-sha256 "$signed_sha256"
python3.12 -B ci/macos_notary.py check "$@"
```

This command verifies the installer and both Developer ID signatures,
their team, timestamps, hardened runtime, inventory and expanded Bell run.
It needs no Apple service credentials. The following commands are separate
manual actions. Only proceed after authorizing Apple to receive this exact
private package. Keep records in one persistent, private directory across
all attempts. Never store these records in a checkout or CI artifacts.

Use a Keychain profile for the same Apple team. To create one locally,
pick a fresh profile name. An existing name will be overwritten. Supply
the app-specific password only at the secure terminal prompt. Alternatively
use the App Store Connect key options in `xcrun notarytool help store-credentials`.
Keep the key and account details off the command logs and out of this project.

```sh
# One-time setup, only if this profile does not already exist.
xcrun notarytool store-credentials "$new_profile" --apple-id "$apple_id" --team-id "$team_id"
```

Select the profile privately in `LLVQM_NOTARY_PROFILE`. Submit once and
resume with `finish`, including after a timeout.

```sh
python3.12 -B ci/macos_notary.py submit "$@" --records "$records"
python3.12 -B ci/macos_notary.py finish "$@" --records "$records"
```

- `submit` checks access, reserves `$records/$signed_sha256` and saves
  the reviewed bytes, request, upload digest and submission ID there.
  An interrupted upload with no ID needs manual reconciliation against
  Apple's history. Keep that directory and do not switch to a new one.
- `finish` cannot upload. It matches the recorded ID, Apple's status and
  log, and the SHA-256 of the submitted bytes. A rejection or warning
  leaves the log available for review and stops processing. Retain the
  original log even after acceptance.
- On success, `finished/rehearsal.stapled.pkg` is a separate copy. The
  command validates the ticket and package signature, checks Gatekeeper,
  then reopens and runs the signed payload. `finished/receipt.json` records
  both digests. Installation remains pending. This procedure never runs
  an administrator command or creates a release asset.

See Apple's [notarization instructions](https://developer.apple.com/documentation/security/customizing-the-notarization-workflow)
and [distribution guidance](https://developer.apple.com/documentation/xcode/packaging-mac-software-for-distribution).

## Protected rehearsal with a native installation check

1. Use an isolated, disposable Mac with the target label, Xcode, Python 3.12
   and a reviewed checkout of the exact main commit. Restrict the runner group
   to the protected workflow. Configure the `llvqm-private-rehearsal` environment
   to require a distinct human approver, restrict branches to main and prevent
   self-review. Do not give a build or pull request job access to the runner,
   signing identities or protected environment.
2. On a trusted, credential-free machine perform the dry run above. Review
   the source, receipt, package, target and file inventory. Privately stage
   `receipt.json` and `rehearsal.unsigned.pkg` together under
   `/Users/Shared/LLVQM-Rehearsal/input/<target>` with restricted access.
   Compute both SHA-256 values independently for the review. No public CI
   archive or mutable URL supplies an approved input.
3. Provision the protected Keychain out of band. Set environment variables
   `LLVQM_TEAM_ID`, `LLVQM_DEVELOPER_ID_APPLICATION` and
   `LLVQM_DEVELOPER_ID_INSTALLER` to the expected team and exact certificate
   names, and `LLVQM_NOTARY_PROFILE` to the stored profile name. Never put
   passwords, certificates or tokens into dispatch inputs or logs. Arrange a
   disposable administrative installation context on this isolated host.
4. Dispatch **Private LLVQM installer rehearsal** from main with the reviewed
   revision, target and both digests. It checks identity and profile access,
   rechecks the package bytes, and signs the checker before the driver.
   No third-party dylibs are allowed in this payload. Any future nested
   binaries need explicit inventory and inside-out signing first. The workflow
   checks hardened runtime, secure timestamps and team, wraps the binaries
   in a Developer ID Installer package and submits those exact bytes.
5. Keep `upload.json`, `submission.json`, the notary log and submitted package private.
   The workflow records the digest before upload and the submission ID before
   waiting. If interrupted, reconcile that ID or the pending upload with Apple
   before authorizing another submission.
   Review the log even after acceptance. A different hash, unexpected status,
   outstanding issue or invalid ticket stops the rehearsal. Stapling is done
   on a separate copy. Check the new digest, signature, Gatekeeper, contents,
   native installation and launch in `private-receipt.json` under
   `/Users/Shared/LLVQM-Rehearsal/records/<run>-<attempt>/<target>`.
   Preserve the records in protected storage and discard the host. Missing
   evidence or a failed run leaves this host pending.

For #209 use the same native host checks and repeat review, signing, notarization,
stapling and installed-byte verification on each actual candidate, including
the toolchain and nested code. Do not reuse an acceptance or change installed
code after review. Consult Apple's [signature checks](https://developer.apple.com/documentation/security/resolving-common-notarization-issues),
[Developer ID instructions](https://developer.apple.com/help/account/certificates/create-developer-id-certificates/)
and [notarization workflow](https://developer.apple.com/documentation/security/customizing-the-notarization-workflow).
