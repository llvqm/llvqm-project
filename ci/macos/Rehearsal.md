# LLVQM private installer rehearsal

These packages are disposable. Never publish them, install them over a product,
or use their receipts to qualify a release. The LLVQM identifiers and the
installation path under `/Library/LLVQM-Rehearsal/<commit>/<cpu>` are reserved
for these tests. Use a disposable native Mac for each target.

| Target | Required process | Dry-run evidence | Private evidence |
| --- | --- | --- | --- |
| `aarch64-apple-darwin` | arm64 on Apple Silicon | `unsigned-receipt-aarch64-apple-darwin` | separate private receipt |
| `x86_64-apple-darwin` | x86_64 on Intel, no Rosetta | `unsigned-receipt-x86_64-apple-darwin` | separate private receipt |

A [local arm64 dry run](../../evaluation/macos/arm64-15b3c9c.json) of
`15b3c9cd2b778fd8422f7f57dee7fdc2aef392da` on macOS 27.3.1 expanded and
checked the package and returned `11`. Intel remains unverified here. Both
live rehearsals and both actual candidate checks remain pending. The local
receipt is kept outside the source package alongside other evaluation data.

## Without credentials

The regular CI jobs use separate native runners, Python 3.12, the pinned Lean
SDK checked by `ci/host_sdk.sh` and the runner's Xcode. Run locally from a clean
checkout with these same prerequisites. Change the target on Intel.

```sh
target=aarch64-apple-darwin
revision=$(git rev-parse HEAD)
python3.12 -B ci/macos_rehearsal.py dry-run --target "$target" \
    --revision "$revision" --output "$TMPDIR/llvqm-$revision-$target"
```

The build uses a fresh source archive, targets macOS 15 and includes the native
checker, driver, notices and a Bell fixture exported from source. The two tools
use the system libraries listed in the receipt. No interpreter, SDK or network
is required to check this fixture and run the internal simulation after expansion.
The dry run verifies the flat package header, ownership, lack of scripts, file
modes, minimum OS, dependencies, hashes and an empty-PATH launch. The toolchain
may emit ad hoc signatures. No Developer ID, Keychain lookup, installation or
Apple submission occurs. CI retains only `receipt.json`.

The receipt's build, machine and package digests apply only to the named
target and revision. Missing receipts mean unverified. The unit tests in
`tests/test_macos_rehearsal.py` exercise wrong CPU, translation, changed
inputs, missing identities and the separation of the two workflows.

## Later, only for an authorized private rehearsal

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
5. Keep `submission.json`, the notary log and submitted package private.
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
code after review. Consult Apple's [Developer ID instructions](https://developer.apple.com/help/account/certificates/create-developer-id-certificates/)
and [notarization workflow](https://developer.apple.com/documentation/security/customizing-the-notarization-workflow).
