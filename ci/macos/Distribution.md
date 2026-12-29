# Sign and notarize the native Mac distributions

Use two GitHub-hosted Macs on the same reviewed `main` revision. Each Mac
builds, signs and tests its own CPU. A second Mac of each type submits the
signed package, checks the Apple response and attaches the ticket. A fresh
native Mac installs the final product. The [rehearsal](Rehearsal.md) ends
with its own receipts. Never send or promote those packages for this release.

## Configure GitHub once

In [Environments](https://github.com/llvqm/llvqm-project/settings/environments),
create `llvqm-signing` and `llvqm-notarization` before the first dispatch.
For each select **Selected branches and tags**, add only the **branch**
`main` and configure required reviewers. Require an independent reviewer
where available. Review changes to the workflow, all invoked scripts and
the exact commit before allowing a deployment. Do not rely on GitHub
auto-creating an environment. Do not grant secrets to PR or fork runs.
See [GitHub's environment controls](https://docs.github.com/en/actions/how-tos/deploy/configure-and-manage-deployments/manage-environments).

Export each Developer ID identity **including its private key** into its
own password-protected `.p12` using Keychain Access. Both must belong to
the same team. Keep the exports and passwords in protected local storage.
Follow [Apple's team key instructions](https://developer.apple.com/help/app-store-connect/get-started/app-store-connect-api)
in App Store Connect under Users and Access, Integrations, App Store
Connect API, Team Keys. Generate a dedicated key with access to the
notary service. Store the downloaded `.p8` immediately. Keep its Key ID
and the team's Issuer ID (UUID). The Issuer ID differs from the ten-character
Developer Team ID. An individual API key omits the issuer and cannot be
used with this procedure.

| Environment | Environment secret | Value |
| --- | --- | --- |
| `llvqm-signing` | `LLVQM_TEAM_ID` | Ten-character signing team ID |
| `llvqm-signing` | `LLVQM_APPLICATION_P12_BASE64` | Developer ID Application export, Base64 |
| `llvqm-signing` | `LLVQM_APPLICATION_P12_PASSWORD` | Password for that export |
| `llvqm-signing` | `LLVQM_INSTALLER_P12_BASE64` | Developer ID Installer export, Base64 |
| `llvqm-signing` | `LLVQM_INSTALLER_P12_PASSWORD` | Password for that export |
| `llvqm-notarization` | `LLVQM_ASC_KEY_BASE64` | App Store Connect team `.p8`, Base64 |
| `llvqm-notarization` | `LLVQM_ASC_KEY_ID` | Team API Key ID |
| `llvqm-notarization` | `LLVQM_ASC_ISSUER_ID` | API Issuer ID |
| Both | `LLVQM_TRANSFER_PASSWORD` | Same random high-entropy passphrase for encrypted artifacts only |

Use a password manager to generate and retain the transfer passphrase
(at least 32 printable ASCII characters, for example 32 random bytes in
Base64). Rotate it between releases. Keep the earlier value for recovery.
Set the text secrets through the environment settings or interactive
`gh secret set NAME --repo llvqm/llvqm-project --env ENVIRONMENT` prompts.
Base64 is an encoding. Pipe each encoded file directly to the intended
secret, with shell tracing and terminal recording disabled.

```sh
set -eo pipefail
set +x
repo=llvqm/llvqm-project
base64 < "$application_p12" | tr -d '\r\n' | gh secret set LLVQM_APPLICATION_P12_BASE64 --repo "$repo" --env llvqm-signing
base64 < "$installer_p12" | tr -d '\r\n' | gh secret set LLVQM_INSTALLER_P12_BASE64 --repo "$repo" --env llvqm-signing
base64 < "$team_key_p8" | tr -d '\r\n' | gh secret set LLVQM_ASC_KEY_BASE64 --repo "$repo" --env llvqm-notarization
```

Do not use repository-wide secrets, workflow inputs, logs or issue comments
for credentials. The signing step imports the two identities into an
[ephemeral keychain](https://docs.github.com/en/actions/how-tos/deploy/deploy-to-third-party-platforms/sign-xcode-applications).
It restores the original search list and deletes the keychain before it
launches the CLI. The notary step uses `notarytool store-credentials` with
the key, key ID, issuer and an explicit temporary keychain. It validates and
removes the profile with that keychain. No local profile or Apple Account
password is used.

## Review, sign and submit

1. On `main` run [Native offline qualification](../../.github/workflows/native.yml)
   with its default inputs. Review the source, the three immutable bindings,
   the four jobs and both `preview.json` records. Each preview re-signs
   copies with ad hoc signatures, checks the full payload, rebuilds the
   verifier, reopens the installer and runs source. A preview has no
   trusted signature, hardened-runtime assurance or ticket. Save the
   approved run ID, full revision and independently computed SHA-256 of
   `offline-matrix/matrix.json`.
2. Dispatch [Sign and notarize](../../.github/workflows/macos-distribution.yml)
   on the same `main` with `revision`, `build_run` and `matrix_sha256`.
   Only authorize `llvqm-signing` after reviewing the exact inputs. Each
   native runner signs six libraries and four programs with timestamps and
   hardened runtime, recomputes the inventories, compiles and signs the
   inventory verifier last, then builds and signs the flat installer.
   It checks the CPU, OS minimum, paths, modes, owner, team, timestamps
   and signatures. It launches parity and Bell with an empty tool path.
3. Review **both signing summaries** before approving `llvqm-notarization`.
   Confirm the original, signed and encrypted digests and the expected
   signing team digest. This approval authorizes sending the two exact
   signed packages to Apple. It also allows the workflow to expose the
   final stapled packages as downloadable Actions artifacts in the public
   repository. There is no tag, GitHub Release or downstream notification.
4. Each job stores the signed input and submission checkpoint **encrypted**
   before waiting. It [requires acceptance](https://developer.apple.com/documentation/security/customizing-the-notarization-workflow),
   compares the request ID, status and submitted SHA-256 to the log,
   stops on reported issues, staples a copy, validates the ticket and checks
   the installer signature and Gatekeeper. Review the final SHA-256 separately.
   Archive the encrypted `signed-*, pending-*, review-*` artifacts privately
   before the 14-day expiry. Keep the transfer password separately. Decrypt
   each `.gpg` into a private directory with `gpg --output receipt.tar --decrypt FILE`
   and review the context, request ID and Apple log there.
5. If waiting times out, use **Re-run failed jobs** on that same run.
   A retry loads the encrypted checkpoint and cannot call `submit`.
   If upload was interrupted before the checkpoint, stop and reconcile
   Apple's submission history with the operator. Never retry a whole
   dispatch automatically. Rejection, a changed package, a missing
   checkpoint or a mismatch requires review before starting over.

## Verify the final files

Download `release-index/index.json` from the successful distribution run.
Compare the two final record and archive digests to the signed receipts.
Confirm the Linux artifact ID and SHA-256 match the original build. Keep
a separately trusted copy of the index and its digest. An adjacent
checksum alone cannot authenticate an installer.

Run **Native offline qualification** on the same `main` again. Set
`previous_run` to the original build run, `products_run` to the completed
signing workflow run and `release_sha256` to the reviewed index digest.
Each consumer checks its artifact ID, record and bytes. Fresh hosted Macs
verify the ticket, trust, Gatekeeper and expanded payload before invoking
the system installer. They check the receipt and inventory at the registered
location, launch offline, then relocate and exercise both layouts.
Linux and WSL2 download the same unchanged original artifact. If WSL2
needs an isolated retry, retain all three inputs.

Require the four reports, `matrix.json`, `jobs.json` and the separate
[source and native assessments](https://github.com/llvqm/llvqm-project/blob/main/evaluation/README.md) before
publication. Record and share only the authorized public outputs.
