# Native Mac rehearsal evidence for #209

Both [main](https://github.com/llvqm/llvqm-project/commit/b094887792c1d73f343b64ec1c7542aeefdcaf51) jobs
in [run 52494429649](https://github.com/llvqm/llvqm-project/actions/runs/52494429649)
expanded the disposable installer, verified the native binaries and ran the
checker and Bell example with an empty tool path. The two results came from
different native machines. Each recorded two draws and the bits `11`.
Both used macOS 15.8.3, Xcode 16.4 (16F6), deployment target 15.0 and
Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.

The source archive SHA-256 was
`b72148466134d7cc4a53a900c876d93860f434e8d9e952f1673f470d8d9fc285`.
The revision still reports version `0.1.3`. These are rehearsal receipts,
independent of both the earlier public release and the v0.1.4 candidates.

| Target and dry-run receipt | Original job | Attempt | Receipt ZIP artifact | Developer ID | Notarization | Installation |
| --- | --- | ---: | --- | --- | --- | --- |
| [aarch64-apple-darwin](aarch64-b094887.json) | [162430202141](https://github.com/llvqm/llvqm-project/actions/runs/52494429649/job/162430202141) | 2 | [18137996097](https://github.com/llvqm/llvqm-project/actions/runs/52494429649/artifacts/18137996097) | Pending | Pending | Pending |
| [x86_64-apple-darwin](x86_64-b094887.json) | [162400438270](https://github.com/llvqm/llvqm-project/actions/runs/52494429649/job/162400438270) | 1 | [18133439251](https://github.com/llvqm/llvqm-project/actions/runs/52494429649/artifacts/18133439251) | Pending | Pending | Pending |

The Intel job finished on the first attempt. The second attempt reran
only the Apple Silicon job after the initial runner allocation failed.
The upload log from each original job identifies the artifact and ZIP
digest. The ZIP contains only the dry-run receipt. Its `unsignedSha256`
identifies the private input package. Rebuilding may change the package
digest even if every payload file is identical.

| Host | SHA-256 of downloaded ZIP | SHA-256 of retained receipt |
| --- | --- | --- |
| arm64 | `6673c3218fdc68d10a792da2ebdad75e635fe3a580c720aa2d91bbda3fc0f097` | `3c0e91dbdd85e9a83341ff01b84be023e0d87086ce590ad47230a73db60b439a` |
| x86_64 | `4abc05457dc2b58f436bece403d6573433f63010e9a737aeac4d95dfa6382686` | `eb8790cb7d1093e04c392db0c19e7e171847e34c0a02c2e4302c903aed5fee72` |

These jobs predate the additional directory-mode and staged-input checks.
Keep new preflights and operator-authorized signing receipts separate.
The [procedure](../../ci/macos/Rehearsal.md) describes how to recheck
an input on each native host. [Issue #209](https://github.com/llvqm/llvqm-project/issues/209)
requires fresh proof for the actual final packages. All rehearsal records
have `releaseEligible: false`.
