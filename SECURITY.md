# Security policy

## Supported versions

Security fixes are made on `main` and published as a new version. Only the
latest released version is supported. Earlier versions are not patched, and a
published release is never replaced.

## Reporting a vulnerability

Report privately through GitHub. Open the repository's security page and choose
**Report a vulnerability**, or go directly to the
[private report form](https://github.com/llvqm/llvqm-project/security/advisories/new).
Do not open a public issue or pull request for an undisclosed vulnerability.

A useful report states:

- the LLVQM version, how it was obtained (the source distribution, the Linux
  x86_64 bundle or a checkout), and the host platform;
- what the attacker controls, for example a `.llqir` file, an OpenQASM or QPY
  input, QIR bitcode, a device profile, a build manifest or a release asset;
- what the attacker gains;
- the steps or files that reproduce it.

LLVQM is maintained by one person. No response time is promised.

## Scope

There is no separate threat model, and this policy adopts no guarantee. A
report is in scope when LLVQM does something that its documents say it does
not do. The statements are in the [README](README.md), the
[guide](docs/Guide.md), the [qJIT guide](docs/QJIT.md), the
[device file checks](docs/Artifacts.md) and the
[scope and limitations](docs/Verification.md#scope-and-limitations). Some
examples:

- a data input, such as a `.llqir` or `.llcir` file, that makes LLVQM execute
  code it carries;
- validation, `verify` or `verify-build` accepting a file that the documents
  say is rejected;
- a small data input that costs CPU, memory or disk beyond a documented limit;
- a release asset that differs from the SHA-256 in its
  [release record](docs/releases).

Lean source is code. LLVQM executes `.llq` and `.llc` files, `--entry`
expressions, imported modules and qJIT producers with the user's permissions,
and the documents ask for trusted source only. Code execution from such source
is the documented behaviour, not a vulnerability. The same holds for a limit
that the documents already describe as absent.

A vulnerability in a dependency belongs with that dependency's maintainers.
Report it here as well when it affects LLVQM as built with the pinned Lean
toolchain and Python packages, or as shipped in the Linux bundle.
