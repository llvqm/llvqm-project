#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
suite=${1:-all}
case "$suite" in
  all|core|proofs|python|interop|native) ;;
  *) echo "expected all, core, proofs, python, interop or native" >&2; exit 2 ;;
esac
if [ -x .venv/bin/python ]; then
  export PATH="$PWD/.venv/bin:$PATH"
fi
export LLVQM_PYTHON="${LLVQM_PYTHON:-$(command -v python3)}"
export PYTHONPATH="$PWD/python:$PWD/tests"
lake build
case "$suite" in
  all|core)
    lake test
    "$LLVQM_PYTHON" -c 'import json; assert not json.load(open("lake-manifest.json"))["packages"]'
    ;;
esac
case "$suite" in
  all|proofs)
    LLVQM_AUDIT_OUTPUT=$(mktemp "$PWD/.lake/llvqm-audit.XXXXXX")
    export LLVQM_AUDIT_OUTPUT
    (cd proofs && lake build && lake env lean Audit.lean)
    test -s "$LLVQM_AUDIT_OUTPUT"
    printf 'Proof audit %s\n' "$LLVQM_AUDIT_OUTPUT"
    if [ "$suite" = proofs ]; then
      "$LLVQM_PYTHON" -m unittest -v test_audit
    fi
    ;;
esac
case "$suite" in
  all|python) "$LLVQM_PYTHON" -m unittest -v test_flow.Core test_checker test_classical test_qjit.Contracts test_cudaq test_package test_ux.Protocol test_profiles.Contracts test_placement test_artifacts test_ionq test_h2_files.Contract test_metrics test_search.Ranking test_build.Batch test_debug.Steps test_debug.Differential test_debug.Reduction test_report.Reports ;;
esac
case "$suite" in
  all|interop) "$LLVQM_PYTHON" -m unittest -v test_flow.Interop test_targets.Targets test_profiles.IBM test_phase test_routing test_kingston test_kingston_codec test_forte test_search.IBM test_build.IBM test_report.IBM ;;
esac
case "$suite" in
  all|native)
    "$LLVQM_PYTHON" -m unittest -v test_flow.Native test_qjit.Native test_targets.Backend test_ux.Native test_profiles.H2 test_h2 test_h2_files.Files test_search.H2 test_build.Native test_debug.NativeSteps test_debug.NativeComparison test_debug.NativeReduction test_report.Native
    lake env lean --run tests/Native.lean
    lake env lean --run examples/Linked.lean
    ;;
esac
if [ "$suite" = all ]; then
  # The candidate check reads one test summary for each of the four suites.
  "$LLVQM_PYTHON" -m unittest -v test_audit test_release
fi
