#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
suite=${1:-all}
case "$suite" in
  all|core|proofs|python|interop|native) ;;
  *) echo "expected all, core, proofs, python, interop or native" >&2; exit 2 ;;
esac
if [ -x .venv/bin/python ] && .venv/bin/python -I -S -c pass >/dev/null 2>&1; then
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
  all|python) "$LLVQM_PYTHON" -m unittest -v test_abi test_inspection test_objects.Objects test_objects.Controls test_archive.Archives test_deps.Dependencies test_driver.Driver test_levels.Levels test_optimization.Logical test_optimization.ControlFlow test_machine.Targets test_logical_link.Boundaries test_binutils.Tools test_build_systems.Response test_reproducible test_host_image.Inspection test_host_matrix.Protocol test_gcc.Protocol test_control_device.Contracts test_profile_cost.Frequencies test_profile_cost.Ranking test_stages.Stages test_warnings.Diagnostics test_debug_info.DebugInfo test_flow.Core test_checker test_native_driver test_native_bundle test_native_qualification test_native_release test_macos_ci test_native_compat.Contracts test_classical test_control_ir test_control_execution test_control_source test_control_feedback test_control_export.ControlExport test_qjit.Contracts test_cudaq test_package test_macos_distribution test_macos_rehearsal test_ux.Protocol test_profiles.Contracts test_placement test_artifacts test_ionq test_h2_files.Contract test_metrics test_search.Ranking test_build.Batch test_debug.Steps test_debug.Differential test_debug.Reduction test_report.Reports ;;
esac
case "$suite" in
  all|interop) "$LLVQM_PYTHON" -m unittest -v test_machine.Kingston test_control_device.Kingston test_profile_cost.Interop test_flow.Interop test_control_export.Interop test_control_export.ImportControl test_targets.Targets test_profiles.IBM test_phase test_routing test_kingston test_kingston_codec test_forte test_search.IBM test_build.IBM test_report.IBM ;;
esac
case "$suite" in
  all|native)
    lake build LLVQM:static
    (cd native/qlink && export CARGO_TARGET_DIR="$PWD/target" &&
      cargo build --locked && cargo test --locked && test -x target/debug/llvqm-link)
    "$LLVQM_PYTHON" -m unittest -v test_objects.Native test_archive.Native test_deps.Native test_driver.Native test_levels.Native test_standalone test_optimization.Native test_machine.Native test_logical_link.Native test_host_lto.Native test_rust_link test_binutils.Native test_build_systems.Native test_host_image.Native test_host_matrix.Native test_gcc.Native test_control_device.Native test_profile_cost.Devices test_stages.Native test_warnings.Native test_debug_info.Native test_flow.Native test_control_export.Native test_control_native test_host_aot test_qjit.Native test_targets.Backend test_ux.Native test_profiles.H2 test_h2 test_h2_files.Files test_search.H2 test_build.Native test_debug.NativeSteps test_debug.NativeComparison test_debug.NativeReduction test_report.Native test_native_compat.Native
    lake env lean --run tests/Native.lean
    lake env lean --run examples/Linked.lean
    ;;
esac
if [ "$suite" = all ]; then
  # The candidate check reads one test summary for each of the four suites.
  "$LLVQM_PYTHON" -m unittest -v test_audit test_release
fi
