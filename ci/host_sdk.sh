#!/usr/bin/env bash
# GitHub Actions helper. Download only the pinned toolchain and the other
# architecture's headers and static archives. No foreign executable is run.
set -euo pipefail
: "${RUNNER_TEMP:?}" "${GITHUB_PATH:?}" "${GITHUB_ENV:?}"
test "$(cat lean-toolchain)" = leanprover/lean4:v4.36.0
case "$(uname -s)-$(uname -m)" in
    Darwin-arm64) host=darwin_aarch64; other=darwin ;;
    Darwin-x86_64) host=darwin; other=darwin_aarch64 ;;
    Linux-x86_64) host=linux; other= ;;
    *) echo "Unsupported build host" >&2; exit 1 ;;
esac

unpack_lean() {
    local name="lean-4.36.0-$1" hash file
    case "$1" in
        darwin) hash=476f9dcf7bee6a070e39a6b15cab7ada48b0086bd91d6e61aa1a454d3da409ce ;;
        darwin_aarch64) hash=49acada8749ad1343eff1224a3d2510ac61ed53363d37b5e738e8c587e7deabd ;;
        linux) hash=2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb ;;
        *) return 1 ;;
    esac
    file="$RUNNER_TEMP/$name.tar.zst"
    curl --fail --retry 4 -sSL -o "$file" \
        "https://github.com/leanprover/lean4/releases/download/v4.36.0/$name.tar.zst"
    echo "$hash  $file" | shasum -a 256 --check
    if [ "$1" = "$host" ] && [ "${SDK_ARCHIVE_ONLY:-0}" = 1 ]; then
        echo "LEAN_SDK_ARCHIVE=$file" >> "$GITHUB_ENV"
        return
    fi
    if [ "$1" = "$host" ]; then
        zstd -dc "$file" | tar xf - -C "$RUNNER_TEMP"
        echo "$RUNNER_TEMP/$name/bin" >> "$GITHUB_PATH"
    else
        zstd -dc "$file" | tar xf - -C "$RUNNER_TEMP" "$name/include" \
            "$name"/lib/lean/lib{initialize_minimal,leancpp,Init,Std,Lean,leanrt,cadical,Lake,LeanExport}.a \
            "$name"/lib/lib{gmp,uv,ssl,crypto}.a
        echo "CROSS_SDK=$RUNNER_TEMP/$name" >> "$GITHUB_ENV"
    fi
    rm -- "$file"
}

unpack_lean "$host"
if [ -n "$other" ] && [ "${NATIVE_SDK_ONLY:-0}" != 1 ] && [ "${SDK_ARCHIVE_ONLY:-0}" != 1 ]; then
    unpack_lean "$other"
fi
