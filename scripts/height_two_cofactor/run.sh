#!/usr/bin/env bash
set -euo pipefail
if (( $# != 2 )); then
    echo "usage: $0 {prepare|control|moments|solve|verify|status} WORKSPACE" >&2
    exit 2
fi
mode=$1
export RADON_WORKSPACE
RADON_WORKSPACE=$(realpath -m -- "$2")
src=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$src/../.." && pwd)
cd "$repo"
if [[ $mode == prepare ]]; then
    exec python -u "$src/prepare.py" "$RADON_WORKSPACE"
fi
if [[ $mode == status ]]; then
    exec python -u "$src/status.py"
fi
run="$RADON_WORKSPACE/cofactor"
if [[ ! -e "$run/target.json" ]]; then
    echo "Prepare this workspace first." >&2
    exit 2
fi
exec 9>"$run/pipeline.lock"
flock -n 9
compile() {
    local name=$1
    if [[ ! -x "$RADON_WORKSPACE/$name" || "$src/$name.cpp" -nt "$RADON_WORKSPACE/$name" ]]; then
        "${CXX:-c++}" -O3 -std=c++17 "$src/$name.cpp" -lntl -o "$RADON_WORKSPACE/$name"
    fi
}
verify() {
    compile post
    python -u "$src/post.py"
    python -u "$repo/scripts/check_1229_height_two_period_factors.py" \
        --cofactor "$run/logs-C.npz" --export "$run/verified-period-factors.json"
}
case "$mode" in
    control) compile post; python -u "$src/post.py" --prime-control ;;
    moments) python -u "$src/moments.py" ;;
    solve)
        if [[ -n "${RADON_STOP_AT:-}" ]]; then
            echo "Use moments mode for a bounded prefix." >&2
            exit 2
        fi
        compile project
        python -u "$src/moments.py"
        if [[ ! -f "$run/coefficients.bin" ]]; then
            python -u "$repo/scripts/phase2_minpoly.py" --certify-rank \
                --seq "$run/moments.bin" --out "$run/coefficients.tmp"
            mv "$run/coefficients.tmp" "$run/coefficients.bin"
        fi
        python -u "$src/window.py" early
        python -u "$src/recover.py"
        verify
        ;;
    verify) verify ;;
    *) echo "unknown mode $mode" >&2; exit 2 ;;
esac
