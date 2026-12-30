#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=${GEOMETRY_LEAN_ROOT:?Set GEOMETRY_LEAN_ROOT to your prepared pinned Lean environment}
pool="$root/pool"
[[ $(git -C "$pool" rev-parse HEAD) == fe4ae180880786344abaeff253be34ce33a7915b ]]
[[ $(git -C "$pool/.lake/packages/mathlib" rev-parse HEAD) == fc4f59e577feb1a4956671bc04ac18aaaf8cd842 ]]
mkdir -p work/build
export LC_ALL=C.UTF-8 LEAN_NUM_THREADS=2
export LEAN_PATH="$PWD/work/build:$(cat "$root/leanpath")"
exec timeout 150s "$root/elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" -j2 -DwarningAsError=true "$@"
