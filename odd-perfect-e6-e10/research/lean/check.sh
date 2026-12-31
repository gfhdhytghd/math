#!/usr/bin/env bash
# Run under an environment with the matching Lean and Mathlib (see README).
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
build=$(mktemp -d)
trap 'rm -f "$build"/*.olean "$build"/*.olean.* "$build"/*.ir; rmdir "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
for unit in Endpoint Abundance Growth AbundanceLimit IntegerBound Supplier Triple Angles Binary LargeP Double Thirteen Entry Repeat LargeZ Network Allocations Disks QQ; do
    lean -DwarningAsError=true --root="$src" -o "$build/$unit.olean" "$src/$unit.lean"
done
