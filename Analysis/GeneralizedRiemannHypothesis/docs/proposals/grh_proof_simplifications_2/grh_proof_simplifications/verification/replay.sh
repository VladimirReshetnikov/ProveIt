#!/bin/sh
set -eu
sources=$(cd "$1" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for mod in WeightedShells ShellBudget AdapterChecks AdapterContracts PrimitiveDegree FrobeniusStep
do
    lean --root="$sources" -o "$out/$mod.olean" "$sources/$mod.lean"
done
leanchecker -v PrimitiveDegree FrobeniusStep
