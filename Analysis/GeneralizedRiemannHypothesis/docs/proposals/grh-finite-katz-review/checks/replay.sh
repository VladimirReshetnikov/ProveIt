#!/bin/sh
# Run inside the repository's pinned Lake environment.
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")/../lean" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for module in FiniteKatz FiniteRows TensorRows JetInvariance LegendreAtPowers ScaledJets NormEndpoint FiniteMaxRows KatzWitness FormalGroupKatz RootFixed; do
  lean --root="$src" -o "$build/$module.olean" "$src/$module.lean"
  leanchecker -v "$module"
done
