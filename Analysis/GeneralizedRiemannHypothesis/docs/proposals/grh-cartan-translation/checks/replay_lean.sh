#!/usr/bin/env bash
# From a Mathlib environment with the revision named in README.
set -euo pipefail
archive=$(cd "$(dirname "$0")/.." && pwd)
objects=$(mktemp -d)
trap 'rm -rf "$objects"' EXIT
export LEAN_PATH="$objects${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for name in CyclicPower HomotopyShift NormHomotopy SliceSweep MarkedTranslation CarryExact PointedTuples LinearFrames FrameDescent BlockFiber CartanCore CyclicDifference ExactPair GradedLift FiberComplex; do
  echo "$name"
  lean -j2 --root="$archive/lean" -o "$objects/$name.olean" "$archive/lean/$name.lean"
done
