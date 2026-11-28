#!/usr/bin/env bash
# Run in a configured checkout of the pinned Mathlib, with its toolchain on PATH.
set -euo pipefail
bundle=$(cd -- "$(dirname -- "$0")/.." && pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
lake env bash -eu -c '
  export LEAN_PATH="$1:${LEAN_PATH:-}"
  lean --version
  for module in CommonBound FibreCancellation CompactNormalizer ProjectorImage OrbitCover MaskedAverages SmoothFiniteOrbit RelativeTestSpace LiftCut GraphTransform CongruenceCells; do
    lean -R "$2/lean" -o "$1/$module.olean" "$2/lean/$module.lean"
    leanchecker "$module"
    echo "$module passed leanchecker"
  done
  lean "$2/checks/LocalAxioms.lean"
' _ "$scratch" "$bundle"
