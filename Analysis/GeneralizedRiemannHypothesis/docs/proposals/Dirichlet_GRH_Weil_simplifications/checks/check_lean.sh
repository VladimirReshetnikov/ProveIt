#!/usr/bin/env bash
set -euo pipefail

# Run from a prepared Lake environment containing the pinned Mathlib.
bundle_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
build_dir="$(mktemp -d)"
trap 'rm -rf -- "$build_dir"' EXIT
export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"
cd "$bundle_dir/lean"
lean --version
for module in VacuumCoordinates WeilColumn FockTailArithmetic; do
  lean -o "$build_dir/$module.olean" "$module.lean"
  leanchecker "$module"
  echo "$module passed leanchecker"
done
