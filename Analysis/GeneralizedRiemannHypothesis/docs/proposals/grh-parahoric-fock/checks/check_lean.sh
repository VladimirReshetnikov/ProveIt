#!/usr/bin/env bash
# Run inside a Lake project with the pinned Mathlib and Lean 4.35.0 available.
# Usage: bash /path/to/archive/checks/check_lean.sh
set -euo pipefail
archive_dir=$(cd -- "$(dirname -- "$0")/.." && pwd)
module_dir=$(mktemp -d)
trap 'rm -rf -- "$module_dir"' EXIT
lake env bash -eu -c '
  export LEAN_PATH="$1:${3:+$3:}${LEAN_PATH:-}"
  for module in ParahoricWalk CosetTransport ProjectiveEnds FiniteGLWalk FejerAlgebra; do
    lean -R "$2" -o "$1/$module.olean" "$2/$module.lean"
    leanchecker "$module"
    echo "$module compiled and passed leanchecker"
  done
' _ "$module_dir" "$archive_dir/lean" "${1:-}"
