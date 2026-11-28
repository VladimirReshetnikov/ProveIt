#!/usr/bin/env bash
# Run against a configured checkout with pinned Lean and Mathlib.
set -euo pipefail
project=$(cd "${1:?Pass the Lake project path}" && pwd)
source_dir=$(cd "$(dirname "$0")" && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT
cd "$project"
lake env bash -euo pipefail -c '
  export LEAN_PATH="$2:${LEAN_PATH:-}"
  lean --version
  lean -R "$1" -o "$2/CMHomothetyCore.olean" "$1/CMHomothetyCore.lean"
  leanchecker CMHomothetyCore
  echo "CMHomothetyCore: independent kernel replay passed"
' bash "$source_dir" "$build_dir"
