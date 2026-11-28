#!/usr/bin/env bash
# Use a checkout of the pinned Mathlib, or the ProveIt grh project with that dependency.
set -euo pipefail
if [ "$#" -ne 1 ]; then
  echo "Usage: bash check_lean.sh /path/to/grh-or-mathlib" >&2
  exit 2
fi
project_dir=$(cd "$1" && pwd)
source_dir=$(cd "$(dirname "$0")" && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT
cd "$project_dir"
lake env bash -euo pipefail -c '
  source_dir=$1
  build_dir=$2
  export LEAN_PATH="$build_dir:${LEAN_PATH:-}"
  lean --version
  modules=(JointQuadrature OrderedNodes FlagIndependence CoordinateBounds PositionMatrices)
  if [[ -f "$source_dir/ArithmeticIntegers.lean" ]]; then modules+=(ArithmeticIntegers); fi
  for module in "${modules[@]}"; do
    echo "Compiling $module"
    lean -R "$source_dir" -o "$build_dir/$module.olean" "$source_dir/$module.lean"
  done
  for module in "${modules[@]}"; do
    echo "Replaying $module"
    leanchecker "$module"
  done
  lean -R "$source_dir" "$source_dir/CheckAxioms.lean"
' bash "$source_dir" "$build_dir"
