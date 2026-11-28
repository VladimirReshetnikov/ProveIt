#!/usr/bin/env bash
# Run from any directory; Lake supplies the project's pinned Mathlib environment.
set -euo pipefail
if [[ $# -ne 1 ]]; then
  echo "Usage: bash check_lean.sh /path/to/configured/grh-or-mathlib" >&2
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
  modules=(JointQuadrature OrderedNodes Budget DualCompletion BesselPairings GramJetBudget GramJetProduct PowerDefect)
  for module in "${modules[@]}"; do
    case "$module" in
      JointQuadrature|OrderedNodes) input_dir="$source_dir/sources/stationary_position";;
      *) input_dir="$source_dir";;
    esac
    echo "Compiling $module"
    lean -R "$input_dir" -o "$build_dir/$module.olean" "$input_dir/$module.lean"
  done
  for module in "${modules[@]}"; do
    echo "Replaying $module"
    leanchecker "$module"
  done
  echo "Axioms of the archived theorems"
  lean -R "$source_dir/checks" "$source_dir/checks/Axioms.lean"
' bash "$source_dir" "$build_dir"
