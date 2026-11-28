#!/usr/bin/env bash
# Usage: lake env bash /absolute/path/to/checks/check_lean.sh
set -euo pipefail
source_dir=$(cd "$(dirname "$0")/../lean" && pwd)
work_dir=$(mktemp -d)
trap 'rm -rf "$work_dir"' EXIT
export LEAN_PATH="$work_dir${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for module in GreenKernel GreenCardinality GreenTransfer GreenGraph BoxContrasts FloorCommutator; do
  src="$source_dir/$module.lean"
  echo "Elaborating $module"
  lean -R "$source_dir" -o "$work_dir/$module.olean" "$src"
  echo "Replaying $module"
  leanchecker "$module"
done
