#!/usr/bin/env bash
set -euo pipefail
if [[ $# -ne 1 ]]; then
    echo "Usage: bash check_lean.sh /path/to/ProveIt" >&2
    exit 2
fi
checks_dir=$(cd "$(dirname "$0")" && pwd)
project_dir=$(cd "$1/Analysis/GeneralizedRiemannHypothesis/Lean/grh" && pwd)
cd "$project_dir"
lake env lean --version
for source in "$checks_dir"/*.lean; do
    echo "Checking $(basename "$source")"
    lake env lean "$source"
done
