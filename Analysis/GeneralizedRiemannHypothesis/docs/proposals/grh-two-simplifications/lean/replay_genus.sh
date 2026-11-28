#!/usr/bin/env bash
set -euo pipefail
project=$(cd "$1" && pwd)
src=$(cd "$(dirname "$0")" && pwd)
temporary=$(mktemp -d)
trap 'rm -rf "$temporary"' EXIT
cd "$project"
lake env bash -euo pipefail -c '
  export LEAN_PATH="$2:${LEAN_PATH:-}"
  lean --version
  lean -R "$1" -o "$2/GenusResidues.olean" "$1/GenusResidues.lean"
  leanchecker GenusResidues
  echo "Kernel replay passed."
' bash "$src" "$temporary"
