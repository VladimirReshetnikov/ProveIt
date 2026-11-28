#!/usr/bin/env bash
# Run from any directory against a configured grh or Mathlib checkout.
set -euo pipefail
project=$(cd "${1:?Provide a configured Mathlib or grh checkout}" && pwd)
src=$(cd "$(dirname "$0")" && pwd)
scratch_dir=$(mktemp -d)
trap 'rm -rf "$scratch_dir"' EXIT
cd "$project"
lake env bash -euo pipefail -c '
  export LEAN_PATH="$2:${LEAN_PATH:-}"
  lean --version
  for m in HookFourier KrylovMoments KrylovFibers GenusResidues; do
    lean -R "$1" -o "$2/$m.olean" "$1/$m.lean"
    leanchecker "$m"
    echo "$m: kernel replay passed"
  done
' bash "$src" "$scratch_dir"
