#!/bin/sh
# Run under "lake env sh /absolute/path/to/replay.sh" in the pinned GRH project.
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for module in PencilCore ScalarBlock; do
  lean --root="$src" -o "$out/$module.olean" "$src/$module.lean"
done
for module in PencilCore ScalarBlock; do
  leanchecker -v "$module"
done
