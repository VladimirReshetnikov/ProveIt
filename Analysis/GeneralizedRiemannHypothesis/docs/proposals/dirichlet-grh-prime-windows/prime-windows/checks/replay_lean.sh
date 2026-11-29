#!/bin/sh
set -eu
: "${1:?Supply an absolute path to the pinned Mathlib checkout}"
src=$(CDPATH= cd -- "$(dirname -- "$0")/../lean" && pwd)
dep_path=$(cd "$1" && lake env printenv LEAN_PATH)
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
cp "$src"/*.lean "$stage"
cd "$stage"
export LEAN_PATH="$dep_path:$stage"
lean --version
lean -j 1 -o CharacterAnchor.olean CharacterAnchor.lean
lean -j 1 PrincipalAnchor.lean
lean -j 1 JetCancellation.lean
