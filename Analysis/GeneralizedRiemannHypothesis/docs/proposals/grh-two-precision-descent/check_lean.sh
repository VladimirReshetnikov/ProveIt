#!/bin/sh
# From a project with the pinned mathlib: lake env sh /path/to/check_lean.sh
set -eu
srcdir=$(CDPATH= cd -- "$(dirname -- "$0")/lean" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
lean --version
lean -R "$srcdir" -o "$build/DirectDescent.olean" "$srcdir/DirectDescent.lean"
for mod in SelmerDescent ModuleStep ModuleProfile TwoLevelTheorem; do
  lean -R "$srcdir/refined-bound" -o "$build/$mod.olean" "$srcdir/refined-bound/$mod.lean"
done
cat > "$build/CheckAxioms.lean" <<'LEAN'
import DirectDescent
import TwoLevelTheorem
#print axioms DirectDescent.exists_terminal
#print axioms TwoPrecision.exists_bounded_terminal
LEAN
lean -R "$build" "$build/CheckAxioms.lean"
