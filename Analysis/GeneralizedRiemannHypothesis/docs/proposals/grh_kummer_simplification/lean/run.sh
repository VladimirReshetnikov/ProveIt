#!/usr/bin/env sh
# Rebuild both independent components at the pinned versions.
set -eu
cd "$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"

# Requires elan/Lean/Lake and network access for the first run.
# The included manifest locks Mathlib and all transitive dependencies.
lake exe cache get \
  Mathlib.GroupTheory.Commutator.Basic \
  Mathlib.Algebra.Module.Basic \
  Mathlib.Algebra.Module.LinearMap.Basic \
  Mathlib.Algebra.Module.Submodule.Basic \
  Mathlib.Tactic.Module

# Both libraries are default targets; a bare build must check both.
lake build

# Print the axiom inventories even when Lake reports the build is up to date.
lake env lean CommutatorDescent.lean
lake env lean TorsionEigenlift.lean
