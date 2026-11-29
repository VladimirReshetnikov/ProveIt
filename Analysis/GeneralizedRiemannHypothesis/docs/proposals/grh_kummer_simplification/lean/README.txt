INDEPENDENT LEAN COMPONENTS
==========================

This project proves two reusable algebraic lemmas discussed in report.pdf.
It does not import ProveIt, prove GRH, check the arithmetic Kummer adapters,
or rebuild the upstream ProveIt development.

PINS
----
Lean:    leanprover/lean4:v4.35.0
Mathlib: 56a005855ea17e0b0958f73ec801ae140b0a1679

lake-manifest.json also records the transitive dependency revisions.
The two default library targets are CommutatorDescent and TorsionEigenlift.

CLEAN REPRODUCTION
------------------
Install elan/Lean/Lake by the standard Lean installation procedure, then run
these commands from this directory, with network access on the first run:

    sh run.sh

The script executes these commands:

    lake exe cache get Mathlib.GroupTheory.Commutator.Basic Mathlib.Algebra.Module.Basic Mathlib.Algebra.Module.LinearMap.Basic Mathlib.Algebra.Module.Submodule.Basic Mathlib.Tactic.Module
    lake build
    lake env lean CommutatorDescent.lean
    lake env lean TorsionEigenlift.lean

The cache is an optional speed-up; compiling the pinned dependencies locally
with `lake build` is also possible. Preserve the included manifest for exact
dependency reproducibility. Both libraries are default targets, so a bare
`lake build` checks both. Do not infer a successful build merely from an
empty target list in a differently configured project.

EXPECTED AXIOM INVENTORIES
-------------------------
CommutatorDescent.commutator_isCocycle: [propext]
CommutatorDescent.commutator_restrict: [propext]
CommutatorDescent.existsUnique_normalized_extension: [propext, Quot.sound]
TorsionEigenlift.commuting_eigen: [propext, Classical.choice, Quot.sound]
TorsionEigenlift.unique_lift: [propext, Classical.choice, Quot.sound]

These are standard Lean logical axioms; no custom axiom or sorryAx occurs in
the printed dependency sets. There are no unfinished proofs or native_decide
calls in the source files.

VALIDATION PERFORMED FOR THIS ARCHIVE
-----------------------------------
The delivered lakefile was elaborated by Lake, its default-target
configuration checked, and both delivered source files compiled against an
existing checkout/cache of the exact pinned Mathlib revision. Temporary
local dependency links were used solely to avoid downloading the same
dependencies twice; they are not part of this project or archive.

Actual build output, direct compiler output, versions, and source hashes
are recorded in ../logs/. The .lake directory and generated .olean files
are intentionally omitted from the deliverable.
