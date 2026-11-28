STANDALONE LEAN COMPONENT VALIDATION
===================================

These files validate reusable pieces of a proposed simplification. They do
not constitute a compiled integration into ProveIt or a verification of its
complete RH/GRH proof. No project-specific common-kernel construction,
stableProducts balance, Gaussian integral, or shell-matrix criterion is
implemented here.

Pinned environment:
  Lean:    leanprover/lean4:v4.35.0
  mathlib: 56a005855ea17e0b0958f73ec801ae140b0a1679

BalancedCore.lean proves:
  - A complex balanced set omitting c!=0 lies in the open disk of radius |c|.
  - Its Lebesgue outer measure is at most pi*|c|^2, without measurability.
  - A*(1/T)^2 <= tau^2 if A<=4, T>0, and 1/T<=tau/2.
  - The exact pi version and the extended-nonnegative inverse-area endpoint.
  - A natural-number exponent inequality and the complete scalar Gaussian
    moment budget, retaining the source constant 36 and proving it fits the existing
    (L^2)^(99*n*(j+1)) contract when D=s+3*n+1 and 4<=L, D<=L, 1<=n.
    The bound exp(1+36*pi)<=L^145 leaves at least 45 units of exponent slack.

ProjectionCore.lean proves:
  - Pairing with the image of a Hermitian idempotent equals its squared
    Euclidean norm.
  - The explicit witness z*Pu/|Pu|^2 obeys constraints annihilating P,
    realizes the prescribed scalar pairing, and has squared norm |z|^2/|Pu|^2.

Both files print axiom reports. Successful reports use only the standard
propext, Classical.choice, and Quot.sound; no sorryAx or new axioms are used.
The compile logs and check_results.json record the tested source hashes.

Reproduce with a normal Lean/Elan installation from this directory:

  lake update
  lake exe cache get Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls Mathlib.Analysis.Complex.ExponentialBounds Mathlib.LinearAlgebra.Matrix.ConjTranspose Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring
  lake build
  python3 check_components.py

Alternatively, reuse a pre-existing checkout and cache at the pinned commit:

  python3 check_components.py --lean /path/to/lean --mathlib /path/to/mathlib

Repeat --mathlib to layer partial caches. The script checks source revisions
and writes only to this component directory. Exact build paths in the JSON
are evidence from this run, not requirements for another machine.
