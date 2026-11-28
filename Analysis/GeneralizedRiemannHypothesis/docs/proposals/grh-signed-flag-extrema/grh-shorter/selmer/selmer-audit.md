# Selmer sharp-minor audit

Pin: ProveIt 82d756a44de7a44a0a1a14ce974856bad9a1a835. All Lean paths below are relative to Analysis/GeneralizedRiemannHypothesis/Lean/grh/src.

| Anchor | Role |
|---|---|
| Lib/General/Algebra/FittingIdealsAndLengths.lean:251 | Upper bound on the kernel length for any square matrix modulo a. |
| Lib/General/Algebra/FittingIdealsAndLengths.lean:303 | Square matrix whose rows lie in the full lattice and whose determinant valuation is at most the length of an annihilated submodule. |
| Lib/General/Algebra/SharpMinors.lean:222 | Determinant multilinearity for finitely supported linear combinations of possibly infinitely many rows. Reused verbatim. |
| Lib/General/Algebra/SharpMinors.lean:263 | Identical final theorem statement, including arbitrary scalar specialization. |
| New/Congruences/Selmer/OneSystem.lean:439,451,459 | Produces a static set of polynomials, then a witness polynomial sharp at a prescribed point. |
| New/Congruences/Selmer/Line.lean:319,331 | Two applications of the sharp polynomial theorem. |
| docs/guide/chapters/lower.tex:140 | Explains how polynomial valuations control a common character specialization; path relative to the GRH directory. |

Source blob for SharpMinors is afe556fe010ee08780424d39ae85d64a13c61258. Its parent module is b319dc6787cd301eefca57ca60302b08584d6bff. The existing source has 275 physical lines. The candidate has 132; a unified diff adds 34 and deletes 177. A whole-identifier text search across every other Lean source found zero references to all seven removed declarations:

- length_matrixKernel_eq_length_linearMap
- length_linearMap_quotSpan_of_dvd
- length_linearMap_quotSpan
- mem_span_row_mul_diagonal_mul_iff
- length_quotient_span_row
- exists_span_row_eq_rowLattice
- isLeast_length_quotient_rowLattice

The diff applied cleanly in a dry run. SharpMinorsUnconditional.lean independently elaborates the new proof, including proofs of the two parent determinant estimates. The only substitution in the parent estimates is to diagonalize nonsingular matrices using Mathlib’s Smith-normal-form basis theorem for finite free modules over a PID, and to dispatch singular matrices directly. The source theorem over the arbitrary specialization is unconditional, with axiom list propext, Classical.choice, Quot.sound. The shorter contract harness is optional. It does not typecheck the whole import chain. The exact enumeration covers 2,712 cases including a unit precision scalar, empty dimensions, repeated rows, zero rows, and the mixed-minor example. To test complete integration in a built checkout, apply the patch from the ProveIt root, then run lake build Lib.General.Algebra.SharpMinors New.Congruences.Selmer.OneSystem New.Congruences.Selmer.Line from the Lean/grh directory.

## Adjacent prior proposals

The twelve proposal folders at the pin were compared. A keyword hit in a bundled upstream attribution table for SharpMinors.lean credits the original development. It does not present a proposed replacement of this theorem.

Five relevant historical report texts were also reviewed directly from their Git trees:

| Historical proposal | Git tree | Actual overlap |
|---|---|---|
| grh_dual_fitting | 342f84ade23776bdd4c14dc3b29a5a9b0307fb58 | Three results on relative Fitting costs, determinants at the origin and optimal block determinants. Its weaker determinant-at-origin proof uses the same imported annihilator lemma. Its block argument already packs rows with matrix units. |
| ribet_lattice_simplification | 554ae33d6407c8e3d66cadaa995465fd37a41784 | Uses elementary divisors and annihilators for relative costs, a distinguished coefficient and an unpadded main block. |
| ribet_module_duality | f44fb1f022f178c8b266b356b62c754675e1a70d | Uses evaluation duality for relative Fitting costs, triangular Fitting determinants, and Cayley–Hamilton in the Ribet quotient. |
| cm_norm_theta_simplification | c3692416f5d671974b499f2fd35c90fb64c140d0 | CM norm and theta sharpness witnesses in the derivative construction. |
| grh_frobenius_jet_simplification | 5e8479662835d6006a56756a0c107dbb77bd3509 | Frobenius-jet inversion in the augmentation ideal and local jet sharpness. |

Here the output must belong to the actual, fixed generating family of all maximal minors of the original stacked matrix. Arbitrary basis rows of the specialized lattice only yield linear combinations of those generators. The new squeeze uses the double inequality to prove that a minimizing original generator realizes the Selmer length. It simplifies the specialization theorem in SharpMinors, without changing Fitting costs, a determinant at the origin or a block determinant. The patch makes no savings claim for the historical targets. Its 143-line net count applies to the pinned tree. If future changes reuse a removed duality helper elsewhere, that helper will need to be retained and the eventual global count recalculated.
