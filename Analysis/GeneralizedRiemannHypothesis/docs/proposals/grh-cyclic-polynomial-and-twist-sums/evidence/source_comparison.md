# Source and overlap evidence for the spherical cyclic polynomial

All source paths below the repository's `Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/` are relative to [ProveIt at the fixed revision](https://github.com/VladimirReshetnikov/ProveIt/tree/9f4baafefb9e7b63eddc520f55747daf0ed20623/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src). Physical line counts include documentation, whitespace and interfaces.

| File | Source boundary | Consequence for the proposal |
| --- | --- | --- |
| `Lib/LocalGL/SphericalChainLemma.lean` | 45, 55 | Preserve the definition of `HasRootChain` and the ambient polynomial adjoint lemma. |
| Same | 62–178 | Partial-Hecke geometric calculation already targeted by the prior proposal. |
| Same | 180–409 | 230-line candidate rewrite window. Includes chain cancellation (184), conjugate annihilation (214), truncated polynomial recurrence and evaluation (234, 246), divided-difference vector recurrence (269), root bound by pairing (302), and assembly (335). Shared recurrence lemmas or wrappers used by a port must be counted as retained implementation. |
| Same | 420, 433–468 | The public two-output wrapper uses the earlier geometry here. The earlier proposal already claims its input construction. |
| Same | 498, 512, 594 | Public consequences are the endpoint root bound, full root string and ambient polynomial orthogonality. |
| Same | 520–560 | The coefficient comparison under the scalar central action proves reciprocal-conjugate symmetry. The finite-support multiplicity argument replaces this step if integrated. This gives a separate 41-line comparison region. The subsequent lower-half induction still needs a root bound and reflection. |
| `New/Congruences/FirstOrder/HeckeStrings.lean` | 317 | Applies `isRoot_chain_of_norm` to a local spherical automorphic form. |
| `New/Congruences/FirstOrder/TiedTraces.lean` | 787 | Applies `pairing_aeval_heckeCoset_eq_zero` to arbitrary pro-Iwahori-level vectors. The orthogonality statement must retain that larger domain. |

The current public filenames above have Git blob IDs `81d563d9332d4311f6470e929d6f9a2b69b74fe0`, `9117c6cb8f039def9cd380b487d29aae13d2704b`, and `e32ea30da2620ccc1c164008adfd13392de1bb20`, respectively.

## Closest proposal

The closest existing package explicitly retains the positive-form argument and its chain cancellation. Its section on the tail parahoric gives the normalized Gram identity, the forward/adjoint recurrences and the spherical averages of the chain vectors. Those results are earlier work. It does not calculate the cyclic minimal polynomial as the reduced denominator of a rational function, state its multiplicity formula, use that polynomial to cancel a chain, or derive reciprocal reflection from it. [Prior proposal, algebraic input](https://github.com/VladimirReshetnikov/ProveIt/blob/9f4baafefb9e7b63eddc520f55747daf0ed20623/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_simplification_proposal_2e2be247/grh_simplification_report/sections/02b_chain.tex#L122-L197) and [explicit retention of positivity and cancellation](https://github.com/VladimirReshetnikov/ProveIt/blob/9f4baafefb9e7b63eddc520f55747daf0ed20623/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_simplification_proposal_2e2be247/grh_simplification_report/sections/04_integration.tex#L42-L48).

At that package's older source revision `2e2be247561b157e0c6fe9d2ac061a444865c54b`, its review ranges in this module were 62–203 and 458–493. Matching declarations and proof bodies moves these to 62–178 and 433–468 in the present source. The 230-line candidate window above excludes both.

## Earlier characteristic-polynomial filters

An archived proposal carries a particularly similar title. Its primary text, retrieved by Git blob `dc1b435e6472164a0018111256ed461ee3d7d65b`, factors the characteristic polynomial at a chosen eigenvalue, normalizes the complementary factor to one at that eigenvalue, and uses it to detect generalized eigenspaces in twisted trace transfer. Its eigenfunctional lemma feeds SortedExponents. Those arguments neither compare a polynomial with its q-dilate nor identify the annihilator of a spherical Hecke cyclic vector. [Archived report, filter theorem](https://github.com/VladimirReshetnikov/ProveIt/blob/2e2be247561b157e0c6fe9d2ac061a444865c54b/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh-characteristic-polynomial-filters/grh_simplification_report.tex#L266-L310).

## Scope of the comparison

The accompanying proposal inventory records the tree IDs of all 13 live packages and the Git blob IDs of all 50 TeX and Markdown texts. The other packages address auxiliary primes, Cartan descent, Frobenius valuation estimates, Selmer determinant twists, Hecke L-function continuation, lattice counting and minima, CM periods, cup/Kummer cocycles, unitary descent, Heisenberg neighbours, compact Weyl Fourier reconstruction, Rallis bounds, real and finite covers, and Cayley and big-cell coordinates. No other live package was found to give the cyclic-polynomial argument. This is a comparison with the specified repository collection.
