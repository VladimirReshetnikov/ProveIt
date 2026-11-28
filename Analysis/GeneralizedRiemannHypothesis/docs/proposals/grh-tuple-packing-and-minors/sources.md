# Source and proposal inventory

Source pin: 82133e18e1418c9cab0bd785857bdbe0b4aa15ba
Lean: v4.35.0
Mathlib: 56a005855ea17e0b0958f73ec801ae140b0a1679

The final theorem is about Riemann zeta and Dirichlet L-functions. The review follows two internal estimates. It is not a fresh independent verification of Main.lean.

## Source links at the pin

- Public endpoints: https://github.com/VladimirReshetnikov/ProveIt/blob/82133e18e1418c9cab0bd785857bdbe0b4aa15ba/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/Main.lean
- Three main inputs: https://github.com/VladimirReshetnikov/ProveIt/blob/82133e18e1418c9cab0bd785857bdbe0b4aa15ba/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/New/Reduction/MainInequality.lean
- Analytic endpoint: https://github.com/VladimirReshetnikov/ProveIt/blob/82133e18e1418c9cab0bd785857bdbe0b4aa15ba/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/New/Reduction/OneSidedBound.lean
- Human-readable account of Theorem B and its second moment: https://github.com/VladimirReshetnikov/ProveIt/blob/82133e18e1418c9cab0bd785857bdbe0b4aa15ba/Analysis/GeneralizedRiemannHypothesis/docs/guide/chapters/rank.tex
- Rank-one exponential bound, lines 422–446: https://github.com/VladimirReshetnikov/ProveIt/blob/82133e18e1418c9cab0bd785857bdbe0b4aa15ba/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/Lib/SiegelWeil/Mass.lean#L422
- Rank-recursive argument, lines 83–190: https://github.com/VladimirReshetnikov/ProveIt/blob/82133e18e1418c9cab0bd785857bdbe0b4aa15ba/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/New/Spanning/RemainingTerms/Discriminants.lean#L83
- Uniform bound, lines 743–776: https://github.com/VladimirReshetnikov/ProveIt/blob/82133e18e1418c9cab0bd785857bdbe0b4aa15ba/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/New/Spanning/RemainingTerms/Discriminants.lean#L743
- Corank consumer: https://github.com/VladimirReshetnikov/ProveIt/blob/82133e18e1418c9cab0bd785857bdbe0b4aa15ba/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/New/Spanning/RemainingTerms/LatticesOfCorank.lean#L619
- Semilocal comparison, lines 232–248: https://github.com/VladimirReshetnikov/ProveIt/blob/82133e18e1418c9cab0bd785857bdbe0b4aa15ba/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/Lib/Adelic/Adeles/SemilocalProducts.lean#L232
- Semilocal consumer: https://github.com/VladimirReshetnikov/ProveIt/blob/82133e18e1418c9cab0bd785857bdbe0b4aa15ba/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/New/Spanning/MainTerm/FillingLevel.lean#L549
- Projection estimate: https://github.com/VladimirReshetnikov/ProveIt/blob/82133e18e1418c9cab0bd785857bdbe0b4aa15ba/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/New/Appendix/DiscreteSeries/MinorSecondOrder.lean#L305
- Principal-minor consumer: https://github.com/VladimirReshetnikov/ProveIt/blob/82133e18e1418c9cab0bd785857bdbe0b4aa15ba/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/New/Appendix/DiscreteSeries/OneMinor.lean#L585

The disjoint arithmetic ranges above occupy 184 physical lines at the pin. They include signatures, comments and some generally useful results. The private matrix region (62–291) occupies 230 more lines. These are source ranges proposed for replacement or bypass, not a forecast of net deletions.

## Catalogue

- Dirichlet_GRH_Weil_simplifications
- grh-characteristic-polynomial-filters
- grh-parahoric-fock
- grh-signed-flag-extrema
- grh-trace-lattice-simplifications
- grh-two-simplifications
- grh_adaptive_far_cutoff
- grh_coherent_kernel_proposal
- grh_compact_localization
- grh_finite_jet
- grh_flag_density_simplification
- grh_quadric_density
- grh_simplification_proposal_2e2be247
- grh_simplifications
- shorter-theta-lift-proof
- signed_theta_gain_simplification

Catalogue at the pin:
https://github.com/VladimirReshetnikov/ProveIt/tree/82133e18e1418c9cab0bd785857bdbe0b4aa15ba/Analysis/GeneralizedRiemannHypothesis/docs/proposals

A later scan at e0e8be2ba728f0acf0d4c2b3532509c35b91dd18 added grh_link_stabilization_82d756a. Its construction corrects isotropic lifts and uses an ambient bordered Gram determinant. Another read at 0b21395a9f0463534b5ffe4f0ae9f0f35ba7c4a0 found no additional bundle relative to the union of those catalogues. In that later tree the uniform sublattice lemma starts at line 708 rather than 743. Its call to the coordinate recursion persists. The Mass and MinorSecondOrder blobs are identical to the pin.

## Closest earlier mechanisms

- grh_lattice_count. Annulment of individual rows counts frame extensions; coordinate projection gives consecutive ideal-zeta powers for the lattice sum. The latter feature was already implemented. The new estimate partitions by the exact generated submodule of one tuple. The historical report already notes a benchmark exp(d).
- grh-fourier-frames and grh_finite_grids. A block ODE and Jacobi's formula give a dimension-uniform second-order estimate with constant 27. The checked-in segment proof uses a public allowance of 10000. Here the primitive estimate is an ordered two-crossing bound on each word, before the logarithm.
- grh-trace-lattice-simplifications: Euclidean height counts for rational subspaces and a compact Haar calculation. grh-two-simplifications: finite Fourier and Gram-matrix genus counts. Two-precision sieves: Poisson sampling at different precisions. None of these mechanisms partitions tuples by their entire span.
- grh_link_stabilization_82d756a: an integral correction and bordered Gram stabilization in a different lattice calculation.

Historical context is also recorded in the pinned proposal bundles' own exclusion inventories. These are statements of differentiation within the reviewed repository, not historical-priority claims about the underlying mathematics.
