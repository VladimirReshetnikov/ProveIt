# Source and proposal comparison

The comparison uses VladimirReshetnikov/ProveIt at `9f4baafefb9e7b63eddc520f55747daf0ed20623`. The `docs/proposals` tree has Git ID `8590247563dacd39a26f1dfc0922d281ac02786a`, the `docs/guide` tree `4ba6c085e02fe79440e4ee53d6ab803ec77ac778`, and the `Lean/grh` tree `3745972de3048d4c77eecaf6ae717312b6c406c0`. Paths below are relative to `Analysis/GeneralizedRiemannHypothesis`. The comparison concerns simplifications proposed for the supplied proof. Complementary minors, dual highest weights and the reproducing kernel of a Schur module are classical.

## The thirteen proposal folders

| Folder | Mathematical replacement already proposed |
|---|---|
| dirichlet-grh-prime-windows | A fixed-order sine weight and a small zero-free disk for primes in growing-modulus windows. |
| grh-cartan-translation | Cyclic translation of permutation-module fibres and frame descent for a Cartan argument in local Galois cohomology. |
| grh-proof-simplifications | Bordered Selmer twisting determinant, Hecke continuation by generator counting, and a sharper arithmetic Frobenius substitution estimate. |
| grh-tuple-packing-and-minors | Counting sublattices through generators and a matrix-word estimate for a real principal minor. |
| grh_adelic_minima_and_cm_periods | Counting short adelic vectors by residue classes and evaluating a CM period by Mellin–Poisson expansion. |
| grh_cup_transgression_review | Quotient cup-homotopy and Frobenius descent for a local cup-product identity. |
| grh_kummer_simplification | Direct Kummer character and commutator in local lifting. |
| grh_quadratic_descent | Two-generator quadratic chart for the unitary Hilbert 90 specialization and twisted root. |
| grh_simplification | Direct neighbour lattice and integral section for a finite Heisenberg vacuum, together with compact-torus Fourier reconstruction. |
| grh_simplification_42fef19f | Two-index lattice estimates and a redesign of auxiliary ranks, graded Cayley coordinates, and a block LDU big-cell chart. |
| grh_simplification_proposal_2e2be247 | Finite-Hecke symmetrizers, Satake comparison and a spherical adjoint identity, plus residue-projector gluing. |
| grh_weighted_cover_review | One weighted-cover theorem for finite and real frame estimates. |
| rallis-intersection-count | Exact intersection-type counts for the Rallis neighbour sum. |

The supplied script inventories all 27 TeX, 23 Markdown and 49 text files across these 13 folders. The text files include machine output and inherited inventories. Five source identifiers for the present argument have no exact matches in these 99 files. The table identifies mechanisms from the actual dossiers. A keyword miss alone cannot establish additionality.

### Closest comparisons

* The rank-redesign paper uses principal Jacobi minors at `grh_simplification_42fef19f/grh_simplification_review/report.tex`, around line 1108, to prove that block boundary pivots are units for elimination on a Hermitian big cell. The present proposal uses the full two-frame pairing of **complementary Weyl weights** to identify an integral Gram isometry.
* The Selmer determinant in the three-shortening paper is a determinantal pencil whose kernel controls Selmer length and whose specialization realizes a sharp minor. A block determinant is common background. No change of integral Weyl coordinates or Gram isometry is constructed in that argument.
* The current tuple-packing paper estimates the size of a principal minor along matrix products. The proposed Weyl duality requires exact identities between complementary weights, including vanishing minors and determinant twists.
* The guide itself explains odd adjugate transfer in `docs/guide/chapters/J11.tex`, lines 58–85. It uses complementary minors to compare local edge exponents. This is a genuine mathematical antecedent for the adjugate convention. J11 does not use the normalized two-frame kernel to construct the duality witness of `Lib/GLn/Dual.lean`.
* The historical `gram_adjoint_simplification/gram_adjoint.tex` at commit `692a43ef4e7941ecea85df9c591ce2532eea1b97` uses the Weyl–Fock identity (GH=hI) to control the integral **gluing adjoint** and eliminate auxiliary frame counting. Its proof works with the inverse Gram form up to the hook factor. Complementary-weight unimodular isometry is a different target and introduces no hook denominator. The historical `grh_coherent_kernel_proposal/coherent_kernel_simplification/report.tex` at `065d677592940df3a48762d427d3efa6bd3acdef` computes a real Weil action through a Gaussian generating vector. The present proof uses a finite-degree polynomial kernel and integral coordinate descent. Both historical main texts were consulted.
* The historical height-and-Schur-calibration report, as described in `grh_simplification/audit/proposal_audit.md` under the older package also called `grh_simplification`, determines a scalar from one vector and treats height homogeneity and mixed Gram recurrences. The old Hermitian flag-density proposal is described in the rank-review's `audit/proposal_exclusions.tsv` as a Jacobian calculation on a real quotient by a triangular algebra. These two comparisons use historical inventories.

## Comparison with the compact Lean implementation

The compact upstream has a directly relevant antecedent. At lsernau/grh-lean commit `72fead102f663d5c7a407964a13dc0cf9d977207`, see `grh-compact/src/Lib/GLn/Branching/Branching.lean`, Git blob `669d2de08c3fa16386120153629ca6cde94e5dde`. Lines 70–97 construct an integer matrix directly from signed complementary minors. For each column, the compact code extends its ordered row embedding to a permutation, uses its sign and complementary rows, proves a block determinant identity, proves the product belongs to the dual-weight space, then invokes `sum_coords_nablaBasis`. Lines 102–121 prove the isometry. They use Schur's lemma to compare two forms, fixing the scalar at the frame. This compact file thus already pioneered a direct integral-coordinate construction. The mixed-column determinant in the proposed proof accepts arbitrary columns, avoids extending tableau row embeddings, and gives the Gram identity by another specialization of the same formula.

[Compact implementation](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/GLn/Branching/Branching.lean#L70-L121)

## Source footprint and compatibility

In `Lean/grh/src/Lib/GLn/Dual.lean`, lines 141–383 comprise **243 physical lines** dealing with reindexing column types, computing each complement, signs, assembling the signed tensor permutation, and restricting it through the split tensor embedding. The conservative main target in the paper is the 223-line subrange 161–383. Lines 141–159 give a reindexing lemma that a port can reuse. The signed general-minor lemma in lines 78–105 adds 28 lines. Lines 417–458 contain 42 lines of assembly, some reusable for the inverse, the distinguished frame and equivariance. Together these disjoint ranges comprise 313 physical lines. They include comments and white space. The net effect of a Lean port additionally charges the new proof and any retained helpers. The public structure and the public theorem statement fall outside these totals.

Scanning all 811 project Lean source files (809 in `src`) found no mentions of the 15 identified helper names in any other file. The public theorem is called in the same file at lines 481, 602 and 1091, feeding the expanded isometry statement, the integral mixed Cartan embedding and the dual-weight pairing. The hook-denominator corollary has a use at `New/OneLift/ComparisonOperator/LineCoordinates.lean:733`. In the auxiliary determinant construction, `exists_isDualPairing_of_isHCParam` is called at `New/Determinant/AuxiliaryForms/LastPath.lean:259` and `SpanningForms.lean:435,443`. The line-coordinate consumer at line 733 feeds `New/OneLift/ComparisonOperator/FirstFactors.lean:673`. Keeping the old tensor-witness interface as an external public API would require retaining its independent tensor theorem. Project-internal savings apply when only the in-tree consumers and the public GRH contract need preserving.

The import graph already reaches `Lib.General.LinearAlgebra.HermitianMatrices`, `Lib.GLn.SchurModule.WeylKernel` and `Lib.GLn.SchurModule.SchurMatrix` from `Lib.GLn.Dual`. The proof needs neither a new external mathematical library nor an appeal to downstream duality. The audit is a lexical and import-graph check. It does not execute the full project build.

[Readable implementation](https://github.com/VladimirReshetnikov/ProveIt/blob/9f4baafefb9e7b63eddc520f55747daf0ed20623/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/Lib/GLn/Dual.lean#L78-L484)

## Later revisions checked

Two subsequent commits through `5c2a860e8c92b7227b33e3d43e099fef1e04847c` leave the guide and proposal trees unchanged. The first, `95d7b72278adece125fccd17504bff14262d0614`, edits elementary-divisor code and indexes. The second removes unused declarations across the development. Its only hunks in `Lib/GLn/Dual.lean` start at lines 1050 and 1064 of the old file. Lines 161–383 and the public isometry proof therefore remain as audited. Historical line links in this report point to the original analysis pin.

[Compare the two revisions with the analysis pin](https://github.com/VladimirReshetnikov/ProveIt/compare/9f4baafefb9e7b63eddc520f55747daf0ed20623...5c2a860e8c92b7227b33e3d43e099fef1e04847c)
