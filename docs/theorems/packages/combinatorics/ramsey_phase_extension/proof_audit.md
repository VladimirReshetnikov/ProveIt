# Proof audit

## Imported premises

- OpenAI Math family 172, exact tensor criterion, as catalogued in `docs/theorems/web/openai/combinatorics/172-classification-of-finite-euclidean`.
- ProveIt `docs/theorems/packages/combinatorics/multiparameter_euclidean_ramsey/paper.tex`, blob `5a024b05547f9f6329f52e362ac72021db01b967`: local tensor reduction, second-order rank implications, corank-one classification. The local lifting argument is recalled in the manuscript.
- Standard linear algebra, algebraic geometry dimension arguments, and Nakayama's lemma. The cycle packing construction is proved explicitly (classical Walecki decomposition plus matching insertion).

## New proof chain

1. Edge-disjoint spanning cycles leave a connected nonbipartite complement. Off-diagonal equations on the unused edges kill the compression kernel; the used cycles force each diagonal parameter to vanish.
2. Cayley rotations transfer independence of commutators to independence of actual rotated simplex quadratic spaces. The union of the base simplex, its negative, and rotated copies has exactly c sum-difference relations. Complete the row span to dimension D.
3. Tangent variations on each non-base simplex separately realize every skew coefficient in its quotient row. Open rank conditions permit rational base points with all deletion minors nonzero.
4. For arbitrary coefficient matrices, the projective primal and dual incidence varieties have dimension below the coefficient space in the indicated regimes. This proves maximal rank and excludes low-joint-rank duals, not just a heuristic count.
5. The weighted energy form is nondegenerate and its tangent kernel has dimension greater than half the tangent space. Thus there is a velocity in the kernel with nonzero quotient energy. Choose an injective coefficient map avoiding that fixed pure-square direction and vary the velocity without changing the map. This supplies the augmented-rank witness.
6. Nonvanishing rational conditions at t=0 certify generic conclusions for every algebraically independent t; the value t=0 itself is not claimed non-Ramsey. Exact local lifting uses Nakayama; no general second-order completeness assumption is made.
7. Heredity gives the subset threshold and minimal obstructions. Low-dimensional restriction duals lift to the original dual kernel, so exclusion of low joint ranks gives uniform surjectivity of the restricted second-order systems.

## Limitations

- Only the rational-affine stereographic family and bounded-degree polynomial versions are covered. No claim for arbitrary special families or the unrestricted Möbius-reduced corank conjecture.
- For d>=7, the previously unresolved small-k, larger-corank range is not fully settled. The exact new threshold is proved for floor(2G/floor(d/2)) <= k <= G. For k>G use the catalog's existing corank-one result.
- No explicit finite coloring or dimension bound is supplied. No formal Lean build or independent peer review was performed. The source search does not establish priority.
- The verification is exact modular arithmetic but finite. The full proof is independent of the finite checks.
