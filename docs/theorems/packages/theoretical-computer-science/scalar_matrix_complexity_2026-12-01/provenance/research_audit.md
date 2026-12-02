# Research and proof audit

Research date: 1 December 2026. The user requested new asymptotic-complexity results from ProveIt's theorem collection, including `web`, and instructed that all claimed source results be assumed correct.

## Retained contributions

### Banded scalar statistics

The manuscript proves a bandwidth-uniform exact lower bound `Omega_a(n b^(omega-1))` for four scalar statistics on unit-diagonal positive definite banded matrices, uniformly in any positive proximity radius to the identity. The lower bound applies to finite computation trees with bounded-arity C^3 scalar primitives and comparisons. It matches the exponent of classical block elimination and selected inversion. The accepted equality `omega = 9/4` gives the numerical exponent `1 + 5 beta / 4` for `b = n^(beta+o(1))`.

The arithmetic upper-bound architecture is credited as classical. The dense determinant/matrix-multiplication equivalence, reverse differentiation, and asymptotic sum inequality are also credited. The contribution is the scalar lower-bound transfer and its uniform bandwidth, conditioning, and smooth-computation scope.

### Rectangular Gram statistics

For N by r data, the finite scale is `F(N,r) = N r exp((ln r)^2/(4 ln N))`. Five scalar targets have lower bound `Omega_a(F(N,r))` and upper bound `O_epsilon(F(N,r) N^epsilon)`. The fifth target is the quartic polynomial `trace((X^T X)^2)`, or the sum of squared column inner products. The theorem also transfers to implicit low-rank positive semidefinite perturbations and ridge effective dimension.

This theorem uses the full accepted rectangular rank/exponent formula, which is stronger than the square equality alone. Its lower bound uses a third derivative at a nonzero but arbitrarily small data matrix, a factor-18 tensor restriction comparison, and the same smooth computation lemma. The uniform upper bound uses a finite aspect-ratio grid, so no dimension-dependent constants are silently assumed uniform.

### Sparse-pattern extension

Disjoint complete tripartite subgraphs yield a lower bound through the border rank of a direct sum of rectangular multiplication tensors. The exact asymptotic sum formula supplies the shape-sensitive refinement. General border-rank additivity is not assumed, and no matching algorithm is asserted for every sparsity pattern.

## Mathematical reviews

Parallel agents independently reviewed the proof, with all authoring and review performed in this research session. This is not external peer review or proof-assistant verification.

The reviews checked:

- The eight-component jet algebra and the chain rule for arbitrary bounded-arity C^3 gates.
- Constant-overhead reverse differentiation and bilinearization of a scalar trilinear form.
- Open execution cells, regularity of intermediate gates, and the border-rank limit when branches vary near the base point.
- All four triangle coefficients and all five nonzero Gram coefficients.
- Fixed diagonal, bandwidth-one and rank-one endpoints, small dimensions, and positive-radius promises.
- Uniform floor bounds for triangle packing and the factor-18 finite-shape comparison for Gram matrices.
- The finite-grid uniform upper bound and domination of dense inverse/determinant cost by the Gram-product scale.
- The block Schur-complement and backward selected-inverse recurrences.
- Sylvester's determinant identity and the inverse-trace/effective-dimension transfers.
- The use of the asymptotic sum inequality on all summands together, rather than adding separate border-rank lower bounds.

Review corrections incorporated before delivery: explicit exclusion of fixed-diagonal bandwidth zero; a separate bandwidth-one proof; correct local domain for general scalar/spectral transformations; proper coefficient extraction notation; explicit treatment of all-scalar versus mixed rectangular sums; and a small-dimension clarification in input-dependence arguments.

## Repository duplication screen

The research inspected the pinned main theorem index, web catalog index, relevant theoretical-computer-science statements, matrix multiplication family, exact asymptotic sum package, and related simulation packages. A separate reviewer searched the entire pinned `RESULTS.md` for banded/bandwidth/Cholesky/logdet/inverse-trace/smooth-circuit and Gram-statistic complexity overlap. It also read the pinned original family 379.6 introduction and consequences files. No matching retained result was found in that inspection.

The screen was targeted, not an exhaustive reading of every proof in every repository package. It does not certify worldwide historical priority. The retained claims are presented as fully proved derivations from explicitly accepted inputs, with this novelty limitation.

## Candidate rejected after a deeper novelty check

A proposed second manuscript on minimal-transversal counting was removed from the new-results package. It reconstructed a valid hybrid reduction with `3n+2M_k-1` variables and width `max(k,3)`, but a deeper independent check found the exact same construction, proof, and resource ledger in an earlier source:

[Principal-Ideal, result 020: a hybrid of direct short-edge encoding and long-edge cancellation](https://github.com/Principal-Ideal/Subexponential-Algorithms-for-Minimal-Transversal-Counting-and-Connected-Domination/blob/4f49a9345e29adac5b0764a79fa8a9728f692b7d/archive/020/proof.md).

The initial comparison had read that repository's main research manuscript while missing the separately archived result explicitly linked from its README. Its novelty claim was withdrawn. Neither that reconstructed paper nor its test counts are included as a new result or in the delivered verification totals. The rectangular Gram theorem was developed separately and is not a reformulation of that rejected candidate.

## Verification scope

`verification.json` records actual exact-rational checks: 30 triangle-gadget cases, 32 Gram-gadget cases, 106 banded positive-definite block comparisons, 7 independent small Leibniz expansions, 40 jet-algebra cases, 4 edge cases, and the finite parameter-inequality checks. An independent reviewer additionally checked a Gram example directly from the full symbolic expressions.

The supplied code uses schoolbook dense multiplication. It does not implement, benchmark, or independently verify the adopted fast multiplication theorems. Finite checks support the reductions; the written mathematical proofs establish the asymptotic statements.

## Scope boundaries

The lower-bound model uses exact real scalar primitives of fixed arity and finite deterministic comparisons. It does not cover arbitrary bit manipulation, floor/digit extraction, approximate numerical output, matrix-valued unit-cost oracles, or randomized expected time. Upper-bound claims retain a fixed positive exponent slack. Exactness is essential: sufficiently small perturbations can make fixed-tolerance approximation trivial.
