# Proof audit and limitations

## Critical proof obligations

1. **Input M.** The all-field quadratic mass bound is an accepted input from ProveIt's mass-law and graph-rigidity papers. It is used for upper bounds and the odd-cycle defect. The random-cut lower bound and the individual ranks of bipartite graph tensors are elementary and unconditional. Strassen's spectral duality is classical. The upper bounds do not require a converse to the mass inequality, CAT(0) geometry, or any exact rectangular matrix multiplication law.
2. **Full direct sum.** All branches are disjointly tagged at every party. Multiplicativity applies within one graph tensor, additivity to the direct sum. A nontrivial bipartition produces a block diagonal matrix. Empty cuts are only used in the per-branch averaging argument and never claimed to be spectral points.
3. **Forest averaging.** For any prescribed edge crossing vector on a forest, freely choose one bit per component, then propagate. This gives exactly `2^(n-k)` assignments. Cyclic graphs would not satisfy this independence claim.
4. **Complete library.** The matching recursion uses the mass bound on *every remaining subset*. Trees and rooted forests use the real weighted Laplacian of positive spectral edge weights and the arithmetic mean of its nonzero eigenvalues. The auxiliary matrix is real regardless of the original tensor field. Cauchy–Binet counts exactly the root multiplicity; root choices are branch tags, not distinct supports. The even-order balanced-cut eigenvalues are explicitly verified.
5. **Sampling.** Uniform subsets without replacement are used. Maclaurin bounds the exponential moment; union bound is over a finite coordinate grid. Rounding down preserves every nonnegative subset constraint and loses at most a factor two per complete branch (not per edge). All bounds hold on one common outer region; the probability statement is therefore uniform in the field. The upper bound is not a claim that each sampled library is near-optimal, or that all outer-region tables are spectral.
6. **Asymptotic quantifiers.** First take tensor powers of a fixed finite library. Then allow `n,k,N` to vary. For fixed `q`, the logarithmic overhead is `O(log n)` and disappears when `k/log n -> infinity`. No interchange of limits or finite-power uniformity is asserted.
7. **Odd cycles.** Weighted masses at a three-vertex path give `d(u,w)<=4 epsilon` if both edges have deficits at most `epsilon`; triangle inequality follows from routing two wires. Iterating along the even path in an odd cycle yields `epsilon>=1/(2 ell-1)`. Hence at least one branch loses a uniform positive amount at every spectral point. No compactness argument beyond the classical maximum formula is required.

## Finite validation

`verify.py` passed 6,424 exact assertions in 31 categories (see recorded output). It enumerates small forests and matchings, verifies weighted determinant and principal-minor formulas, checks cut independence and count identities, exercises rational feasible mass tables, verifies sample-moment and discretization inequalities, and checks the finite sharp examples. The code uses integers and fractions; its random test seed is fixed. These checks do not establish the universal theorems or evaluate the true asymptotic rank beyond the stated proved certificates.

## Not established

- Independent verification of Input M or its upstream preprint.
- Formal Lean/Rocq proof, peer review, or worldwide novelty/priority.
- Exact rank of the full matching library for all finite `q,n`, or exact minimizing library for all finite `N`.
- Efficient deterministic search for a library or explicit uniform tensor decomposition / circuit-size speedup.

The manuscript states exact hypotheses and bounds rather than claiming an unconditional resolution of a named open problem.
