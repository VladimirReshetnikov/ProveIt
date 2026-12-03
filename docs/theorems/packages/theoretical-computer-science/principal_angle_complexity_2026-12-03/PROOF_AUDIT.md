# Proof audit

## Critical points checked

1. **Manifold, not ambient openness.** Comparisons are restricted along a nonempty relatively open branch. The generic strict-contraction/full-row-rank set is dense by connectedness of Stiefel manifolds and analytic zero-set arguments. The map to cross Gram matrices is locally onto by an explicit continuous lift.
2. **Genuine promised inputs.** The two retractions are exactly orthonormal for small real parameters. Their normalization matrices have no cross-parameter terms, so both disappear in the squarefree jet ring. The complement E is orthogonal to both input spans; W is orthogonal to V and E and satisfies U^T W=I. This produces C+v Z+tu X^T Y, with affine *input* jets only. The normalizations are not assumed to be cheap algorithms.
3. **Smooth computation.** C^3 scalar primitives admit constant-size jet simulation because arity is fixed. Real Taylor coefficients at a fixed execution point are constants. Free linear forms do not hide nonlinear products: reverse-mode differentiation of the extracted trilinear scalar, followed by bidegree extraction, yields a tensor rank at most a constant times the original gate count. No multiplication rank is lost by an invertible Hessian factor; no costly conversion of its matrix entries is charged or needed.
4. **Generic spectral Hessian.** At a uniform nonzero spectrum the two Hessian eigenvalues are 2 f'(h) and 2(f'(h)+2h f''(h)). Both are nonzero at some h unless f is constant or affine in sqrt(h). For the latter a disjoint row/column rectangle retains nonzero Hessian coefficients and constant-fraction dimensions, with a separate inner-product proof when both ranks are 1. Analytic nonvanishing holds in both components of the square full-rank contraction domain by sign reflection.
5. **Volume statistics.** det(CC^T) is not handled by the fixed trace-function theorem, so its Hessian is separately derived. Its four normalized eigenvalues are 2, 2, -2 and 4r-2. det(I+gamma CC^T) and logdet(I-CC^T) have nonsingular Hessians at zero, and hence also at small nonzero uniform spectra.
6. **Rank premise.** The finite lower bound in terms of asymptotic tensor rank is independent of the numerical exponent. The exact rectangular exponent and finite-shape rank relation are explicitly adopted from the catalog, not inferred from a mere square upper bound. Zero-weight cases follow from flattenings. Fixed positive shape constants change asymptotic rank by at most a constant factor (or bounded derivatives of the exponent formula).
7. **Upper bound.** The r x N by N x s cross product dominates r x s by s x r and r x r operations by padding. For a rational f, denominator evaluated at a symmetric Gram matrix is invertible on the promised spectral domain; square it to obtain positive definite inversion. PSD determinant recursion correctly returns zero if a leading principal block is singular. No inversion of a singular endpoint is required in the determinant cases.
8. **Approximation.** The Rademacher estimator is unbiased and has relative variance at most 2 on positive semidefinite matrices. Median of independent group means gives the confidence amplification. Zero trace is returned exactly on every outcome; positive traces are subject to the stated probabilistic guarantee. There is no claim that every outcome for positive trace is positive. The approximation result is classical trace estimation applied to matrix-free frame products.

## Finite tests

`verify.py` tests exact rational orthonormal frames (including rational basis changes), complement identities, squarefree normalization and cross Gram jets, polynomial/rational and determinant mixed coefficients, closed Hessian entries, nondegeneracy for selected sizes, exceptional restriction, exact exponent table and threshold, and Rademacher moments by exhaustive sign enumeration. It uses SymPy and ordinary matrix operations. The recorded 2,071 checks are finite identity tests, not proof-assistant verification, timing measurements, or validation of the assumed theorem.

## Boundaries

- Sharp numerical exponents require the requested premises; no independent upstream proof validation.
- Exact nonuniform real arithmetic and bounded-arity smooth computations, not bit model, unrestricted nonsmooth primitives, or numerical stability.
- Input is two explicit orthonormal frames. Full-rank ambient spans with little/no complement and explicit projectors are distinct unsolved variants here.
- For general analytic nonrational functions only the lower bound is asserted; exact upper algorithms may require additional primitives.
- Targeted catalog and literature screening, not a worldwide priority certification.
