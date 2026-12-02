# Proof dependencies and scope

All results refer to fixed alphabets and fixed parameters. Every
almost-sure statement uses the stated independent probability model.

## Logical modules

| Conclusion | New argument in this manuscript | External or previously supplied ingredients |
|---|---|---|
| Exact critical intersection | Product Hausdorff nullity plus first-stick Lipschitz transversality | Poisson representation of GEM residuals; source's covering/transversality architecture |
| Critical avoidance rate | Running-minimum bound after full-environment conditioning; explicit first-passage transform | Standard Poisson exponential martingale and bounded optional stopping |
| Subcritical power bound | Fractional exponential moment and one-variable optimization | Poisson moment formula |
| Positive intersection dimension | Finite-alphabet energy estimate; affine parameter support; regeneration at every digit | Frostman/energy criterion and classical generic slicing |
| Larger-gauge nullity | Conditional covering cost at environment-selected LIL times | iid finite-variance law of the iterated logarithm |
| Positive intersection measure | Localized L2 density; affine overlap; regenerative zero-one amplification | Standard weak L2 compactness, Fubini, Kolmogorov zero-one law |
| Prime predecessor powers | Exact divisor-to-digit identity; l1/Hausdorff continuity; packing transfer | Accepted web family 011 full prime-predecessor partition theorem |
| Ewens critical exclusion | Exact finite paintbox law and explicit coupling error | Elementary beta/gamma integrals; continuum avoidance theorem proved here |
| Rare Ewens tuples | Exact expectation, uniform gamma ratio, Riemann sum | Elementary weighted cycle counting |
| Unequal alphabets | Compound-Poisson cover and fixed-point elimination in active factors | First-passage lemma already proved here |
| Countable intersection | First-residual localization and independent minima | Beta distribution of residual fractions |

The equality case, the quantitative avoidance theorem, the unequal
alphabet result, and the permutation consequences do not depend on
generic slicing or on the accepted new arithmetic theorem.

The prime application imports the full limiting partition of p - 1,
not merely a law for its largest prime factor. The import is exactly
identified in source_manifest.json.

## Delicate points checked in the proofs

1. Condition on full generating stick environments, leaving the selected
   first fractions independent. The clocks are not claimed to be
   measurable functions of the compact sets alone.
2. Relevant witnesses away from the digits force first fractions away
   from 1, where beta densities could otherwise be unbounded.
3. Take an infimum over scales after conditioning. No independence at an
   adaptively chosen scale is used.
4. Regenerative events need not be independent across scales. Their
   limsup is a tail event of independent Poisson increments.
5. Local L2 localization is weakened to a prefix-measurable event before
   averaging over the next stick.
6. Intersections are not assumed continuous under Hausdorff convergence.
   Arithmetic abundance uses strict witness inequalities and Portmanteau.
7. Ewens tuple counts retain multiplicities of different invariant subsets
   having the same size. They do not count just distinct attainable sizes.

## Interpretation of the numerical artifacts

Exact rational finite checks verify algebraic interfaces. Numerical
roots and simulations are diagnostics and illustrations. None proves an
infinite-scale theorem, global novelty, an optimal rate, or an exact
Hausdorff gauge.
