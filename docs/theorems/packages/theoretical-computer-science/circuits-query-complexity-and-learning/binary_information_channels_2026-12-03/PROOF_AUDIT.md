# Proof audit and formalization plan

This is a self-review of the mathematical derivation, not independent peer review or a machine-checked proof.

| Claim | Key check | Dependence |
|---|---|---|
| Information supermodularity | Couple high to low per coordinate. The four information terms equal the observations with low baseline and disjoint upgrades. Chain-rule difference is I(A;B|U,C), because A and B are independent given C without U. | Standard finite information identities |
| Comonotone comparison | Optimize over couplings, then maximize square of coordinate sum to rule out incomparable support. Rounding and uniform continuity handle arbitrary marginal laws. | Supermodularity; no BSC extremal theorem |
| Sharp BMS profile | Independent posterior coordinates are sufficient. The sign/magnitude representation of a symmetric posterior gives fair reliability sign and reliability independent of input. Apply common-state comparison then homogeneous bound. Soft coordinate attains. | Imported theorem |
| Comparison rigidity | Two-copy min/max preserves marginals. Equality forces vanishing gap on support pairs by continuity. Two distinct support levels force modular set function and zero conditional total correlation. The upgrade matrices conditional on low outputs are invertible, because high correlation is positive and degradation is nondegenerate. Product of conditional output marginals therefore pulls back to product input law. A mixture of two products with independent fair marginal inputs can differ in at most one coordinate. | No imported extremal theorem |
| Biased coordinate strictness | Taylor coefficients are positive even at boundary by continuity. Log ratio is strictly convex in the coefficient index and starts at zero; coefficients cross once. Equality of unattenuated sums gives strict negativity after smaller weights on high indices. | Elementary series |
| Full optimizer classification | Equality requires zero gaps in both inequalities; erasure endpoints are exceptions to the biased-coordinate strictness. | Imported bound; preceding rigidity |
| Quantitative two-level gap | Symmetrize supermodular set function; cardinality averages form convex sequence. Its chord from 1 to n gives exact binomial average coefficient. Relative parity vector realizes sharpness, binary when n=2. | Elementary discrete convexity |
| Fixed-capacity and inverse law | Strict concavity follows from decreasing derivative ratio; moments recover R^2 on compact [0,1]. Weak continuity is uniform by a finite net. | Elementary real analysis |

## Important limitations

- The sharp theorem is for one binary output U; the comparison identity itself is valid for any finite U.
- Reliability is observed (or is a sufficient posterior statistic of the channel), independent of the input, and the per-coordinate noise is conditionally independent. It does not cover arbitrary hidden or dependent errors.
- The equality classification requires a product reliability law with a nonconstant common marginal. It is not an equality classification of the fixed-noise imported theorem or of every correlated environment.
- The heterogeneous upper bound is claimed sharp only if some marginal dominates all others in first-order stochastic order.
- The quantitative coefficient is sharp uniformly over finite output alphabets and pairs of levels, not asserted to be optimal for binary outputs in every dimension.
- The inverse map is continuous, not asserted to be well-conditioned in a numerical sense.

## Suggested Lean decomposition (unimplemented)

1. Use finite alphabets for input, summary and noisy output, with `ENNReal` mass functions or normalized real weights. Define mutual information via finite entropy sums with `Real.negMulLog`; prove chain rule, nonnegativity of conditional mutual information and product conditional entropy.
2. Define the coordinatewise heterogeneous BSC kernel and the high/low joint kernel. Prove the four marginal identities and the gap identity by expansion and chain rule. The finite lattice theorem is then a short consequence.
3. For finite reliability supports, formalize coupling rearrangement either by the compact optimization proof or by the level-by-level increasing-differences telescoping proof. For equal marginals, the latter avoids LP compactness: at each threshold update only coordinates meeting the threshold and upper-bound each increment by the full ordered update; take expectations.
4. Import the `OAI.SoftChannel204.softContraction` interface (pinned source in SOURCE_AUDIT.md) with a bridge between entropy and soft channel representations. Derive the main finite-support bound and verify soft-coordinate attainment directly.
5. Prove two-level total correlation and rigidity on finite supports using invertible two-by-two linear maps, product distributions, and covariance expansion. Then prove biased-coordinate strictness via `tsum` coefficient identities and sign crossing.
6. Extend to continuous reliability laws by integration and uniform continuity of the finite input/output mutual information. Prove posterior-symmetric output representation via conditional expectation or first treat finite output channels and take finite quantizations.
7. Formalize the moment and fixed-capacity consequences separately; the sharp coefficient is a finite combinatorial calculation and is a good early target.

No Lean files or claimed compilations of these new results are included. Numerical regression checks cannot establish any infinite-dimensional or universally quantified claim.
