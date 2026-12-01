# Lean-facing formalization plan

## Status

This is a plan, not a Lean proof artifact. No new `.lean` file containing an unproved theorem or a placeholder proof is included. Neither this plan nor the accompanying numerical checks establish kernel verification of the research result.

The intended dependency is `OAI.InformationTheory.SoftChannel.Main` in the `openai/math` project at commit `3344da59991ed94f9ba711217b29c1d760badfa6`, with its own pinned Lean 4.34.1 toolchain and Mathlib manifest. Do not import `ComparatorChallenges.SoftChannel204`, whose theorem is intentionally a comparison target rather than a proof.

## Existing definitions and proved interfaces

Use the existing `OAI.SoftChannel204` definitions directly:

| Mathematical object | Existing Lean name |
| --- | --- |
| Boolean cube | `Cube n` |
| Uniform expectation | `avg` |
| Natural-log entropy deficit | `psi` |
| Nonnegative inverse of psi | `psiInv` |
| True binary mutual information | `info` |
| Independent-noise operator | `noise` |
| Closed soft channel | `Closed` |
| Strict interior soft channel | `Interior` |
| Soft dictator | `softCoordinate` |
| Walsh number operator | `numberOperator` |
| Entropy production | `production` |
| Sharp production curve | `F` |

The existing proved statements are `softContraction`, `softAttainment`, `softInformationIdentity`, `sharpProduction`, and `fullMain`, all in that namespace. The comparator's `SoftContraction` is quantified over arbitrary means and rho in [-1,1]; the new mixture theorem specializes it to zero mean and rho in [0,1].

Primary references:

- [Public proof module](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/InformationTheory/SoftChannel/Main.lean).
- [Standalone comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SoftChannel204.lean).
- [Comparator configuration and permitted axioms](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SoftChannel204.json).

The configuration has `enable_nanoda = false`. It is not evidence for a second-kernel check. Before any future integration, build the pinned source and inspect the exact imported theorem's axiom closure.

## Phase A: scalar calculus and the radius

Define `radius u := psiInv (avg (psi ∘ u))`. This differs from `psiInv (info u)` until `avg u = 0` has been proved.

Required lemmas, with all endpoint hypotheses explicit:

1. `psi` is even, continuous on [-1,1], strictly increasing on [0,1], maps that interval onto [0,log 2], and has derivatives artanh r and 1/(1-r^2) in (-1,1).
2. `psiInv` is the continuous inverse on that range. Reuse the source's inverse facts where their hypotheses match; `Function.invFunOn` alone does not give inverse identities outside the range.
3. For finite probability weights, define K on [0,log 2] through the inverse; prove its continuous endpoint extensions, the displayed first and second derivatives, concavity, and strict concavity.
4. Establish the Cauchy-Schwarz bound in the Hessian calculation, weighted by the finite uniform measure. All denominators are positive on the open positive orthant.
5. Deduce convexity on the open positive orthant using a line-segment second-derivative theorem, then close the domain by continuity.
6. Prove coordinate monotonicity; combine it with the coordinatewise absolute-value triangle inequality to extend convexity to the whole cube.

This route avoids asserting differentiability of `radius` at zero. An alternative whole-cube Hessian proof must separately handle line segments crossing zero.

### Quantitative radial stability

For the supplementary bound `c*radius u - radius (c*u) >= c*(1-c)*Var(u^2)/(256*radius u)`, no balance assumption is used. The additional obligations are:

1. Prove `K'' <= -4`, hence the Jensen remainder `avg (K ∘ psi ∘ (t*u)) <= K (avg (psi ∘ (t*u))) - 2*Var(psi(t*u))`.
2. Prove the variance comparison for a scalar increasing map whose derivative is at least a positive constant, using two independent copies on the finite probability space. Apply it to x -> psi(t*sqrt x), including the derivative at zero.
3. Bound `psi r` between `r^2/2` and `r^2`, and bound artanh r by `4*r/3` on [0,1/2].
4. Establish the second-derivative lower bound along the nonzero ray, `f''(t) >= (27/256)*t*Var(u^2)/radius u` for 0<t<=1/2.
5. Prove the one-dimensional Green-kernel identity and integrate the lower bound, using the rational comparison `27/6144 >= 1/256`.
6. Pass from interior vectors to the closed cube by `u -> s*u`. The denominator remains bounded away from zero because the fixed original u is nonzero. This theorem measures amplitude variance only and must not be restated as a distance-to-dictator theorem.

## Phase B: finite mixtures, then probability measures

Start with a finite list of correlations r_j in [0,1] and nonnegative weights w_j summing to one. Define the channel by a finite sum. Prove:

- Preservation of the mean and the bounds [-1,1].
- Balanced identity `info u = avg (psi ∘ u)`.
- `radius (noise r u) <= r * radius u` from the existing `softContraction`, the range conditions, and inverse monotonicity.
- Jensen plus the preceding inequality gives `radius (sum_j w_j noise r_j u) <= (sum_j w_j r_j) * radius u`.
- Applying psi yields the stated information profile.
- Existing soft-coordinate noise identities prove sharpness.

Then use a probability measure on the subtype [0,1]. Each coordinate of `r -> noise r u` is a polynomial and hence continuous and bounded. Define `mixtureNoise` using coordinatewise Bochner integrals, establish integrability, and apply Jensen in the finite-dimensional cube. Alternatively, approximate the measure weakly by finite atomic measures and use continuity of the finitely many coordinates and of the first moment. The approximation route should state exactly which convergence theorem is invoked.

The probabilistic interpretation requires one additional finite-sum calculation: latent R is independent of the input X, conditional coordinate flips have correlation R, and R is not revealed. The observation is uniform, so the posterior soft channel is exactly `mixtureNoise mu u`. Independence and non-revelation are hypotheses, not consequences of exchangeability alone.

## Phase C: equality and endpoint cases

The existing source proves attainment; uniqueness is a new obligation.

For the fixed-rate equality theorem prove, in order:

1. Semigroup identities for noise and preservation of zero mean.
2. Propagation of equality at rho_0 in (0,1) to every rho in [rho_0,1].
3. Strict interior smoothing for nonconstant u and 0 < rho < 1.
4. Real analyticity of the scalar function `avg (psi ∘ noise rho u) - psi (rho * radius u)` on (0,1), and the identity theorem on that interval.
5. Its second-order expansion at zero, identifying `radius u ^ 2` with the first-level Walsh mass.
6. Parseval, strict Jensen for s -> psi(sqrt s), and the elementary identity for the degree-two coefficients of the square of a first-level Walsh polynomial.

The conclusion is zero or a soft coordinate, for n >= 1. At n = 0 the only balanced input is zero. rho = 0 and rho = 1 must be separated.

For probability mixtures, prove the nonnegative defect has zero integral only if it is zero almost everywhere, then use positive mass on (0,1). For measures supported on {0,1}, prove the scalar radial equality lemma separately: `radius (a*u) = a*radius u` for 0 < a < 1 exactly when the absolute value of u is constant. Point-mass endpoint measures have equality for all balanced u.

## Phase D: nonlocal generators

Represent the operator on a fixed finite cube as a real matrix, or first diagonalize it in the Walsh basis. Given b >= 0 and a positive measure nu on [0,1), impose `Integrable (fun r => 1-r) nu` and define

    L = b*N + integral (Id-T_r) nu(dr),
    lambda = b + integral (1-r) nu(dr).

The finite-dimensional matrix-integrability obligation follows from `1-r^k <= k*(1-r)` for each integer degree k. Prove `L chi_S = (b*|S| + integral (1-r^|S|) nu(dr))*chi_S`.

For interior, balanced, nonzero u, differentiate the radius and apply its supporting-hyperplane inequality at u. This gives jump production. For the local term either use `sharpProduction` directly or take the r-to-1 limit. The existing `numberOperator` has the needed normalization. All scalar factors are nonnegative and all denominators nonzero.

For the flow theorem, prove that exp(-t L) is a Markov matrix, preserves constants and the uniform measure, and maps interior inputs to interior inputs. One route uses finite-measure truncations of nu and products or exponentials of Markov matrices, followed by a finite-dimensional limit. Then prove the derivative of the flow, apply the scalar differential inequality, and extend to closed inputs by scaling and continuity.

The zero input should be discharged before division by artanh(radius u). Boundary production need not be formalized; the finite profile is obtained by continuity.

## Phase E: fractional operators and counterexample

Define N^alpha spectrally, with zero eigenvalue mapped to zero and 0 < alpha <= 1. For 0 < alpha < 1, prove the integral representation using scaling, the Gamma integral, and integration by parts. Verify integrability at both ends. The first eigenvalue is exactly one, so lambda = 1 without an unspecified constant.

For the biased obstruction, a purely asymptotic formal proof is preferable to numerical inversion: use a biased Boolean function, expand the entropy at its interior mean to second order, and compare the positive limiting gap `(1-r_m^2)/2`. The four-point function with three values +1 and one value -1 provides a fixed finite example. The accompanying exact rational certificate concerns an alternative soft counterexample, not the full asymptotic result.

## Integration gates for a future verified version

1. Build the pinned original project before changing it.
2. Add new modules importing proved source modules only.
3. Compile all new theorems with no unproved assumptions or placeholder proof tactics.
4. Inspect `#print axioms` for the new end theorems and compare the resulting statements against the mathematical manuscript.
5. Record toolchain, Mathlib revision, source commit, exact build command, and actual result. Do not claim these gates have passed before running them.
