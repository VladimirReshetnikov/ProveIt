# Independent mathematical check

Reviewer: a separate collaborating mathematical agent in this session.
Date: November 30, 2026.

This records an independent derivation of the new finite-dimensional steps and a check of their hypotheses. It is not external peer review or a Lean kernel certificate. The reviewer shared the task context and communicated with the lead investigator; this was not a blinded review.

## Main channel model

The theorem requires the following assumptions.

1. `X` is uniform on the finite Boolean cube.
2. `U` is a binary sign with `E U = 0`. Write `u(x) = E[U | X=x]`, so `u` takes values in `[-1,1]` and has mean zero.
3. The environmental variable `R` takes values in `[0,1]` and is independent of `(X,U)`.
4. Given `R=r`, the noise signs are independent across coordinates, have mean `r`, and are independent of `(X,U)`. Equivalently, the binary channel producing `U` uses randomness conditionally independent of the observation channel, given `X`.
5. The observer receives `Y`, without the environmental variable `R`.

Conditional on every value of `R`, the observation `Y` is uniform. Consequently `R` is independent of `Y`, and the posterior mean is exactly the average of the fixed-rate noise operators. This is why the same mixing law appears after conditioning on `Y`; it would not follow for a nonuniform input.

The balance assumption makes `I(U;X) = E psi(u)` and `I(U;Y) = E psi(T_mu u)`. All logarithms in these formulas must use the same base. With natural logarithms, `psi'(r) = atanh(r)`.

## Convexity check

For positive weights `q_i`, define

`A(u) = psi^{-1}(sum_i q_i psi(u_i))`.

On the positive open cube, let `a=A(u)`. The exact Hessian quadratic form is

`D²A(u)[v,v] = E[psi''(u)v²]/psi'(a) − psi''(a) (E[psi'(u)v])²/psi'(a)^3`.

Put `K(psi(r)) = (1-r²) atanh(r)^2`. Differentiation in the entropy variable gives

`K''(psi(r)) = −2[atanh(r) + r/(1-r²)]/atanh(r) < 0`.

Cauchy–Schwarz and Jensen therefore make the Hessian positive semidefinite. Continuity covers the positive closed cube. Coordinate monotonicity and the pointwise absolute-value triangle inequality extend convexity to the entire signed cube. This last step handles the nondifferentiable origin without assuming differentiability there.

This derivation was checked independently. It is an entropy-specific instance of a known quasi-arithmetic-mean convexity criterion, which the report should credit.

## Mixture step and sharpness

The imported fixed-rate theorem gives `A(T_r u) <= r A(u)` on the balanced slice. Jensen for the convex function `A` then yields

`A(T_mu u) <= integral A(T_r u) dmu(r) <= (integral r dmu(r)) A(u)`.

The state space is finite, so ordinary finite-dimensional Jensen applies to arbitrary probability laws of `R`; approximation by finite mixtures is another valid justification.

For each information budget, choose `u(x)=a x_i` with `psi(a)` equal to that budget. Then `T_mu u = a (E R) x_i`; equality holds. This verifies the entire stated retention curve, including its exact constant and dimension independence.

Dictator **attainment** is justified. Dictator **uniqueness** should not be claimed for every environment: if `R` is supported on `{0,1}`, then `T_mu = q I+(1-q)J`; every balanced Boolean function, not only a coordinate, attains the Boolean-endpoint bound. Degenerate laws at 0 or 1 also have additional equalities.

## Nonlocal entropy-production check

For

`L = b N + integral_[0,1) (I−T_r) nu(dr)`,

assume `b >= 0` and `integral (1-r) nu(dr) < infinity`. In each fixed cube dimension, `||I−T_r|| = O_n(1-r)`, so the operator integral exists. Its negative is a Markov generator, it preserves the uniform measure and the mean, and

`lambda = b + integral (1-r) nu(dr)`

is its eigenvalue on coordinates. It is also its least eigenvalue on nonconstant Walsh levels, since `1-r^k >= 1-r` for every positive integer `k`.

For an interior balanced function, the supporting hyperplane of `A` yields

`E[atanh(u)(u−T_r u)] >= (1-r) a atanh(a)`.

Taking the limit after division by `1-r` gives the number-operator version; adding/integrating gives

`E[atanh(u) L u] >= lambda a atanh(a)`.

Differentiation along `exp(-tL)` and the chain rule then give `a'(t) <= -lambda a(t)`, and hence the claimed entropy curve. If `a=0`, the balanced function is identically zero and the assertion is immediate. Endpoint-valued functions should be handled through the integrated inequality by replacing `u` with `(1-epsilon)u` and taking a limit; do not silently substitute infinite `atanh(±1)` into a finite formula.

For `L=N^alpha`, `0<alpha<1`, scaling and integration by parts verify

`k^alpha = alpha/Gamma(1-alpha) * integral_0^infinity (1-exp(-ks)) s^(-1-alpha) ds`.

Its coordinate eigenvalue is exactly 1. Soft coordinate functions attain both the entropy-production inequality and the semigroup inequality. This checks sharpness for every fractional exponent, without importing a general subordinator theorem.

## Restrictions and counterexamples

- The hidden environment is essential to the mean-only retention formula. Revealing it changes the conditional-information expression.
- Nonnegative correlations are essential to the stated sharp mean-parameter form. A common random global sign with mean zero can preserve an even parity perfectly.
- The mean-adjusted radius `psi^{-1}(E psi(u)−psi(Eu))` is not convex on a nonzero-mean slice. On four equal atoms, take `m=1/2`, `v=(1,1,1,-3)` and `u(t)=m 1+t v`. As `t` decreases to zero through positive values,

  `E psi(u(t))−psi(m)=2t²−(16/9)t³+O(t⁴)` and
  `psi^{-1}(E psi(u(t))−psi(m))=2t−(8/9)t²+O(t³)`.

  The negative right second derivative rules out that extension of the method. The lead investigator additionally derived a direct counterexample to the biased fixed-information inequality for a perfect-or-resample environment; that is a stronger obstruction and should be distinguished from the convexity obstruction recorded here.

## Dependency and verification scope

The newly proved steps depend on the balanced specialization of the repository's sharp fixed-rate soft-channel theorem. The theorem has been identified from its statement; this review does not independently prove the entire source theorem or rebuild the source repository's formal proof. Numerical small-cube checks, if supplied separately, are diagnostics and do not replace the analytic argument.

Subject to that explicitly stated imported theorem, no gap was found in the convexity, hidden-mixture contraction, sharpness, nonlocal dissipation, or fractional-power arguments under the hypotheses above. A final claim of worldwide novelty or of a fully compiled Lean formalization is not supported by this review.

## Follow-up: adversarial review of the full manuscript

The full `paper.tex` was subsequently read, including its complete equality classification and fractional-dissipation rigidity. No substantive error was found.

The fixed-rate equality argument is valid. Equality at one intermediate correlation forces equality on an interval by the semigroup law. Both entropy expressions are real analytic on `(0,1)` because the strictly positive noise kernel sends a nonzero balanced field into the open cube. Analytic continuation extends the equality, and comparison at zero gives `R(u)^2 = W_1(u)`. Strict convexity of `s -> psi(sqrt(s))`, Jensen, and Parseval then force both degree-one Fourier support and constant absolute value. Expanding the square of a linear Walsh polynomial leaves only one nonzero coordinate coefficient. Thus dictator uniqueness for mixtures with positive intermediate mass is proved from the input contraction itself, rather than assumed from the source's attainment claim.

The fractional-dissipation equality argument also checks: equality of the nonnegative integrated jump deficits gives a positive intermediate correlation with equality; the supporting-plane chain then forces equality in the fixed-rate radius contraction, to which the preceding rigidity argument applies.

The explicit restrictions, reset-channel biased counterexample, hidden-environment counterexample, and exactly-one-flip exchangeable counterexample are correct. The source/build limitations are stated accurately as limitations of this session's verification, rather than being hidden behind the repository's existence.

## Optional quantitative radial stability lemma

The proposed bound was independently checked:

`a R(u) − R(a u) >= a(1-a) Var(u²)/(256 R(u))`

for `u != 0`, `|u|<=1`, and `0<a<1` on the finite probability space. Balancedness is not needed for this analytic lemma.

Write `r=R(u)`, `V=Var(u²)`, and `h(t)=R(tu)`. The strengthened curvature inequality `K''<=-4` gives

`h''(t) >= 2 E[psi''(tu)u²] psi''(h(t)) Var(psi(tu))/atanh(h(t))^3`.

For `0<t<=1/2`, the inequalities

- `E u² >= r²/2` (from `psi(x)<=x²` and `psi(r)>=r²/2`),
- `Var(psi(tu)) >= t⁴ V/4` (apply the minimum-slope bound to `s -> psi(t sqrt(s))` and use the independent-copy variance identity),
- `atanh(h(t)) <= (4/3) h(t) <= (4/3)tr`,

imply `h''(t) >= (27/256)t V/r`.

For the chord Green kernel `G(a,t)=min(a,t)(1-max(a,t))`, direct integration yields

`integral_0^{1/2} t G(a,t) dt = a/12-a³/6` when `a<=1/2`, and `(1-a)/24` when `a>=1/2`.

Both expressions are at least `a(1-a)/24`. Therefore the proof actually supplies the slightly larger coefficient `9/2048`, which implies the advertised `1/256`. The Green representation at an endpoint with a possibly unbounded derivative can be justified by continuity and the nonnegative second-derivative measure of a convex function, or by interior approximation. The condition `u!=0` must be retained because the displayed right side divides by its radius.

This quantitative lemma controls distance from constant absolute value for reset-channel near-optimizers; it does not by itself provide a quantitative estimate of distance from a dictator for arbitrary mixture laws.
