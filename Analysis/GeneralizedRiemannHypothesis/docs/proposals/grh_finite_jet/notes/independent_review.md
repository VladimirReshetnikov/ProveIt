# Independent review: fixed-order binomial cutoff selection

Reviewed against the readable Lean source at ProveIt commit
`76ce887a3a010b572d8b4c00cc99f3ecbd3ec2bf` and the expanded proposal corpus fetched through
`e091e5131af582af7dcc6f0ed4c9367f0569c6cc`. This note reviews a mathematical replacement;
it is not a Lean compilation or verification claim.

## Verdict

The fixed-order binomial selector is valid, including its uniformity in the
arithmetic coefficient and the full data-selection dependencies. It supplies the
weaker polynomially small signed error actually required by the endpoint. The
important new step is to enlarge the admissible window from `[V,2V]` to `[A,A²]`,
keep the cancellation order fixed, and let the real Laplace sampling points tend
to zero. A finite Taylor jet suffices. No Gamma distribution, growing derivative
order, Cauchy estimate, or complex transform identity is required by this selector.

This is a further simplification **after** the adaptive far-cutoff proposal. The historical real-sample proposal is credited for its finite algebraic identity; that retired proposal is not assumed to supply a compiled Lean API. Neither favorable
cutoff selection nor the finite-difference kernel itself is new relative to that
baseline. The precise overlap is recorded below.

## 1. Complete elementary selection argument

Let `N≥2` be fixed. Let `f:[0,∞)→R` be continuous with

`|f(v)| ≤ C(1+v)`.

For real `s>0`, let `F(s)=∫₀∞ f(v)e^(−sv)dv`. Assume that for some `r,M>0` and a
polynomial `P` of degree at most `N−2`,

`|F(s)−P(s)| ≤ M s^(N−1)` whenever `0<s≤r`.

For `t>0` with `Nt≤r`, define

`p(v)=Nt e^(−tv)(1−e^(−tv))^(N−1)` for `v≥0`.

Every assertion needed about this kernel is elementary:

1. `p≥0` and its cumulative integral is `(1−e^(−tv))^N`, because differentiating
   this last expression gives `p`. Its mass on the half-line is exactly one.

2. Binomial expansion and finite interchange give

   `∫ f(v)p(v)dv = Nt Σ_{j=0}^{N−1} (−1)^j binom(N−1,j) F((j+1)t)`.

   Each term is absolutely integrable by the linear growth bound. A forward
   difference of order `N−1` kills any polynomial of degree at most `N−2`, so the
   same alternating sum of `P((j+1)t)` is zero. Hence, with

   `C_N=N^N 2^(N−1)`,

   `|∫ f p| ≤ C_N M t^N`.

   This constant follows simply from `(j+1)≤N` and the sum of the absolute
   binomial coefficients. The sharper finite-difference derivative constant is
   unnecessary.

3. The lower weighted tail satisfies

   `∫₀ᴬ (1+v)p(v)dv ≤ (1+A)(1−e^(−tA))^N ≤ (1+A)(tA)^N`.

4. Since `p(v)≤Nt e^(−tv)`, the upper weighted tail satisfies

   `∫ᴮ∞ (1+v)p(v)dv ≤ N(1+B+t⁻¹)e^(−tB)`.

   The upper unweighted tail also equals `1−(1−e^(−tB))^N` and is at most
   `N e^(−tB)` by Bernoulli's inequality.

Take `A≥1`, `B=A²`, and `t=A^(−3/2)`. The mass of `[A,A²]` is at least

`1−A^(−N/2)−N e^(−sqrt A)`,

so it is at least `1/2` for all sufficiently large `A`. The minimum of `f` on this
compact interval is no larger than its weighted mean there. Removing the two
tails from the full average therefore produces some `W∈[A,A²]` with

`f(W) ≤ 2 C_N M A^(−3N/2) + 4 C A^(1−N/2) + 6 C N A² e^(−sqrt A)`.

No assertion of small absolute values, or simultaneous separate smallness of two
functions, is used here.

## 2. Uniform signed coefficients and all constants

Let `f_c=f_0−c f_1`, where both fixed functions have the preceding properties with
one common radius and constants `C,M`. One may replace their individual constants
by their maximum. The Taylor polynomial is `P_c=P_0−cP_1`, and the growth and
Taylor-remainder constants are bounded by `(1+c)C` and `(1+c)M`.

Suppose `0≤c≤A^6`. Then `1+c≤2A^6`. The preceding estimate gives

`f_c(W) ≤ (4 C_N M + 8 C) A^(7−N/2) + 12 C N A^8 e^(−sqrt A)`.

The full-average term was enlarged using

`6−3N/2 ≤ 7−N/2` for every `N≥1`.

All thresholds in this argument are independent of `c` within the stated range.
They may depend on the two fixed functions and on the fixed integer `N`, which is
permitted at the GRH endpoint.

For `A=x^(ε/12)`, choose any fixed integer

`N>14+48/ε`.

Then `(ε/12)(7−N/2)<−2`, so the first term is `o(x^(−2))`. The exponential term is
also `o(x^(−2))`. The rounding expense for `x₁=floor(e^W)` is at most

`26(1+c)e^(−W) ≤ 52 A^6 e^(−A)`,

which is again `o(x^(−2))`. The final report also proves the sufficient crude bound `2(log y+1)/y` directly from the coefficient estimate; that variant incurs `8 A^8 exp(−A)` and avoids the sharper count-error input. Consequently the rounded signed error is at most
`x^(−2)` eventually. Strict inequality in the choice of `N` supplies the margin
that absorbs all fixed constants.

## 3. Real Laplace samples suffice, even near zero

The source formula at present is stated for complex `u` with `Re u>2`:

`∫ R_q(e^v)e^((1−u)v)dv = (G_q(u)/u−c_q)/(u−1)`.

The selector only needs real samples at `s>0`, with `u=1+s`. For these samples
there is a direct Tonelli proof valid for every `u>1`. Write

`S_q(v)=Σ_{n≥1} λ_q(n)(1/n−e^(−v))_+`,

where `λ_q(n)≥0`. For each `n≥1`,

`∫_{log n}^∞ (1/n−e^(−v))e^(−sv)dv = n^(−1−s)/(s(1+s))`.

Tonelli interchanges the positive sum and integral. The resulting Dirichlet series
converges for `1+s>1`. That fact is already proved inside
`LSeries_lambdaKResidueClass_eq_add_logDerivMean`, via the `LSeriesHasSum` facts for
characters times von Mangoldt. Expose its convergence statement rather than
reasoning from the value of an unconstrained `tsum` alone. Subtracting the
elementary transforms of `v/φ(q)` and `c_q` yields

`F_q(s)=[G_q(1+s)/(1+s)−c_q]/s`, for every real `s>0`.

Thus the proposed port does not need analytic continuation of an integral-defined
function from `Re s>1` to `Re s>0`, or differentiation under a Laplace integral.
The only local analytic fact is that the displayed expression has a Taylor jet
at zero. `analyticAt_logDerivMean_of_one_le_re` proves analyticity at one, and
`ofReal_re_logDerivMean_one` proves the centering required for removability.
Alternatively, the real Dirichlet-series identity makes `G_q(u)` real for real
`u>1`; continuity at one proves the same centering without a separate analytic
continuation argument for the imaginary part.

The linear growth `|R_q(e^v)|≤|c_q|+13v` follows from the elementary initial
portion of `Zeros/PrimeNumberTheorem.lean`: the count-error bound and its integral
representation. That portion should be separated from its quantitative PNT
imports. No convergence assertion `R_q(y)→0` is used.

## 4. All arithmetic scale conditions checked

Fix `0<ε<1/100`, and let `A=x^(ε/12)`, `B=A²=x^(ε/6)`.

Apply `Parameters.exists_eventually_isLargeScale` with parameter `ε/2`. This gives
one fixed exponent `n` and all lower scale conditions at `A`, for all sufficiently
large `x`. Every lower condition remains true for `W≥A`. The only upper condition
is `100(6logW+1)≤logx`; check it at `B`, where it is

`100(εlogx+1)≤logx`.

This holds eventually because `100ε<1`. In particular there is no doubled-window
`600log2` cost. The exact eight fields have been checked:

| IsLargeScale field | Check on `[A,B]` |
| --- | --- |
| `log_W_le` | Check at `B` as above. |
| `const_le` | Monotonicity of `log` from `A`. |
| `mul_y_le_W` | Monotonicity from `A`. |
| `classNumber_le` | Monotonicity from `A`. |
| `n_pos` | Independent of `W`. |
| `add_one_le` | Monotonicity from `A`. |
| `le_mul_log_W` | Monotonicity of `log` from `A`. |
| `pow_le` | Monotonicity from `A`. |

The least ranks `m,r` and tower exponent `s` depend only on `x`. Choose them and
the sparse set `T` at scale `A`. The sparse-set theorem gives

`towerDeg(s)≤|T| A^6`.

The tower degree is positive, so `T` is nonempty and
`c=towerDeg(s)/|T|≤A^6`. The actual data coefficient is exactly this ratio:
`Data.card_aPlaces` gives the numerator, and `Data.HasFields.bPlaces_heq` fixes
the denominator. The sparse predicate itself contains no `W`.

After selecting `W`, continue the existing constructor after its places block.
Choose the least multiple `b` of `q₁(s) floor(e^W)` above `e^(W^6)`. Its existing
bound gives `W^6≤log b≤W^6+1`, and the old sparse set has sufficient density since
`A^6≤W^6`. The selected scale also obeys `W≤sqrt x` through `IsLargeScale`, as
required by the sparse/rank inputs.

The prime-window theorem is eventual for **every real `W`** with the fixed
exponent `n+7`. Since `A→∞`, its threshold holds uniformly on `[A,B]`. The existing
constructor checks all logarithmic starts in `[log b,24m log b]` lie in
`[W,W^(n+7)]`; those inequalities depend only on `IsLargeScale`, so they survive.
The principal level primes and norm elements can therefore be chosen after `W`.

Finally,

`log b≤W^6+1≤x^ε+1≤2x^ε`, and `m≥sqrt x`.

The signed main inequality, already available under the adaptive-cutoff proposal,
is consequently bounded by `17φ(Q)(2x^ε)^5/sqrt x + x^(−2)`. This preserves the
old looser numerical endpoint with coefficient `544φ(Q)+3`.

A small interface caution: `log x₁≥W−1≥A−1`, not necessarily `log x₁≥A`.
The new signed selector does not need the old absolute-error wrapper's exact
lower bound `x^(ε/12)≤log x₁`. Do not promise that unchanged stronger wrapper.

## 5. Novelty boundary and scope of the deletion

The existing `grh_adaptive_far_cutoff` proposal already introduces the signed
remainder, freezes the place set before selecting the far cutoff, and bypasses
the quantitative pointwise PNT at that cutoff. Those are baseline assumptions,
not new claims of this proposal.

The existing `grh_real_samples_and_nearest_poles` proposal already proves the
finite-difference identity with positive kernel

`e^(−cv)(e^(hv)−1)^m`.

The present density is its specialization `m=N−1`, `c=Nt`, `h=t`, multiplied by
`Nt`. Its forward-difference polynomial cancellation can also be reused. It must
not be advertised as a newly discovered finite-difference kernel.
The earlier theorem assumes a nonnegative input in order to conclude positivity
of Taylor coefficients. Here the input `f_c` is signed. Reuse its finite-sum
integral identity under absolute integrability, not that positivity conclusion;
positivity belongs to the kernel in the present argument.

What those proposals do not supply is the fixed-order estimate on `[A,A²]` from
a finite jet at the origin, its uniform control for the frozen coefficient
`c≤A^6`, and its arithmetic endpoint propagation. In the earlier real-sample
argument, the order varies to certify every Taylor coefficient at a fixed
far-right center; in the adaptive-cutoff argument, a growing Gamma order
concentrates the mass in `[V,2V]`. Here a fixed finite difference samples near
zero and only polynomial accuracy is requested.

Relative to that combined baseline, this removes the adaptive selector's entire
Gamma/Cauchy/concentration proof and its low-rate transform-derivative adapter.
It replaces them by the four elementary kernel identities above, a finite
polynomial-cancellation bound, and monotonicity on a larger admissible window.
The source `Tauberian.lean` has only one import site in `src`, namely
`New/Reduction/Zeros/PrimeNumberTheorem.lean`. The old adaptive proposal already
removes its original pointwise-PNT consumer but retains/reuses some Gamma
helpers. This refinement needs none of them. Their removal from the GRH
dependency closure should be verified after the actual import refactor; no net
Lean line count is asserted before that port.

The independent prime-window input remains quantitative and still imports
`ZeroFreeRegion.lean`; no claim to remove all zero-free theory is valid.

## 6. Source anchors

All paths below are relative to `Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/`.

- `New/Reduction/Zeros/PrimeError.lean`: `primeRemainder` (65),
  `analyticAt_logDerivMean_of_one_le_re` (172),
  `LSeries_lambdaKResidueClass_eq_add_logDerivMean` (263),
  `integral_primeRemainder` (293), `ofReal_re_logDerivMean_one` (335).
- `New/Reduction/Zeros/PrimeNumberTheorem.lean`:
  `abs_countError_le` (53), `primeRemainder_eq_integral_countError_sub` (80),
  `abs_primeRemainder_sub_le` (116), quantitative PNT consumer (217).
- `New/Reduction/Data/Existence.lean`: sparse-set theorem (498),
  `Parameters.IsLargeScale` (629), scale existence (653), exact-fields bridge
  (739), admissible-data constructor and frozen-place split (825–895).
- `New/Reduction/OneSidedBound.lean`: exact signed algebra inside
  `Data.primeRemainder_le` (34–67), endpoint (125–153).
- `New/Reduction/PrimeSums.lean`: `card_aPlaces` (79),
  `f_eq_card_aPlaces_mul` (83).
- `Lib/Analytic/PrimeNumberTheorem/Tauberian.lean`: transform differentiation
  (33), Gamma integrals (81,91), Taylor/localization estimates (119,244), final
  pointwise theorem (319).

## 7. Independent computational regression

`../finite_jet_checks/verify_binomial_cutoff.py` was executed successfully and
recorded 872 passing checks in `binomial_cutoff_results.json`. It checks all
monomial cancellations for `2≤N≤12`, translated progressions, CDF differentiation
and endpoints, exact normalization, the generic partial-fraction Laplace
identity, rational exponential/sine/signed examples, the coefficient bound, and
the endpoint exponent inequality. Independent Laplace quadrature had relative
error below `4.1·10⁻¹¹³` at 110 decimal digits.

Both weighted tails are normalized by their entire analytic bound before
quadrature, so tiny tails are compared relatively. The suite includes values
near `10⁻⁴²²` and `10⁻¹⁰²¹⁵³²`. A deliberate negative control with `N=10⁶,A=100`
has window mass only about `1.917·10⁻²⁰`, while the valid sufficient threshold
`A≥max(4,log(4N)²)` passes. The normalized average of the noncentered test function
`f=1` is exactly one, illustrating why the Taylor-jet hypothesis is indispensable.
These are regression checks of formulas, not a substitute for the proof or a
Lean verification.

