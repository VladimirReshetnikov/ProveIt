# Prefix-product height moments: a correct secondary refactor

Source pin: `9f4baafefb9e7b63eddc520f55747daf0ed20623`.
Scope: `Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/New/Spanning/MainTerm/GlobalSieve.lean`.

## Assessment

This is mathematically valid and appears distinct from the proposal collection, but its isolated net line saving is likely small or even negative once a generic lemma and the adelic adapter are counted. It should **not** be presented as the requested major simplification on its own. Its potential advantage is a reusable weighted-moment interface, not a demonstrated large deletion or a stronger estimate. The source already has an efficient support-count-times-maximum argument. The finite-sum kernel below has been checked by Lean 4.35.0 against the available pinned Mathlib component; the adelic specialization has not been compiled.

## Mathematical replacement

Write `f = numInfPlaces E`, `n = shape.n`, `p = n^6`, and `b = S.b`. Set

`U = b^(60 n^2)` and `R = U^2 = b^(120 n^2)`.

A head of length `i` is encoded injectively by its nonzero prefix products

`delta_j = t_0 ... t_j`, for `0 <= j < i`.

The proof of injectivity is already `headProduct_injective` (line 866): recover `t_j` as the quotient of successive prefix products. Let

`c_{j,v} = product_{a<j+1} frameScaleSq(v,a)`.

The weight factorization is already `globalWeight_scaledHead` (line 930). It gives a product over `j` of factors

`W_j(delta) = [delta_T integral] * product_v [|c_{j,v} delta_v| <= U] max(1, |c_{j,v} delta_v|^(-1))^p * genIndex(delta_T)^(p/2)`.

All these factors are nonnegative. The source assumptions say that `delta` is integral off `T`. On the support of `W_j`, it is therefore an algebraic integer; the existing scale bound gives `|c_{j,v}|^(-1) <= U`, hence `|delta_v| <= R`.

The product formula estimate in `prod_max_inv_norm_mul_sqrt_genIndex_le` (line 883), applied with this `R`, gives

`W_j(delta) <= R^(p f)`.

For the absolute multiplicative height `H = mulHeight_1`, integrality gives

`1 <= H(delta) = product_v max(1,|delta_v|)^2 <= R^(2 f)`.

Consequently

`W_j(delta) H(delta)^3 <= R^((p+6) f)`,

or equivalently

`W_j(delta) <= R^((p+6) f) H(delta)^(-3)`.

If the factor vanishes this inequality is automatic. Thus it holds on every prefix-product coordinate image. The already imported theorem `New.sum_height_inv_cube_le` in `MainTerm/Frequencies.lean:124` proves, for every finite `B subset E`,

`sum_{delta in B} H(delta)^(-3) <= 96^f`.

Enlarge the injective image of the heads to the Cartesian product of its coordinate projections. Nonnegativity permits this enlargement, and the product expansion then yields

`sum_heads globalWeight <= (96^f R^((p+6)f))^i`.

No independence of actual head coordinates is asserted: the Cartesian product is only a nonnegative majorant of their image.

Because `96 <= b`, `i <= n`, and `n >= 3`,

`(96^f R^((p+6)f))^i <= b^(f i (120 n^8 + 720 n^2 + 1)) <= b^(121 n^9 f)`.

For the final elementary inequality, `n^6 >= 729` implies

`n^8 - 720 n^2 >= 9 n^2 >= 1`.

Hence this recovers the current `b^(130 n^9 f)` interface with room to spare. However, the existing max-times-count argument already yields the finer exponent `f i (120 n^8 + 240 n^2 + 2)`, which also fits `121 n^9 f` for `n >= 3`. The moment route is weaker at this finer level (`720 n^2` instead of `240 n^2`), so the numerical constant `121` is not a genuine gain over the existing method. The subsequent `sq_sum_globalWeight_le` and `sieve` contracts can remain unchanged.

## Source boundary and counting

The old maximum-weight/counting route comprises these declarations:

- `isIntegral_headProduct_and_norm_le`, line 963;
- `globalWeight_scaledHead_le`, line 995;
- `sum_globalWeight_le`, line 1032.

The integration would retain prefix-product definitions/injectivity, `globalWeight_scaledHead`, the scale bounds, and the local product-formula estimate. It would replace the above route with a single height-majorant lemma plus the checked finite-sum theorem. Some support facts would move into the height-majorant proof rather than disappear. Therefore gross source span is not a net deletion estimate.

`PrefixHeightMoments.lean` checks the exact finite-sum facts required for this replacement:

1. An injectively encoded finite family is bounded by a product of coordinate moment bounds.
2. A bound on `w H^3` for positive `H` yields the inverse-cube majorant.
3. A common coordinate bound tensorizes to the number of coordinates.

Its three exported declarations report only `propext`, `Classical.choice`, and `Quot.sound`. No claim of a full GRH rebuild, or of a verified adelic adapter, is made.

## Novelty and exclusions

This changes the summation over prefix-product heads in the global Poisson sieve. It is not the existing primitive-residue-row average over lattices, the finite tuple packing bound for submodules, the local weighted shell interpolation, the CM Gaussian Mellin calculation, or the adaptive prime cutoff. It still uses the existing height inverse-cube theorem. That theorem's own proof and arithmetic constants are not new here.

## Broader analytic review

Several apparently larger directions were rejected:

- The final Landau argument is already only 258 physical lines; `Criterion` is approximately 100. Replacing whole-box twist nonvanishing repeats the earlier shorter-theta-lift proposal.
- The current `IsNearIsometry` is already a mean-square lower bound, not an operator-norm requirement. Spectral clipping would not remove an unnecessary operator-norm theorem.
- A positive gamma/Wishart representation for stationary Bessel periods would be novel relative to the inspected Gaussian-negative-moment and coherent-kernel proposals, but no exact representation for the mixed-sign Flensted-Jensen coefficient was proved. It is a speculative direction, not an established simplification.



## Additional novelty audit

The historical `grh-fourier-frames` proposal, section “A height bound from two charts at each complex place”, already proposes the inverse-cube height-sum bound (indeed with constant 54^f), replacing a denominator-ideal count in `Frequencies`. The present appendix reuses that existing idea and theorem; it does not claim the height bound or its derivation as new. The only new application is at the later `GlobalSieve.sum_globalWeight_le` consumer: pass to injective prefix products, dominate the coordinate weights by height moments, and factor the enlarged Cartesian product. No global source saving is claimed for this modest change.
