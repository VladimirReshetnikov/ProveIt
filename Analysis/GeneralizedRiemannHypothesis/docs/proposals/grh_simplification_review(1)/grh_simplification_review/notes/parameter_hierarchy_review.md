# Parameter hierarchy: attempted additional simplifications

Revision: `cb598e155abe988e665222b7865f30f2c10bebef`. This memo records an independent check requested after the novelty audit. No large new simplification was established.

## The parameters are already integral

The actual scales `natX`, `natX₁`, `natB`, the weights, ranks, prime levels, and divisibility moduli in `Data` are natural numbers. Their real logarithms are stored only to organize inequalities. `Existence.lean` constructs `x₁ = floor(exp W)` and the least multiple of `q₁ x₁` above `exp(W^6)`. Thus replacing real parameters by rational or integral ones does not eliminate compactness used in automorphic, cohomological, or p-adic constructions.

## The square-root number of lifts is structurally balanced

The last error is proportional to `(log b)^4 / m`, before the additional place-count ratio. It is tempting to take `m` much larger. However, `New/OneLift/HeckeValues/TwistedValueHeights.lean:880` absorbs the sharpness scalar cost

    f m b / k + 3 x^34 <= denominatorBudget,
    denominatorBudget = f x b (log b)^3 / (m k).

Already its first term requires `m^2 <= x (log b)^3`. Consequently a polynomial increase `m = x^(1/2+c)` is unavailable in the small-epsilon regime. The choice `m ~ sqrt(x)` is connected to the principal analytic exponent, not just convenient rounding. This also blocks compensating a polynomial-density loss from a much simpler greedy replacement of the large sparse set by taking more lifts.

## Keeping the CM field fixed fails the stated sparsity contract

`Parameters.IsSparse` in `Data/AdmissibleData.lean:58` does not require the three places to be distinct. If `T` is nonempty, `l₀ > 2`, and a prime `ell <= k t` satisfies `ell = 1 mod q₁`, take one place three times and `i=1,j=2`. Both ratios are one, and the sparsity assertion fails. As `k t` tends to infinity, a fixed `q₁` therefore cannot supply the existing contract. One would have to replace the crystalline-loss argument itself by a quantitative averaged defect argument; merely freezing the field does not do so.

## A geometric subsequence is not a free simplification

Taking `x=4^e` makes `m=2^e` exact and removes one rounding argument, but `r` still has to be a power of three. More significantly the current final theorem needs a one-sided prime-remainder bound at every sufficiently large real argument. A bound only along `4^e` does not have a vanishing relative mesh, so the elementary cutoff interpolation used in the source does not fill the gaps at an error tending to zero. The historical sparse-reciprocal-mesh proposal already occupies the general strategy of weakening endpoint sampling. A few lines of rank rounding do not justify replacing it with a new incomplete sampling argument.

## A universal subpower scale adds uniformity obligations

Writing `y=log x`, the two crucial `IsLargeScale` constraints are

    C y <= n log W,       n log(5184 y) <= log W.

Eliminating `n` shows that one needs `(log W)^2 >= C y log(5184 y)`. A natural subpower choice is `W=exp(C' sqrt(y log y))`, with `n` increasing with `x`. This would remove the outer epsilon family only if one also supplies uniform prime-window estimates for an increasing exponent `n+7`, and uniform quantitative far-cutoff estimates of increasing moment order. The current `exists_prime_modEq_one_log_mem` has a fixed exponent; `eventually_exists_primeRemainder_signed_window` has fixed order. Existing prior proposals address those prime-window and signed-moment mechanisms. No shorter uniformly quantified replacement was established here; changing the scales alone is insufficient and is more likely to lengthen the analytic bookkeeping.

## A limited implementation cleanup

The final endpoint uses `IsLargeScale.exists_fixed_places_for_cutoffs`, followed by `IsAdmissibleData.exists_hasFields`. The latter reconstructs the least powers and least multiple, then identifies them by uniqueness, even though the former just chose them. A direct family constructor returning `Data` together with `natX`, `natX₁`, fixed-place-ratio and logarithm bounds could carry the witnesses once and remove the least-choice reconstruction and unused general wrappers. `eventually_exists_data` and `eventually_exists_data_of_isAdmissibleData` have no external proof consumers in this snapshot beyond their own file (documentation mentions them). This is a modest API cleanup, not a new large mathematical shortening, and no global line-saving estimate should count removal of already-unused wrapper theorems as a reduction in the logical proof.
