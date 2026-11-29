# Two rejected arithmetic shortcuts

Source review at ProveIt revision `42fef19fc350f962f2764d4f969997453437fe61`.
These are rejected candidates, not recommended simplifications.

## Follow-up: can generic ray-class generators replace Kolyvagin?

The concrete attempted replacement does not meet the quantitative contract. This is not merely an implementation objection.

The public theorem `New.exists_length_shaOdd_le` in `Lib/Cyclotomic/OddSha.lean:645` gives, with `y = N+t+3`, a positive integer

\[
X\leq 2^{4y^{27}} h_E
\]

whose coefficient-ring valuation bounds the length of the odd Tate--Shafarevich modules uniformly in every prime `ell`, every coefficient ring, every twist `e<t`, and every finite coefficient exponent `n`. The proof intentionally splits small and large primes.

For `ell <= y^2`, the generic detecting-set argument passes to `K = Q(mu_M)` with `M=N ell^2`. `classNumber_mul_index_idelesPowAt_le` (line 93) bounds the relevant ray-class size by

\[
2^{M^3+5M^2+M}.
\]

The resulting generator/detector count is bounded by `phi(M)` plus `M^3+5M^2+M`. Substituting `ell<=y^2` makes this polynomial in `y`, and `length_shaOdd_le_of_le_sq` (line 571) packages a safe `y^20` bound.

The Stickelberger annihilator supplies a positive integer `X_e <= 2^{(N+e+3)^6}`; a fixed multiple of `phi(N) X_e^2` kills the module (`nsmul_shaOdd_eq_zero_of_isStickelbergerBound`, line 535). For the remaining primes, this only restricts a potentially nonzero module to primes dividing that integer. Such a prime can still be as large as `2^{y^6}`. Applying the generic detector count at those primes makes the count exponential in `y^6`. Raising the annihilator to that many generators gives an exponential bound for the logarithm of the common length-bound integer, in place of the required polynomial `4y^27`.

The large-prime branch (`length_shaOdd_le_of_sq_lt`, line 593) uses the Kolyvagin component argument to reduce the detector count to a polynomial in `phi(N)` and `v_ell(X_e)+1`. That dependence is what makes the stated uniform bound possible. A rank-one character coefficient does not imply that the corresponding class-group eigenspace or Selmer module is cyclic. A proposed elementary replacement must prove a comparably uniform eigenspace-generator theorem; that would replace substantial content, not remove an unnecessary layer.

The eventual-parameter escape also fails for this particular crude bound. In the reduction, `y` is polynomial in the main parameter `x`, whereas `log b` is of order `x^epsilon` with a small fixed epsilon. The exponential-in-`y^6` generator loss therefore cannot be absorbed by increasing `x`.

**Conclusion:** retaining the annihilator but extending the existing small-prime ray-class generator bound to all primes does not bypass `Lib/Cyclotomic/Kolyvagin`. No replacement theorem with the required polynomial uniformity was established.

## Follow-up: can the Grunwald layer specialize to primes 2, 3 and 5?

The actual consumers do not permit this specialization, even when the eventual automorphic ranks have the form `3^u` or `5*3^u`.

1. `Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean` proves `Attached.isLabelledAt_of_root_pow_eq_one` by prime-factor induction on an exponent `g` (line 425). Its public `Attached.isLabelledAt` uses `g=d.factorial` (lines 502--504), with `d` the degree of the label polynomial. Thus primes up to `d`, not only prime divisors of the ambient rank, occur. The labels are not all irreducible of the full rank, so replacing `d!` by the ambient rank would need an additional false-in-general restriction on factor degrees.
2. `Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` inducts on the finite index `D.index` of a local multiplicative subgroup (line 370), and chooses an arbitrary prime divisor of that index (line 381). Those prime divisors come from local tame character orders and are not controlled by the rank's prime factors.

The general local-character theorem is `New.GaloisRep.exists_isStepOfLocalChar` in `Lib/ClassField/Grunwald.lean:859`. Its contract is stronger than merely producing a CM cyclic extension with one desired local character. It constructs a character `nu` that is trivial at the selected split place `w`, while its conjugation-symmetrization has the prescribed local character there. This distinction is used in the descent machinery. A replacement that only constructs a symmetric character loses part of the contract; for order two, symmetrizing an already symmetric character gives zero.

### A conditional elementary construction, and why it is insufficient

If `mu_p` is already contained in the CM field `E`, one can plausibly construct the required cyclic step directly using local Kummer theory and weak approximation. Prescribe the Kummer class of `b` at `w` to be trivial and at its conjugate to encode the desired local character; prescribe the finitely many places above `p` as required. The symmetrized character corresponds, with the usual complex-conjugation action on `mu_p`, to the radicand

\[
a=b/\bar b.
\]

At a conjugation-fixed finite place, `v(a)=0`; away from residue characteristic `p`, adjoining a `p`th root of this unit is unramified when `mu_p` is present. Control at places above `p` is included in the local prescriptions. This could avoid the stronger auxiliary ramification restriction in the current generic Grunwald theorem for the special input class `mu_p subset E`.

But the actual consumers need arbitrary `p` and do not supply `mu_p subset E`. Adjoining `mu_p` first and descending does not automatically preserve the required absence of ramification at conjugation-fixed places of the original field. A conjugation-fixed place of `E` can split into conjugate places of `E(mu_p)`; `b/bar b` can then have opposite nonzero valuations at those places. For example, with `E=Q(i)`, `p=3`, the prime 7 is inert in `E/Q` but splits in `Q(zeta_3)/Q`, so the fixed place of `E` splits in the compositum. A cyclic cubic extension of the real field can ramify at 7, and its compositum with `E` is CM yet ramified above that fixed place. CM symmetry alone does not impose the required ramification exclusion.

Controlling the support for arbitrary `p` brings back principal ideals, ray classes or a Chebotarev argument of essentially the sort already in `Grunwald.lean`. Moreover, even the conditional Kummer implementation would still need the local-to-global Kummer identification, compatible normalizations of local characters, and the CM/relative-different API; no net source contraction was demonstrated.

**Conclusion:** neither the prime restriction nor the naive adjoining-and-descending Kummer construction supplies a valid substantial replacement. This is a useful boundary for the final proposal: do not claim these layers are disposable on the basis of the visible rank formulas.

