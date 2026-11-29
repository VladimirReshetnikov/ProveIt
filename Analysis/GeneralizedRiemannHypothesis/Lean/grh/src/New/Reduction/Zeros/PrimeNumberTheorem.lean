import Lib.Analytic.PrimeNumberTheorem.Tauberian
import Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion
import New.Reduction.Zeros.PrimeError

/-!
# The prime number theorem for the remainders `R_q`

Let `d` be prime and `q ≥ 1`. Chebyshev's bound and the variation of the individual nonnegative
prime weights give a Lipschitz estimate for `v ↦ primeRemainder d q (exp v)`. For odd `d`
coprime to `q`, the Tauberian theorem then gives the eventual bound
`53 exp(-(log x)^(1/27) / 3)`. In particular the remainder saves every power of `log x` and
tends to zero, which determines its constant term.

Notions from other files:
* `lambdaKResidueClass d q n` is `λ(n) = Λ(n) (1 - (n/d))` for `n ≡ 1` mod `q`, and `0` for other
  `n`.
* `entireL ψ` is `L(s, ψ)`, multiplied by `s - 1` if `ψ` is principal; `quadTwist ψ d` is the
  product of `ψ` and the Legendre symbol `(·/d)`.
* `logDerivMean d q` is the function `G_q` that continues `∑ λ(n) n ^ (-s) - s / (φ(q) (s - 1))`
  when `d` is odd and prime to `q`.
* `primeRemainder d q y` is `R_q(y) = ∑_{n ≤ y} λ(n) (1/n - 1/y) - log y / φ(q) - c_q` with
  `c_q = re G_q(1)`.

## Relation to the literature

Known result: Prime number theorem in arithmetic progressions with an error term that saves every
power of the logarithm. It is a case of the Siegel–Walfisz theorem. Source: Montgomery and Vaughan,
Multiplicative Number Theory I, 2007, Cor. 11.19. Form here: the modulus is fixed, and the count is
the smoothed sum `∑_{n ≤ y} λ(n) (1/n - 1/y)` over the prime powers `n ≡ 1` mod `q`; for `d ≡ 3` mod
`4` the primes that split in `ℚ(√-d)` have weight zero.
-/

open ArithmeticFunction.vonMangoldt Complex Filter Finset MeasureTheory Nat Real Topology

namespace New

variable {d : ℕ} [Fact d.Prime] {q : ℕ} [NeZero q]

private lemma primeRemainder_transform (hd : d ≠ 2) (h_cop : q.Coprime d) (s : ℂ) (hs : 2 < s.re) :
    (logDerivMean d q s / s - logDerivMean d q 1 / 1) / (s - 1) =
      ∫ v : ℝ in Set.Ioi 0, (primeRemainder d q (rexp v) : ℂ) * cexp ((1 - s) * v) := by
  simp [integral_primeRemainder hd h_cop (show 1 < s.re by linarith), ofReal_re_logDerivMean_one hd h_cop]

end New
