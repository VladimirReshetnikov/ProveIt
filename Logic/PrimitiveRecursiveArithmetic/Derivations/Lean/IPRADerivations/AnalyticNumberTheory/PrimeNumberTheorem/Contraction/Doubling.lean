import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Contraction.BlockCases

/-!
# Harmonic lengths of dyadic blocks (`pnt_ipra_constructive_2026-11-14`, `con:block-length`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `contraction.tex`, (con:block-length): the blocks of
the contraction have logarithmic length `H ≥ 512q`. Discretely a block of divisors `D < d ≤ 2^m D` has harmonic length
`S(2^m D) − S(D) ≥ m F/2 − 2^m D` (`F = L!`), the lower companion of `HarmonicLogPow2.S_pow2`
(`S(2^m D) ≤ S(D) + mF`):

* `S_double_lower`: `2S(K) + F + 1 ≤ 2S(2K) + 2K` (`HarmonicUpper.block_lower` and `F = 2K⌊F/2K⌋ + r`, `r < 2K`);
* `S_pow2_lower`: `2S(M) + mF ≤ 2S(M 2^m) + 2M 2^m`, by quantifier-free induction on `m`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.Doubling

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `2S(K) + F + 1 ≤ 2S(2K) + 2K` for `K ≥ 1`: a doubling adds at least `F/2 − K` to the harmonic length. -/
theorem S_double_lower {K : PTm n} (F : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] le (two * S K F + F + one) (two * S (K + K) F + two * K) :=
  HarmonicUpper.double_lower F hK

/-- `2S(M) + mF ≤ 2S(M 2^m) + 2M 2^m` for `M ≥ 1`. -/
theorem S_pow2_lower {M : PTm n} (F m : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] le (two * S M F + m * F) (two * S (M * pw two m) F + two * (M * pw two m)) :=
  Prf.impE (HarmonicUpper.scaled_dyadic_bounds M F m).andE₂ hM

end LeanProofs.IPRA.AnalyticNumberTheory.Doubling

export_ipra AnalyticNumberTheory.Doubling (S_pow2_lower)
