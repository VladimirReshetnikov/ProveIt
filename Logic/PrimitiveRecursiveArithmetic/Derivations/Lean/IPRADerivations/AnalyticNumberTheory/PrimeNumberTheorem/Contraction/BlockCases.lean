import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Contraction.BlockTests
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Contraction.ContractionMain
import IPRADerivations.Foundations.WindowStability

/-!
# The first two cases of the block deficit (`pnt_ipra_constructive_2026-11-14`, `con:deficit`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `contraction.tex`, proof of Lemma `con:deficit`:
"First suppose that `b_i < a/4` for all `0 ≤ i ≤ m/2` … `∫_s^{s+H/2} d(t) dt ≥ (aH/2 − 20)/3`." With a half-block of
harmonic length `S(D₂) − S(D_h) ≥ F H₀` and `16 D A H₀ ≥ 3A² + 384 D²` (`a = A/D`), the deficit `g = AQ ∸ D|P − Q|`
satisfies the uniform bound

  `3 A² F x ≤ 48 D Σ_{block} g + 16 A D F D₂`:

* `S_gap`: `S(b) ≥ S(a) + (b − a)⌊F/b⌋`; `mass_interior`: `(b − a) F⌊x/b⌋ ≤ Σ_{a<d≤b} F⌊x/d⌋ + F b`;
* `block_mono`: the deficit sum over a sub-block is at most the sum over the block;
* `case_A` (no high sample in the half `D_h < d ≤ D₂`, i.e. small `m`): `case_lo_sum` + `block_mean_lower`
  + `mass_lower`; `case_B` (no low sample in `D₁ < d ≤ D_h`): `case_hi_sum` + `block_mean_upper` + `mass_lower`.

The certificates are exact: `16D·(case) + 16D²·(mean) + 16DA·(mass) + 16DAx·(length) + Fx·(H₀)`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.BlockCases

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.SummatoryCompose (hRB)
open LeanProofs.IPRA.AnalyticNumberTheory.BlockSums (biB pzB fzB block_mean_upper block_mean_lower)
open LeanProofs.IPRA.AnalyticNumberTheory.BlockMass (mass_lower)
open LeanProofs.IPRA.AnalyticNumberTheory.BlockDeficit (gzB gz_at term_at TW tw_in tw_cases OnBlock stg Pm Qm Bs'
  case_lo_sum case_hi_sum)
open LeanProofs.IPRA.AnalyticNumberTheory.ContractionMain (fq_le)
open LeanProofs.IPRA.AnalyticNumberTheory.PNTStageStep (pos_of_one_le)
open LeanProofs.IPRA.Analysis.Products (fact)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `S(b) ≥ S(a) + (b − a)⌊F/b⌋` for `a ≤ b`. -/
theorem S_gap {a b : PTm n} (F : PTm n) (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (monus b a * quo F b + S a F) (S b F) :=
  HarmonicUpper.block_lower F hab

/-- `(b − a) F⌊x/b⌋ ≤ Σ_{a<d≤b} F⌊x/d⌋ + F b` for `1 ≤ b ≤ min(x, L)`. -/
theorem mass_interior {x a b K L w : PTm n} (hab : Γ ⊢[PRAAx] le a b) (hbx : Γ ⊢[PRAAx] le b x)
    (hbL : Γ ⊢[PRAAx] le b L) (hb1 : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (monus b a * (fact L * quo x b))
      (ap2 (sumF (hRB fzB biB)) (succ x) (pairT x (BlockSums.Y a b w (pairT K (fact L)))) + fact L * b) := by
  have ms := mass_lower (w := w) (K := K) hab hbx hbL
  have sg := S_gap (fact L) hab
  have fq := le_scale (monus b a) (fq_le (x := x) (pos_of_one_le hb1) hbL)
  have sgx := le_scale x sg
  ipra_le sl fq + sl sgx + sl ms

/-- The deficit sum over a sub-block is at most the sum over the block. -/
theorem block_mono {x D₁ D₂ E₁ E₂ A Ds K L : PTm n} (h1 : Γ ⊢[PRAAx] le D₁ E₁) (h2 : Γ ⊢[PRAAx] le E₂ D₂)
    (hE : Γ ⊢[PRAAx] le E₁ E₂) :
    Γ ⊢[PRAAx] le (Bs' gzB x E₁ E₂ A Ds K L) (Bs' gzB x D₁ D₂ A Ds K L) := by
  refine sum_le_params _ _ _ _ _ (.allI (.impI ?_))
  simp only [shift_pairT, shift_fact']
  refine le_congr (term_at _ _ _ _ _ _ _).eqSymm (term_at _ _ _ _ _ _ _).eqSymm ?_
  refine le_congr (congrMul (.eqRefl _) (gz_at _ _ _ _ _ _ _)).eqSymm
    (congrMul (.eqRefl _) (gz_at _ _ _ _ _ _ _)).eqSymm ?_
  refine le_mul_mono ?_ (le_refl _)
  refine tw_cases (d := var 0) (Order.shift_le hE).wk _ (Common.le_of_eq_zero Prf.hyp0) ?_
  let Δ := (TW E₁ E₂ ≐ one) :: le (var 0) (Syn.shift E₂) :: lt (Syn.shift E₁) (var 0) ::
    BlockDeficit.Ctx x Γ
  have lower : Δ ⊢[PRAAx] lt (Syn.shift E₁) (var 0) := Prf.hyp1.wk
  have upper : Δ ⊢[PRAAx] le (var 0) (Syn.shift E₂) := Prf.hyp1
  have inside := tw_in (lt_of_le_of_lt (Order.shift_le h1).wk.wk.wk.wk lower)
    (le_trans upper (Order.shift_le h2).wk.wk.wk.wk)
  exact le_congr Prf.hyp0.eqSymm inside.eqSymm (le_refl one)

private theorem half_bound {x D₁ D₂ A Ds K L H0 U V : PTm n}
    (deficit : Γ ⊢[PRAAx] le (A * Bs' fzB x D₁ D₂ A Ds K L + Ds * U)
      (num 3 * Bs' gzB x D₁ D₂ A Ds K L + Ds * V))
    (mean : Γ ⊢[PRAAx] le V (U + num 24 * (fact L * x)))
    (h12 : Γ ⊢[PRAAx] le D₁ D₂) (h2x : Γ ⊢[PRAAx] le D₂ x) (h2L : Γ ⊢[PRAAx] le D₂ L)
    (hS : Γ ⊢[PRAAx] le (S D₁ (fact L) + fact L * H0) (S D₂ (fact L)))
    (hH0 : Γ ⊢[PRAAx] le (num 3 * (A * A) + num 384 * (Ds * Ds)) (num 16 * (Ds * (A * H0)))) :
    Γ ⊢[PRAAx] le (num 3 * (A * (A * (fact L * x))))
      (num 48 * (Ds * Bs' gzB x D₁ D₂ A Ds K L) + num 16 * (A * (Ds * (fact L * D₂)))) := by
  have mass := mass_lower (w := pairT A Ds) (K := K) h12 h2x h2L
  ipra_le 16 * 𝔞 Ds * sl deficit + 16 * 𝔞 Ds * 𝔞 Ds * sl mean + 16 * 𝔞 Ds * 𝔞 A * sl mass +
    16 * 𝔞 Ds * 𝔞 A * 𝔞 x * sl hS + 𝔞 (fact L) * 𝔞 x * sl hH0

section Halves

variable {x D₁ Dh D₂ A Ds K L H0 : PTm n}

/-- Case A: no high sample on `D_h < d ≤ D₂`. -/
theorem case_A (h1 : Γ ⊢[PRAAx] le one Dh) (hh2 : Γ ⊢[PRAAx] le Dh D₂) (h2x : Γ ⊢[PRAAx] le D₂ x)
    (h2L : Γ ⊢[PRAAx] le D₂ L) (hK1 : Γ ⊢[PRAAx] le one K)
    (hPK : Γ ⊢[PRAAx] le (quo x Dh) K) (hPK' : Γ ⊢[PRAAx] le (quo x D₂) K)
    (hNN : Γ ⊢[PRAAx] le (K * pw (quo x Dh) (quo x Dh)) L) (hNN' : Γ ⊢[PRAAx] le (K * pw (quo x D₂) (quo x D₂)) L)
    (hKx : Γ ⊢[PRAAx] le (K * x) L) (hP : Γ ⊢[PRAAx] le (K * pw two (two * (two * x))) L)
    (hS : Γ ⊢[PRAAx] le (S Dh (fact L) + fact L * H0) (S D₂ (fact L)))
    (hH0 : Γ ⊢[PRAAx] le (num 3 * (A * A) + num 384 * (Ds * Ds)) (num 16 * (Ds * (A * H0))))
    (hb : Γ ⊢[PRAAx] OnBlock x Dh D₂ (stg x A Ds K L ⋏
      le (two * (Syn.shift Ds * monus (Pm x K L) (Qm x L))) (Syn.shift A * Qm x L))) :
    Γ ⊢[PRAAx] le (num 3 * (A * (A * (fact L * x))))
      (num 48 * (Ds * Bs' gzB x Dh D₂ A Ds K L) + num 16 * (A * (Ds * (fact L * D₂)))) :=
  half_bound (case_lo_sum hh2 hb)
    (block_mean_lower (w := pairT A Ds) h1 hh2 h2x hK1 hPK hPK' hNN hNN' hKx hP) hh2 h2x h2L hS hH0

/-- Case B: no low sample on `D₁ < d ≤ D_h`. -/
theorem case_B (h1 : Γ ⊢[PRAAx] le one D₁) (h1h : Γ ⊢[PRAAx] le D₁ Dh) (hhx : Γ ⊢[PRAAx] le Dh x)
    (hhL : Γ ⊢[PRAAx] le Dh L) (hK1 : Γ ⊢[PRAAx] le one K)
    (hPK : Γ ⊢[PRAAx] le (quo x D₁) K) (hPK' : Γ ⊢[PRAAx] le (quo x Dh) K)
    (hNN : Γ ⊢[PRAAx] le (K * pw (quo x D₁) (quo x D₁)) L) (hNN' : Γ ⊢[PRAAx] le (K * pw (quo x Dh) (quo x Dh)) L)
    (hKx : Γ ⊢[PRAAx] le (K * x) L) (hP : Γ ⊢[PRAAx] le (K * pw two (two * (two * x))) L)
    (hS : Γ ⊢[PRAAx] le (S D₁ (fact L) + fact L * H0) (S Dh (fact L)))
    (hH0 : Γ ⊢[PRAAx] le (num 3 * (A * A) + num 384 * (Ds * Ds)) (num 16 * (Ds * (A * H0))))
    (hb : Γ ⊢[PRAAx] OnBlock x D₁ Dh (stg x A Ds K L ⋏
      le (two * (Syn.shift Ds * monus (Qm x L) (Pm x K L))) (Syn.shift A * Qm x L))) :
    Γ ⊢[PRAAx] le (num 3 * (A * (A * (fact L * x))))
      (num 48 * (Ds * Bs' gzB x D₁ Dh A Ds K L) + num 16 * (A * (Ds * (fact L * Dh)))) :=
  half_bound (case_hi_sum h1h hb)
    (block_mean_upper (w := pairT A Ds) h1 h1h hhx hK1 hPK hPK' hNN hNN' hKx hP) h1h hhx hhL hS hH0

end Halves

end LeanProofs.IPRA.AnalyticNumberTheory.BlockCases
