import New.Determinant.Chain.LiftNormalizationPhase

/-!
# Comparing the units in the original Chowla–Selberg normalization

The defining equalities determine all marked absolute values of the
unit, hence comparing two choices gives an admissible column phase.
-/

noncomputable section

namespace New

open Real CMLattice

namespace Parameters

variable (P : Parameters)

/-- A comparison unit with the same original Chowla–Selberg formula
has the same absolute values at every complex automorphism. -/
theorem norm_chowlaSelbergUnit_eq (c : ℂ)
    (hc : ∀ σ : Gal(ℂ/P.K),
      (P.cmCurve.galConjugate σ).area * ‖σ c‖ ^ 2 =
        π * rexp (chowlaSelbergConst P.d) * (2 * π / √P.d))
    (σ : ℂ ≃+* ℂ) : ‖σ P.chowlaSelbergUnit‖ = ‖σ c‖ := by
  obtain ⟨τ, hτ⟩ := P.exists_algEquiv_norm_eq σ
  rw [hτ, hτ]
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  exact mul_left_cancel₀ (area_pos (P.cmCurve.galConjugate τ).periodPair).ne'
    ((P.area_mul_norm_chowlaSelbergUnit_sq τ).trans (hc τ).symm)

/-- The ratio involved in replacing the actual period unit has norm one
at every complex embedding. -/
theorem norm_chowlaSelbergUnit_div_eq_one (c : ℂ) (hc0 : c ≠ 0)
    (hc : ∀ σ : Gal(ℂ/P.K),
      (P.cmCurve.galConjugate σ).area * ‖σ c‖ ^ 2 =
        π * rexp (chowlaSelbergConst P.d) * (2 * π / √P.d))
    (σ : ℂ ≃+* ℂ) : ‖σ (P.chowlaSelbergUnit / c)‖ = 1 := by
  rw [map_div₀, norm_div, P.norm_chowlaSelbergUnit_eq c hc σ,
    div_self (norm_ne_zero_iff.2 ((map_ne_zero σ).2 hc0))]

/-- The same ratio has norm one at every marked finite place whenever
the comparison scalar satisfies the defining local unit condition. -/
theorem norm_iota_chowlaSelbergUnit_div_eq_one (c : ℂ) (ι : PrimePadicIso)
    (hc : ‖ι.iso c‖ = 1) : ‖ι.iso (P.chowlaSelbergUnit / c)‖ = 1 := by
  let : Fact (Nat.Prime ι.prime) := ⟨ι.prime.prop⟩
  let : PadicPlace ι.prime := ι.place
  have hu := P.norm_iota_chowlaSelbergUnit ι.prime
  change ‖ι.place.ιₚ P.chowlaSelbergUnit‖ = 1 at hu
  rw [ι.norm_place] at hu
  rw [map_div₀, norm_div, hu, hc, div_one]

/-- Replacing only the Chowla–Selberg unit in the literal jet scale
acts by the ratio of the chosen and the comparison units. -/
theorem jetScale_replace_chowlaSelbergUnit (s : ℕ) (c : ℂ) :
    (P.vacuumRoot s / c) * P.areaScale / P.cmPeriod =
      (P.chowlaSelbergUnit / c) * P.jetScale s := by
  have hne : P.chowlaSelbergUnit ≠ 0 := fun h0 => by
    simpa [h0, pi_ne_zero, NeZero.ne] using P.area_mul_norm_chowlaSelbergUnit_sq 1
  unfold jetScale periodFactor
  rw [div_mul_div_comm, ← mul_assoc, mul_div_cancel₀ _ hne]
  ring

end Parameters

end New

end
