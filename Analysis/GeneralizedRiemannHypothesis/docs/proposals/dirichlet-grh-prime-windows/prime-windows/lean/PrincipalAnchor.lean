import CharacterAnchor
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-! Real Euler anchor. The comparison with the zeta series follows
`New.norm_LSeries_char_le` in the GRH source, specialized at a real rate.
The final theorem has no hypothesis on the principal-character value. -/

open Complex DirichletCharacter Metric

namespace TowerAnchor

theorem norm_LFunction_real_anchor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {η : ℝ} (hη : 0 < η) : ‖χ.LFunction (1 + η)‖ ≤ 1 + η⁻¹ := by
  let t : ℝ := 1 + η
  have ht : 1 < t := by dsimp [t]; linarith
  have hs : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ t) := Real.summable_one_div_nat_rpow.mpr ht
  have hterm (n : ℕ) : ‖LSeries.term (χ ·) (1 + (η : ℂ)) n‖ ≤ 1 / (n : ℝ)^t := by
    rw [LSeries.norm_term_eq]
    split_ifs
    · positivity
    · simpa [t] using div_le_div_of_nonneg_right (χ.norm_le_one n) (Real.rpow_nonneg n.cast_nonneg t)
  have hζ := ZetaAsymptotics.zeta_limit_aux1 ht
  have hpos : 0 ≤ t * ZetaAsymptotics.termTSum t := mul_nonneg (zero_lt_one.trans ht).le
    (tsum_nonneg fun n ↦ ZetaAsymptotics.term_nonneg _ _)
  rw [χ.LFunction_eq_LSeries (by simpa [t] using ht)]
  calc ‖LSeries (χ ·) (1 + η)‖ ≤ ∑' n : ℕ, 1 / (n : ℝ)^t := tsum_of_norm_bounded hs.hasSum hterm
    _ = ∑' n : ℕ, 1 / (n + 1 : ℝ)^t := by
      rw [hs.tsum_eq_zero_add]; simp [Real.zero_rpow (zero_lt_one.trans ht).ne']
    _ ≤ 1 + 1 / (t - 1) := by linarith
    _ = 1 + η⁻¹ := by simp [t, one_div]

theorem character_disk_of_square {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {X B D : ℝ} (hX : 1 ≤ X) (hD : 0 ≤ D)
    (square : ‖(χ^2).LFunction (1 + (X⁻¹ : ℝ))‖ ≤ B)
    (derivative_disk : ∀ z ∈ closedBall (1 : ℂ) X⁻¹, ‖deriv χ.LFunction z‖ ≤ D)
    (budget : 648 * B * D^4 < X) {s : ℂ} (hs : ‖s - 1‖ ≤ X⁻¹) :
    χ.LFunction s ≠ 0 ∧ ‖logDeriv χ.LFunction s‖ < X := by
  have hX' := zero_lt_one.trans_le hX
  have hp := norm_LFunction_real_anchor (1 : DirichletCharacter ℂ q) (inv_pos.mpr hX')
  rw [inv_inv] at hp
  exact character_disk_bound χ hχ hX' ((norm_nonneg _).trans square) hD
    (hp.trans (by linarith)) square derivative_disk budget hs

#print axioms norm_LFunction_real_anchor
#print axioms character_disk_of_square
end TowerAnchor
