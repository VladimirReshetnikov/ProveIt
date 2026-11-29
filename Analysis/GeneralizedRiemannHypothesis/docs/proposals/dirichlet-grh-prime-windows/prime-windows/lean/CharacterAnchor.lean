import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A single real Euler-product value controls an entire disk about one.
The constants B and D bound the square-character value and the first
derivative, respectively. χ itself may be imprimitive. -/

open DirichletCharacter Metric

namespace TowerAnchor

theorem character_disk_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {X B D : ℝ} (hX : 0 < X) (_hB : 0 ≤ B) (hD : 0 ≤ D)
    (principal : ‖LFunctionTrivChar q (1 + (X⁻¹ : ℝ))‖ ≤ 2 * X)
    (square : ‖(χ^2).LFunction (1 + (X⁻¹ : ℝ))‖ ≤ B)
    (derivative_disk : ∀ z ∈ closedBall (1 : ℂ) X⁻¹, ‖deriv χ.LFunction z‖ ≤ D)
    (budget : 648 * B * D^4 < X) {s : ℂ} (hs : ‖s - 1‖ ≤ X⁻¹) :
    χ.LFunction s ≠ 0 ∧ ‖logDeriv χ.LFunction s‖ < X := by
  let a : ℂ := 1 + (X⁻¹ : ℝ)
  have ha : ‖a - 1‖ = X⁻¹ := by simp [a, Complex.norm_real, abs_of_pos hX]
  have hs' := mem_closedBall_iff_norm.mpr hs
  have variation := (convex_closedBall (1 : ℂ) X⁻¹).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ differentiable_LFunction hχ z) derivative_disk hs' (mem_closedBall_iff_norm.mpr ha.le)
  have hdist : ‖a - s‖ ≤ 2 * X⁻¹ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub a (1 : ℂ) s, norm_sub_rev (1 : ℂ) s]
  have euler : 1 ≤ ‖LFunctionTrivChar q a‖^3 * ‖χ.LFunction a‖^4 * ‖(χ^2).LFunction a‖ := by
    simpa [a, norm_mul, norm_pow] using χ.norm_LFunction_product_ge_one (inv_pos.mpr hX) 0
  have gap : D / X < ‖χ.LFunction s‖ := by
    by_contra! small
    have bound : ‖χ.LFunction a‖ ≤ 3 * (D / X) := by
      rw [div_eq_mul_inv] at small ⊢
      linarith [norm_sub_norm_le (χ.LFunction a) (χ.LFunction s), mul_le_mul_of_nonneg_left hdist hD]
    have impossible : 1 ≤ 648 * B * D^4 / X := calc
      _ ≤ (2 * X)^3 * (3 * (D / X))^4 * B := euler.trans (by gcongr)
      _ = _ := by field_simp; ring
    linarith [(le_div_iff₀ hX).mp impossible]
  have hs_pos := lt_of_le_of_lt (div_nonneg hD hX.le) gap
  refine ⟨norm_pos_iff.mp hs_pos, ?_⟩
  rw [logDeriv_apply, norm_div, div_lt_iff₀ hs_pos]
  simpa [mul_comm] using (derivative_disk s hs').trans_lt ((div_lt_iff₀ hX).mp gap)

#print axioms character_disk_bound
end TowerAnchor
