import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Tactic.Ring

/-!
# The algebraic and order kernels of a direct Schur bound

This file proves two abstract facts used in the proposed scalar-convolution
replacement. It does not formalize Haar integration, Fubini, or the repository
adapter. Those analytic steps have explicit hypotheses in the accompanying paper.
-/

namespace DirectSchur

open scoped ComplexConjugate ENNReal InnerProductSpace

/-- Cancellation remains valid for an infinite right-hand coefficient. In
particular this respects the convention `0 * ∞ = 0`. -/
theorem finite_square_cancel {t a b : ℝ≥0∞} (ht : t ≠ ∞)
    (h : t ^ 2 ≤ a * b * t) : t ≤ a * b := by
  by_cases hz : t = 0
  · simp [hz]
  · exact (ENNReal.mul_le_mul_iff_right hz ht).1 (by simpa [pow_two, mul_comm] using h)

/-- An adjoint pair satisfying `A B A = c A` has the exact Schur norm bound.

No completeness, bounded-operator construction, orbit span, closure, or division
by `c` is required. The theorem includes `c = 0` and `A u = 0`. -/
theorem norm_sq_le_of_adjoint_cubic
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A : E →ₗ[ℂ] F) (B : F →ₗ[ℂ] E) {c : ℝ} (hc : 0 ≤ c)
    (hadj : ∀ u : E, ∀ v : F, ⟪A u, v⟫_ℂ = ⟪u, B v⟫_ℂ)
    (hcubic : ∀ u : E, A (B (A u)) = (c : ℂ) • A u) (u : E) :
    ‖A u‖ ^ 2 ≤ c * ‖u‖ ^ 2 := by
  have hnorm : ‖B (A u)‖ ^ 2 = c * ‖A u‖ ^ 2 := by
    have h := hadj (B (A u)) (A u)
    rw [hcubic u, inner_smul_left, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K] at h
    have hreal := congrArg Complex.re h
    simpa [← Complex.ofReal_pow] using hreal.symm
  have hcs : ‖A u‖ ^ 2 ≤ ‖u‖ * ‖B (A u)‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) u (B (A u))
    rw [← hadj u (A u), inner_self_eq_norm_sq_to_K] at h
    simpa using h
  have hsquare : (‖A u‖ ^ 2) ^ 2 ≤ (c * ‖u‖ ^ 2) * ‖A u‖ ^ 2 := by
    calc
      _ ≤ (‖u‖ * ‖B (A u)‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs 2
      _ = (c * ‖u‖ ^ 2) * ‖A u‖ ^ 2 := by rw [mul_pow, hnorm]; ring
  by_cases hz : ‖A u‖ ^ 2 = 0
  · rw [hz]
    exact mul_nonneg hc (sq_nonneg _)
  · have hpos : 0 < ‖A u‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz)
    exact (mul_le_mul_iff_right₀ hpos).1 (by simpa [pow_two, mul_comm] using hsquare)

#print axioms finite_square_cancel
#print axioms norm_sq_le_of_adjoint_cubic

end DirectSchur
