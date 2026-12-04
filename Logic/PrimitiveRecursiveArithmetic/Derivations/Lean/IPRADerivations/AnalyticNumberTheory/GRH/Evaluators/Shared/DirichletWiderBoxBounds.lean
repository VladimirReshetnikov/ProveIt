import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalApproximantDiskBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalApproximantBounds

/-!
# Uniform upper bound for the wider Dirichlet boxes

The same explicit majorant applies to the nonprincipal Dirichlet function
and the pole-regularized principal function.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DirichletWiderBoxBounds

open DirichletCharacter

private theorem mul_le_box_bound (q : ℕ) {B A : ℝ} (hA : A ≤ 256 * B ^ 2) :
    (q : ℝ) * A ≤ 256 * ((q : ℝ) + 1) * B ^ 2 := by
  calc
    _ ≤ (q : ℝ) * (256 * B ^ 2) :=
      mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
    _ ≤ ((q : ℝ) + 1) * (256 * B ^ 2) := by
      gcongr
      linarith
    _ = _ := by ring

/-- The wider-box magnitude bound for the regularized principal function. -/
theorem norm_principal_le (q : ℕ) [NeZero q] {H : ℝ} (hH : 0 ≤ H)
    {z : ℂ} (hre : (1 / 8 : ℝ) ≤ z.re) (hnorm : ‖z‖ ≤ H + 8) :
    ‖LFunctionTrivChar₁ q z‖ ≤ 256 * ((q : ℝ) + 1) * (H + 8) ^ 2 := by
  have h := PrincipalApproximantBounds.norm_principal_positive_half_plane q
    (by norm_num : (0 : ℝ) < 1 / 8) hre hnorm
  refine h.trans (mul_le_box_bound q ?_)
  nlinarith only [hH, sq_nonneg H]

/-- The wider-box magnitude bound for any nonprincipal character. -/
theorem norm_nonprincipal_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {H : ℝ} (hH : 0 ≤ H)
    {z : ℂ} (hre : (1 / 8 : ℝ) ≤ z.re) (hnorm : ‖z‖ ≤ H + 8) :
    ‖χ.LFunction z‖ ≤ 256 * ((q : ℝ) + 1) * (H + 8) ^ 2 := by
  have h := NonprincipalApproximantDiskBounds.norm_on_positive_half_plane χ hχ
    (by norm_num : (0 : ℝ) < 1 / 8) hre hnorm
  refine h.trans (mul_le_box_bound q ?_)
  nlinarith only [hH, sq_nonneg H]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DirichletWiderBoxBounds
