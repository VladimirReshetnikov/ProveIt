import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.FiniteCauchyApproximation
import Mathlib.Algebra.Order.Floor.Ring

/-!
# A single rational grid for the finite Taylor coefficients

Rounding the real and imaginary coordinates provides a Gaussian-rational
coefficient list. Its error is measured in the shifted basis actually used
to approximate the function.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianTaylorGrid

open FiniteCauchyApproximation Polynomial
open scoped BigOperators

/-- A Gaussian-rational grid point with a common positive denominator. -/
noncomputable def point (D : ℕ) (u v : ℤ) : ℂ :=
  ⟨(u : ℝ) / D, (v : ℝ) / D⟩

/-- Downward rounding of each coordinate. -/
noncomputable def snap (D : ℕ) (z : ℂ) : ℂ :=
  point D ⌊(D : ℝ)*z.re⌋ ⌊(D : ℝ)*z.im⌋

private theorem abs_snap_component_le (D : ℕ) (hD : 0 < D) (x : ℝ) :
    |(↑⌊(D : ℝ)*x⌋ : ℝ)/(D : ℝ)-x| ≤ 1/D := by
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hlow := Int.floor_le ((D : ℝ)*x)
  have hhigh := Int.lt_floor_add_one ((D : ℝ)*x)
  have h₁ : (↑⌊(D : ℝ)*x⌋ : ℝ)/(D : ℝ) ≤ x := by
    apply (div_le_iff₀ hD').2
    simpa only [mul_comm] using hlow
  have h₂ : x-(↑⌊(D : ℝ)*x⌋ : ℝ)/(D : ℝ) ≤ 1/D := by
    rw [sub_div' hD'.ne', div_le_div_iff_of_pos_right hD']
    linarith [show x * (D : ℝ) = (D : ℝ) * x by ring]
  rw [abs_of_nonpos (sub_nonpos.2 h₁)]
  linarith

theorem norm_snap_sub_le (D : ℕ) (hD : 0 < D) (z : ℂ) :
    ‖snap D z-z‖ ≤ 2/D := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |(↑⌊(D : ℝ)*z.re⌋ : ℝ)/(D : ℝ)-z.re| +
      |(↑⌊(D : ℝ)*z.im⌋ : ℝ)/(D : ℝ)-z.im| ≤ 2/D
  calc
    _ ≤ 1/(D : ℝ)+1/D := add_le_add (abs_snap_component_le D hD z.re)
      (abs_snap_component_le D hD z.im)
    _ = _ := by ring

/-- Uniform value error after rounding every shifted coefficient. -/
theorem shifted_error (co : ℕ → ℂ) (c z : ℂ) (N D : ℕ) (hD : 0 < D)
    {A : ℝ} (hA : 1 ≤ A) (hz : ‖z-c‖ ≤ A) :
    ‖(shifted (snap D ∘ co) c N).eval z-(shifted co c N).eval z‖ ≤ N*(2/D)*A^N := by
  rw [eval_shifted,eval_shifted,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range N, (2/D)*A^N := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← sub_mul,norm_mul,norm_pow]
      exact mul_le_mul (norm_snap_sub_le D hD _) ((pow_le_pow_left₀ (norm_nonneg _) hz _).trans
        (pow_le_pow_right₀ hA (Finset.mem_range.1 hi).le)) (by positivity) (by positivity)
    _ = _ := by simp [mul_assoc]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianTaylorGrid
