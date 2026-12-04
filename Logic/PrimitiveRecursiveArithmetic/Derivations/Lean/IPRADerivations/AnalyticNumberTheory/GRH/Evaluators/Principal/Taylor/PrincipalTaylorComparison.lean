import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorApproximation
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalSplitLogDerivative

/-!
# Report comparisons for the concrete principal Taylor polynomial

One rounded finite polynomial supplies the original left disk inputs
and, given the finite vertex checks, the right box comparison.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorComparison

open DirichletCharacter Metric Polynomial
open QuarticTaylorApproximation (left_disk_mem_inner_disk)
open PrincipalTaylorApproximation (approximant approximant_error)
open PrincipalApproximantBounds (derivativeCap principal_approximant_disk_inputs)
open PrincipalRightBoxGrid (GridCertified)
open PrincipalSplitLogDerivative (log_derivative_error_of_certified_box)
open ComplexQuarticBoxCover (InBox)

/-- The original left disk sphere and center use the literal finite Taylor polynomial. -/
theorem left_disk_inputs (q J k j : ℕ) [NeZero q] (hk : 3 ≤ k) (hj : j ≤ J)
    {c : ℂ} (hc : c.re = 2) (hci : |c.im| ≤ (j : ℝ)+1/2) :
    (∀ z ∈ sphere c (63/32), ‖(approximant q J k).eval z‖ ≤ 200*(q : ℝ)*(j+8)^2) ∧
      (1/8 : ℝ) ≤ ‖(approximant q J k).eval c‖ := by
  have hJ : (j : ℝ) ≤ J := by exact_mod_cast hj
  have hcJ : |c.im| ≤ (J : ℝ)+1/2 := hci.trans (by linarith only [hJ])
  refine principal_approximant_disk_inputs q j (approximant q J k) c hc hci ?_
  intro z hz
  exact (approximant_error q J k (left_disk_mem_inner_disk J hc hcJ hz)).trans
    ((pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hk).trans_eq (by norm_num))

/-- The same concrete polynomial pays for the logarithmic derivative throughout the certified right box. -/
theorem right_box_comparison (q J k L H D : ℕ) [NeZero q] (hL : 0 < L) (hD : 0 < D)
    (hHJ : H ≤ J+8) (hc : GridCertified q L H D)
    (hk : (1/2 : ℝ)^k ≤ 1/(4*(D : ℝ))) {z : ℂ} (hz : InBox L H z) :
    1/(4*(D : ℝ)) ≤ ‖(approximant q J k).eval z‖ ∧
      ‖(approximant q J k).derivative.eval z/(approximant q J k).eval z-
        deriv (LFunctionTrivChar₁ q) z/LFunctionTrivChar₁ q z‖ ≤
        (1024*(D : ℝ)+8*(D : ℝ)^2*(derivativeCap q J : ℝ))*(1/2 : ℝ)^k :=
  log_derivative_error_of_certified_box q J L H D hL hD hHJ hc (approximant q J k) hk
    (fun _ hz' => approximant_error q J k hz') hz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorComparison
