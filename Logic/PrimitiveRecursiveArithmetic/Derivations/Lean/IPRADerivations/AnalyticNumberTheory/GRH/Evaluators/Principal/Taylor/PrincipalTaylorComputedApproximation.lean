import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCoefficientError
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalSplitLogDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorComputedApproximation

/-!
# The literal computed principal Taylor polynomial

All coefficients are the ordinary readings of the scheduled principal
program. One explicit degree and one coefficient precision buy the
original disk error and the certified right-box comparison.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorComputedApproximation

open DirichletCharacter Metric Polynomial FiniteCauchyApproximation
open QuarticTaylorApproximation (anchor innerRadius outerRadius terms)
open QuarticTaylorComputedApproximation (coefficientPrecision approximant_error_of_entire_coefficients)
open PrincipalTaylorCoefficientError (computedCoefficient computedCoefficient_error)
open PrincipalApproximantBounds (norm_principal_outer_disk derivativeCap)
open PrincipalRightBoxGrid (GridCertified)
open ComplexQuarticBoxCover (InBox)

/-- The shifted polynomial read from the actual primitive-recursive program. -/
noncomputable def computedApproximant (q J k : ℕ) : Polynomial ℂ :=
  shifted (computedCoefficient q J (coefficientPrecision q J k)) (anchor J : ℂ) (terms q J k)

theorem computedApproximant_degree_le (q J k : ℕ) :
    (computedApproximant q J k).natDegree ≤ terms q J k := shifted_degree_le _ _ _

theorem computedApproximant_error (q J k : ℕ) [NeZero q] {z : ℂ}
    (hz : ‖z-(anchor J : ℂ)‖ ≤ innerRadius J) :
    ‖(computedApproximant q J k).eval z-LFunctionTrivChar₁ q z‖ ≤ (1/2 : ℝ)^k :=
  approximant_error_of_entire_coefficients q J k (differentiable_LFunctionTrivChar₁ q)
    (fun _ hw => norm_principal_outer_disk q J (mem_closedBall.2 (mem_sphere.1 hw).le))
    (computedCoefficient q J (coefficientPrecision q J k))
    (fun j => computedCoefficient_error q J (coefficientPrecision q J k) j) hz

/-- The certified comparison holds for the polynomial read from the compiled program. -/
theorem computedApproximant_right_box (q J k L H D : ℕ) [NeZero q] (hL : 0 < L) (hD : 0 < D)
    (hHJ : H ≤ J+8) (hc : GridCertified q L H D)
    (hk : (1/2 : ℝ)^k ≤ 1/(4*(D : ℝ))) {z : ℂ} (hz : InBox L H z) :
    1/(4*(D : ℝ)) ≤ ‖(computedApproximant q J k).eval z‖ ∧
      ‖(computedApproximant q J k).derivative.eval z/(computedApproximant q J k).eval z-
        deriv (LFunctionTrivChar₁ q) z/LFunctionTrivChar₁ q z‖ ≤
        (1024*(D : ℝ)+8*(D : ℝ)^2*(derivativeCap q J : ℝ))*(1/2 : ℝ)^k :=
  PrincipalSplitLogDerivative.log_derivative_error_of_certified_box q J L H D hL hD hHJ hc
    (computedApproximant q J k) hk (fun _ hz' => computedApproximant_error q J k hz') hz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorComputedApproximation
