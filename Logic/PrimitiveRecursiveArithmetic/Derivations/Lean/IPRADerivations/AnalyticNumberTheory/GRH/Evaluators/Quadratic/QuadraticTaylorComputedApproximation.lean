import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticTaylorCoefficientError
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorComputedApproximation

/-!
# The computed quadratic approximant on the original Taylor disk
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticTaylorComputedApproximation

open Polynomial FiniteCauchyApproximation
open QuarticTaylorApproximation (anchor innerRadius terms)
open QuarticTaylorComputedApproximation (coefficientPrecision approximant_error_of_coefficients)
open QuadraticTaylorCoefficientError (computedCoefficient computedCoefficient_error)
open QuadraticCharacterReading (character character_ne_principal)

/-- The shifted polynomial built from the literal quadratic coefficient program. -/
noncomputable def computedApproximant (q J k : ℕ) : Polynomial ℂ :=
  shifted (computedCoefficient q J (coefficientPrecision q J k)) (anchor J : ℂ) (terms q J k)

theorem computedApproximant_degree_le (q J k : ℕ) :
    (computedApproximant q J k).natDegree ≤ terms q J k :=
  shifted_degree_le _ _ _

/-- The literal finite coefficient computation pays the original value
tolerance over the full inner disk at the original degree. -/
theorem computedApproximant_error (q J k : ℕ) (hq : Nat.Prime q) (hq₂ : q ≠ 2) {z : ℂ}
    (hz : ‖z-(anchor J : ℂ)‖ ≤ innerRadius J) :
    letI : NeZero q := ⟨hq.ne_zero⟩
    ‖(computedApproximant q J k).eval z-(character q hq).LFunction z‖ ≤ (1/2 : ℝ)^k := by
  letI : NeZero q := ⟨hq.ne_zero⟩
  exact approximant_error_of_coefficients (character q hq) (character_ne_principal q hq hq₂) J k
    (computedCoefficient q J (coefficientPrecision q J k))
    (fun j => computedCoefficient_error q J _ j hq hq₂) hz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticTaylorComputedApproximation
