import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightRawTaylorDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightStridedEulerComparison

/-! Connect the actual scheduled derivative and Euler product through the same refined raw quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightScheduledEulerComparison

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_common_factor)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRootSchedule (binaryLength)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RawCharacterPrunedSampling (inputPrecision shortCutoff stridedComparisonCost)
open RetainedEulerCutoffClock (cutoffClock)
open RetainedEulerRectangularComparison (originalProduct)
open RetainedEulerSummedConvolution (rowBudget)
open RetainedFullReportEvaluatorAgreement (comparisonCost)
open RetainedPrimePowerEulerLine (source)
open RetainedRightRawTaylorDerivative (raw_refined_against_scheduled_derivative)
open RetainedRightShortCutoffAlignment (shortSide)
open RetainedRightStridedEulerComparison (raw_strided_against_euler_product)
open RetainedTaylorDegreeBudget (magnitude outerNumerator)
open RetainedTaylorEvaluationName (clock)
open RetainedTaylorHornerRefinement (tableAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original scheduled derivative at the fixed right vertex and the
negative literal finite Euler product on the refined mesh compare through
the same two original raw name samples. -/
theorem scheduled_derivative_against_euler_product (u t q o J c p S H j m : PTm n)
    (src : Γ ⊢[PRAAx] source q o c p (S*m))
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hS : Γ ⊢[PRAAx] le one S) (hm : Γ ⊢[PRAAx] le one m)
    (hj : Γ ⊢[PRAAx] lt j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hut : Γ ⊢[PRAAx] le u t) (hStart : Γ ⊢[PRAAx] le H (shortCutoff q (num 16*t)))
    (hp : Γ ⊢[PRAAx] le (inputPrecision u (shortCutoff q (num 16*t))) p)
    (hBD : Γ ⊢[PRAAx] le (binaryLength (shortCutoff q (num 16*t))) (S*m)) :
    let T := S*m
    let i := j*m
    let k := clock u
    let R := outerNumerator J
    let F := tableAt q o J k (coefficientPrecisionFor q J k)
    let M := shortCutoff q (num 16*t)
    let X := succ (pred M)
    let K := cutoffClock X (inputPrecision u M) p i (T*H) T
    let Y := shortSide t
    let B := binaryLength X
    let U := unit p
    let E := T*U
    let W := num 256*Y*(U*U)
    let phaseCost := num 32*(B*B)*U+(num 32*T+num 4*(B+num 6))*T
    let convolutionCost := num 867*B*(U*U)+(X*rowBudget X B p p)*(num 256*Y)
    let taylorCost := (two*T*comparisonCost q J H)*T+(magnitude q J*R*R*R)*unit u
    let rawCost := (two*T*stridedComparisonCost q H (num 16))*(E*W)+(phaseCost*W+convolutionCost*E)*unit u
    Γ ⊢[PRAAx] distanceBounded
      (GaussianRationalHornerDerivative.evaluate F (centeredVertex J S H (two*S) j))
      (qnegative (originalProduct q o c p K p i (T*H) T X))
      (taylorCost*(E*W)+rawCost*T) (T*(E*W)*unit u) := by
  intro T i k R F M X K Y B U E W phaseCost convolutionCost taylorCost rawCost
  have hT : Γ ⊢[PRAAx] le one T := positive_product S m hS hm
  have hi : Γ ⊢[PRAAx] lt i (two*(T*H)) :=
    lt_congr (.eqRefl _) (by dsimp only [T]; ipra_ring) (Order.mul_lt_mul_right hm hj)
  have hu := unit_positive (Γ := Γ) u
  have hU := unit_positive (Γ := Γ) p
  have hY := unit_positive (Γ := Γ) (num 16*t)
  have hEW : Γ ⊢[PRAAx] le one (E*W) :=
    positive_product _ _ (positive_product _ _ hT hU)
      (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 255)) hY) (positive_product _ _ hU hU))
  have taylor := raw_refined_against_scheduled_derivative u q o J S H j m
    src.andE₁ src.andE₂.andE₁ hS hm hj hH
  have euler := raw_strided_against_euler_product u t q o c p T H i src hc hi hut hStart hp hBD
  have first := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm (unit u) T)
    (distance_symmetric _ _ taylorCost (unit u*T) (positive_product _ _ hu hT) taylor)
  have second := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm (unit u) (E*W)) euler
  exact distance_triangle_common_factor _ _ _ taylorCost T rawCost (E*W) (unit u) hT hEW hu first second

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightScheduledEulerComparison
