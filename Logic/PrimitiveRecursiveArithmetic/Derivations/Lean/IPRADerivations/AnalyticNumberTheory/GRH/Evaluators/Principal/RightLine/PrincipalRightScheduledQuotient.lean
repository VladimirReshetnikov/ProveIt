import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightContourRootSum
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorSplitQuotientError
import IPRADerivations.Analysis.Names.Order.GaussianFastValueCut

/-! # The prescribed principal quotient on the original right strip -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightScheduledQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage splitBuffer)
open CountedDiskPrincipalSplitCenter (report_split_success)
open GaussianCoefficientNameBounds (bounded_radius_mono_one unit unit_positive)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalQuotientPerturbation (quotient_distance)
open GaussianTaylorSplitCore (returnedPolynomial returned_status)
open GaussianTaylorSplitLogDerivative (logDerivative)
open GaussianTaylorSplitValueError (error_denominator_positive)
open PrincipalPoleContourGuards (pole)
open PrincipalRightContourRootSum (principalRow)
open PrincipalRightStripSplitMargin (strip_evaluator_data)
open PrincipalTaylorSplit (source source_length status)
open PrincipalTaylorSplitValueError (scheduled_error split_budget)
open QuadraticRightBoxGrid (centeredVertex)
open QuadraticTaylorSplit (horizon splitStage)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedTaylorSplitDerivativeError (buffer_derivative_error)
open RetainedTaylorSplitQuotientError (comparisonCost derivativeCap derivative_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The prescribed split clock pays the actual Horner derivative error
on the same source disk as the value comparison. -/
theorem scheduled_derivative_error (q J k z : PTm n)
    (hs : Γ ⊢[PRAAx] status q J k ≐ one)
    (hz : Γ ⊢[PRAAx] bounded z (anchor J) one) :
    let C := source q J (succ k)
    let B := horizon q J (succ k)
    let t := splitStage q J k
    Γ ⊢[PRAAx] distanceBounded (GaussianRationalHornerDerivative.evaluate C z)
      (GaussianRationalHornerDerivative.evaluate (returnedPolynomial C B t) z)
      one (unit (succ k)) := by
  intro C B t
  have htag := (returned_status (Γ := Γ) C B t).eqSymm.eqTrans hs
  exact distance_radius_mono _ _ _ _ _ _ (error_denominator_positive C B t) (unit_positive (succ k))
    (split_budget q J k hs) (buffer_derivative_error C B t z (anchor J) (source_length q J (succ k)) htag hz)

/-- The scheduled source provides the numerator bound directly from
its stored coefficients. -/
theorem scheduled_quotient_error (q J k z B D : PTm n)
    (hs : Γ ⊢[PRAAx] status q J k ≐ one)
    (hz : Γ ⊢[PRAAx] bounded z (anchor J) one)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hP : Γ ⊢[PRAAx] lower (GaussianRationalHorner.evaluate (splitBuffer q J k) z) one B)
    (hC : Γ ⊢[PRAAx] lower (GaussianRationalHorner.evaluate (source q J (succ k)) z) one D) :
    let C := source q J (succ k)
    let M := derivativeCap C (anchor J)
    Γ ⊢[PRAAx] distanceBounded (logDerivative (splitBuffer q J k) z) (logDerivative C z)
      (comparisonCost B D M) (unit (succ k)) := by
  intro C M
  have hK := unit_positive (Γ := Γ) (succ k)
  have val := scheduled_error q J k z hs (bounded_radius_mono_one (le_succ_self _) hz)
  have der := scheduled_derivative_error q J k z hs hz
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold comparisonCost; ipra_ring) (.eqRefl _)
    (quotient_distance _ _ _ _ one one B D M _ hB hD hK hP hC (derivative_bounded C (anchor J) z hz)
      (distance_symmetric _ _ _ _ hK der) (distance_symmetric _ _ _ _ hK val))

/-- The literal scheduled source quotient removes the same fixed pole
as the principal returned row. -/
def scheduledPrincipalRow (q J L z : PTm n) : PTm n :=
  let C := source q J (succ (reportSplitStage q J L))
  qsub (logDerivative C z) (reciprocal (qsub z (pole J)))

/-- The right-strip denominator bounds and both error bounds use the
prescribed input and split, so the corrected quotient transfer needs
only the original rational-strip guards. -/
theorem right_strip_quotient_error (q J L S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (two*S) i)
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let t := reportSplitStage q J L
    let z := centeredVertex J S H i j
    let C := source q J (succ t)
    Γ ⊢[PRAAx] distanceBounded (principalRow q J L z) (scheduledPrincipalRow q J L z)
      (comparisonCost (num 8) (num 8) (derivativeCap C (anchor J))) (unit (succ t)) := by
  intro t z C
  let B : PTm n := num 8
  let K := unit (succ t)
  let M := comparisonCost B B (derivativeCap C (anchor J))
  let p := reciprocal (qsub z (pole J))
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_succ (num 7)
  have hK : Γ ⊢[PRAAx] le one K := unit_positive (succ t)
  have inputs := (strip_evaluator_data q J L S H i j hq hL hS hleft hright hj hH).andE₂
  have rate := scheduled_quotient_error q J t z B B (report_split_success q J L hq hL)
    inputs.andE₁ hB hB inputs.andE₂.andE₂ inputs.andE₂.andE₁
  exact distance_congr (.eqRefl _) (.eqRefl _) (add_zero M) (.eqRefl _)
    (distance_difference_same _ p _ p M zero K hK rate
      (GaussianRationalPowerDifference.distance_refl_zero p K hK))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightScheduledQuotient
