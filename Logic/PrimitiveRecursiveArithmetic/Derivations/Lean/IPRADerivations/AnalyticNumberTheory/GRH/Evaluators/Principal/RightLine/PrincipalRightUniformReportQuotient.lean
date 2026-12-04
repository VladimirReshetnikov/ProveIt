import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformReportDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightCofinalReport

/-! The original scheduled principal quotient retimes before the contour mesh is fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightUniformReportQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalQuotientPerturbation (quotient_distance)
open GaussianRationalReciprocal (reciprocal)
open GaussianRootSchedule (binaryLength binary_length_correct)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open PrincipalPoleContourGuards (pole)
open PrincipalRightCofinalReport (reportLength stage_paid)
open PrincipalRightScheduledQuotient (scheduledPrincipalRow)
open PrincipalRightStripSplitMargin (strip_evaluator_data)
open PrincipalRightUniformDerivative (derivativeCap scheduled_derivative_bounded)
open PrincipalRightUniformReportValues (valueStage)
open PrincipalRightUniformReportDerivative (derivativeStage uniform_right_derivatives uniform_vertex_values)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def retimingCost (q J : PTm n) : PTm n := num 8+derivativeCap q J*(num 8*num 8*two)

/-- The threshold uses physical height and has no coordinate denominator. -/
def quotientStage (q J r H : PTm n) : PTm n :=
  let p := r+binaryLength (retimingCost q J)
  maximum (derivativeStage q J p H) (valueStage q J p H)

ipra_subst quotientStage [retimingCost,PrincipalRightUniformDerivative.derivativeCap,
  PrincipalRightUniformDerivative.outerNumerator,PrincipalRightUniformDerivative.innerNumerator,
  PrincipalTaylorUniformCoefficientBound.subst_sourceCoefficientCap,QuarticTaylorCoefficientProgram.subst_anchor,
  PrincipalRightUniformReportValues.subst_valueStage,PrincipalRightUniformReportDerivative.subst_derivativeStage,
  GaussianRootSchedule.subst_binaryLength,LeanProofs.IPRA.Foundations.DemandClosure.subst_maximum,two]

/-- Two sufficiently late prescribed reports have the same scheduled principal
quotient on the entire original right edge up to one dyadic unit. -/
theorem uniform_quotients_at_report (q J r S H j L L' : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hL : Γ ⊢[PRAAx] le (reportLength (quotientStage q J r H)) L)
    (hL' : Γ ⊢[PRAAx] le (reportLength (quotientStage q J r H)) L') :
    let z := centeredVertex J S H (two*S) j
    Γ ⊢[PRAAx] distanceBounded (scheduledPrincipalRow q J L z) (scheduledPrincipalRow q J L' z)
      one (unit r) := by
  intro z
  let i := two*S
  let k := succ (reportSplitStage q J L)
  let l := succ (reportSplitStage q J L')
  let C := source q J k
  let D := source q J l
  let K := retimingCost q J
  let p := r+binaryLength K
  let U := unit p
  let a := derivativeStage q J p H
  let b := valueStage q J p H
  let d := reciprocal (qsub z (pole J))
  have left := stage_paid q J (quotientStage q J r H) L hq hL
  have right := stage_paid q J (quotientStage q J r H) L' hq hL'
  have hi : Γ ⊢[PRAAx] le i (num 4*S) := le_of_eq_add (d := i) (by dsimp only [i]; ipra_ring)
  have hleft : Γ ⊢[PRAAx] le S (two*i) := le_of_eq_add (d := num 3*S) (by dsimp only [i]; ipra_ring)
  have hj' : Γ ⊢[PRAAx] le j (two*(H*S)) := le_congr (.eqRefl _) (congrMul (.eqRefl two) (mul_comm S H)) hj
  have hz := centered_vertex_three_eighths_gap J S H i j hS hleft hi hj' hH
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have hC := (strip_evaluator_data q J L S H i j hq left.andE₁ hS (le_refl i) hi hj hH).andE₂.andE₂.andE₁
  have hD := (strip_evaluator_data q J L' S H i j hq right.andE₁ hS (le_refl i) hi hj hH).andE₂.andE₂.andE₁
  have dh := uniform_right_derivatives q J p S H j k l hq hS hH hj'
    (le_trans (maximum_left a b) left.andE₂) (le_trans (maximum_left a b) right.andE₂)
  have vh := uniform_vertex_values q J p S H j k l hq hS hH hj'
    (le_trans (maximum_right a b) left.andE₂) (le_trans (maximum_right a b) right.andE₂)
  have ratio := quotient_distance _ _ _ _ one two (num 8) (num 8) (derivativeCap q J) U
    h8 h8 hU hC hD (scheduled_derivative_bounded q J l z hq hz) dh vh
  have cost : Γ ⊢[PRAAx] distanceBounded (scheduledPrincipalRow q J L z) (scheduledPrincipalRow q J L' z) K U :=
    distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [K,retimingCost]; ipra_ring) (.eqRefl _)
      (distance_difference_same _ d _ d _ zero U hU ratio (distance_refl_zero d U hU))
  have e : Γ ⊢[PRAAx] U ≐ unit r*unit (binaryLength K) := pw_add two r (binaryLength K)
  have pay : Γ ⊢[PRAAx] le (K*unit r) (one*U) :=
    le_congr (.eqRefl _) (((mul_comm _ _).eqTrans e.eqSymm).eqTrans (one_mul _).eqSymm)
      (mul_le_mul_right (unit r) (binary_length_correct K).andE₁)
  exact distance_radius_mono _ _ _ _ _ _ hU (unit_positive r) pay cost

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightUniformReportQuotient
