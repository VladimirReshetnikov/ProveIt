import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightScheduledQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformDerivative

/-! The returned and scheduled right quotients have a fixed stage-independent numerator. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightUniformSplitTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage splitBuffer)
open CountedDiskPrincipalSplitCenter (report_split_success)
open GaussianCoefficientNameBounds (bounded_radius_mono_one unit unit_positive)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalQuotientPerturbation (quotient_distance)
open GaussianRationalReciprocal (reciprocal)
open PrincipalPoleContourGuards (pole)
open PrincipalRightContourRootSum (principalRow)
open PrincipalRightScheduledQuotient (scheduled_derivative_error scheduledPrincipalRow)
open PrincipalRightStripSplitMargin (strip_evaluator_data)
open PrincipalRightUniformDerivative (derivativeCap scheduled_derivative_bounded)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap)
open PrincipalTaylorSplit (source)
open PrincipalTaylorSplitValueError (scheduled_error)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedTaylorSplitQuotientError (comparisonCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def splitTransferCost (q J : PTm n) : PTm n := comparisonCost (num 8) (num 8) (derivativeCap q J)

theorem right_strip_split_transfer (q J L S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (two*S) i)
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let t := reportSplitStage q J L
    let z := centeredVertex J S H i j
    Γ ⊢[PRAAx] distanceBounded (principalRow q J L z) (scheduledPrincipalRow q J L z)
      (splitTransferCost q J) (unit (succ t)) := by
  intro t z
  let C := source q J (succ t)
  let P := splitBuffer q J t
  let D := unit (succ t)
  let B : PTm n := num 8
  let r := reciprocal (qsub z (pole J))
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_succ (num 7)
  have hD : Γ ⊢[PRAAx] le one D := unit_positive (succ t)
  have inputs := (strip_evaluator_data q J L S H i j hq hL hS hleft hright hj hH).andE₂
  have hz := inputs.andE₁
  have hleft' : Γ ⊢[PRAAx] le S (two*i) :=
    le_trans (le_add_right S S) (le_trans (le_congr (by ipra_ring) (.eqRefl _) hleft)
      (le_of_eq_add (d := i) (by ipra_ring)))
  have inner := centered_vertex_three_eighths_gap J S H i j hS hleft' hright
    (le_congr (.eqRefl _) (congrMul (.eqRefl two) (mul_comm S H)) hj) hH
  have success := report_split_success q J L hq hL
  have v := scheduled_error q J t z success (bounded_radius_mono_one (le_succ_self (anchor J)) hz)
  have d := scheduled_derivative_error q J t z success hz
  have radius := scheduled_derivative_bounded q J (succ t) z hq inner
  have qrate := quotient_distance _ _ _ _ one one B B (derivativeCap q J) D hB hB hD
    inputs.andE₂.andE₂ inputs.andE₂.andE₁ radius
    (distance_symmetric _ _ _ _ hD d) (distance_symmetric _ _ _ _ hD v)
  exact distance_congr (.eqRefl _) (.eqRefl _)
    (by dsimp only [comparisonCost,splitTransferCost,B]; ipra_ring) (.eqRefl _)
    (distance_difference_same _ r _ r _ zero D hD qrate (distance_refl_zero r D hD))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightUniformSplitTransfer
