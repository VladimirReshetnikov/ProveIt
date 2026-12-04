import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightCofinalReport
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightScheduledFold

/-! # A report clock for the complete selected principal right fold -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightFoldClock

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRootSchedule (binary_length_correct)
open PrincipalPoleContourGuards (pole)
open PrincipalRightCofinalReport (reportLength stage_paid)
open PrincipalRightScheduledFold (scheduledRightFold principal_right_fold_against_schedule)
open PrincipalRightUniformSplitTransfer (splitTransferCost)
open PrincipalTaylorSplit (roots)
open QuarticTaylorBudgets (strictBinaryLength)
open RetainedContourAppendPoint (appendPoint)
open RetainedRegularContourColumns (windowWeights)
open RetainedRightContourKernelError (phaseBudget)
open RetainedRightContourPrecision (windowQueries)
open RetainedRightContourRootSum (perRootFold rootContribution)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def foldClock (r q J y h H : PTm n) : PTm n :=
  r+strictBinaryLength ((two*H)*((num 3*phaseBudget y h)*splitTransferCost q J))

/-- One original report length pays the requested dyadic accuracy for
the entire pole-corrected right fold, independently of the mesh. -/
theorem principal_right_fold_at_clock (K y h q J L S H U r : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (reportLength (foldClock r q J y h H)) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hU : Γ ⊢[PRAAx] le U (S*H)) :
    let R := roots q J (reportSplitStage q J L)
    let Q := appendPoint R (pole J)
    let V := windowQueries J S H U
    let W := windowWeights K y h S H U
    let M := two*U
    Γ ⊢[PRAAx] distanceBounded
      (qsub (perRootFold Q V W M) (qmul (radiusPoint two one) (rootContribution Q V W M (length R))))
      (scheduledRightFold K y h q J L S H U) one (num 6*h*unit r) := by
  intro R Q V W M
  let A := (two*H)*((num 3*phaseBudget y h)*splitTransferCost q J)
  let b := strictBinaryLength A
  let E := num 6*h
  let t := succ (reportSplitStage q J L)
  have paid := stage_paid q J (foldClock r q J y h H) L hq hL
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ (Common.one_le_succ (num 5)) hh
  have hbin : Γ ⊢[PRAAx] le A (unit b) :=
    le_trans (le_trans (Common.le_add_monus A one) (add_le_add_right _ Common.one_le_two))
      (binary_length_correct _).andE₁
  have hclock : Γ ⊢[PRAAx] le (A*unit r) (unit (foldClock r q J y h H)) :=
    le_congr (.eqRefl _) ((mul_comm (unit b) (unit r)).eqTrans (pw_add two r b).eqSymm)
      (mul_le_mul_right (unit r) hbin)
  have hpow : Γ ⊢[PRAAx] le (A*unit r) (unit t) := le_trans hclock (unit_monotone paid.andE₂)
  have cross : Γ ⊢[PRAAx] le (A*(E*unit r)) (one*(E*unit t)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left E hpow)
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hE (unit_positive t))
    (positive_product _ _ hE (unit_positive r)) cross
    (principal_right_fold_against_schedule K y h q J L S H U hy hh hq paid.andE₁ hS hH hU)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightFoldClock
