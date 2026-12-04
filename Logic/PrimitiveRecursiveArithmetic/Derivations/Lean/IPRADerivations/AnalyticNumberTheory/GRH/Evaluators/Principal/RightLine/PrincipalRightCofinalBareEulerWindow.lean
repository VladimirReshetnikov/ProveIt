import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformReportFold
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightFoldClock
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightPaidBareEulerWindow

/-! Choose the actual contour at an early report and the finite Euler
cutoff at a later report while keeping its original right edge. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightCofinalBareEulerWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_triangle_same)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open PrincipalPoleContourGuards (pole)
open PrincipalRightCofinalReport (reportLength)
open PrincipalRightFiniteEulerReport (paidReport later_report_pays later_clocks_pay)
open PrincipalRightFiniteEulerScale (refinementMultiplier refined_cutoff_fits)
open PrincipalRightFoldClock (foldClock principal_right_fold_at_clock)
open PrincipalRightLiteralPrefix (sourceWeightClock)
open PrincipalRightRefinedBareEulerRow (refinedRowNumerator refinedRowDenominator refined_row_denominator_positive)
open PrincipalRightRefinedBareEulerWindow (refinedWindow scheduled_refined_window_against_bare)
open PrincipalRightScheduledFold (scheduledRightFold)
open PrincipalRightUniformReportFold (scheduled_fold_retiming)
open PrincipalRightUniformReportQuotient (quotientStage)
open PrincipalRightUnitPrefix (cutoff)
open PrincipalTaylorSplit (roots)
open RetainedContourAppendPoint (appendPoint)
open RetainedRegularContourColumns (windowWeights)
open RetainedRightContourPrecision (windowQueries)
open RetainedRightContourRootSum (perRootFold rootContribution)
open RetainedRightContourValueTransfer (weightNumerator weightDenominator weight_denominator_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- This contour report floor can be chosen before computing either mark. -/
def earlyReport (r q J y h H : PTm n) : PTm n :=
  maximum (reportLength (foldClock r q J y h H)) (reportLength (quotientStage q J r H))

private theorem natural_le_paid_report (N : PTm n) : Γ ⊢[PRAAx] le N (paidReport N) := by
  let b := binaryLength N
  have h : Γ ⊢[PRAAx] le (unit b) (unit (succ b)) := unit_monotone (le_succ_self b)
  have last : Γ ⊢[PRAAx] le (unit (succ b)) (reportLength b) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (succ b)) (Common.one_le_succ (num 7)))
  exact le_trans (binary_length_correct N).andE₁ (le_trans h last)

/-- The corrected right edge uses the old actual returned roots, marks,
physical mesh and weight clock. The literal bare Euler window uses a later
report chosen only after that mesh is fixed. -/
theorem corrected_window_against_cofinal_bare (K y h q J L S H U b M f r : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H)) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hL : Γ ⊢[PRAAx] le (earlyReport r q J y h H) L) :
    let m := refinementMultiplier S b
    let T := S*m
    let X := succ (pred (T*T))
    let N := T*T+M+(reportLength (quotientStage q J r H)+L)
    let L' := paidReport N
    let p := sourceWeightClock q J L' T+f
    let R := roots q J (reportSplitStage q J L)
    let Q := appendPoint R (pole J)
    let V := windowQueries J S H U
    let W := windowWeights K y h S H U
    let Z := two*U
    let A := one+(two*H)*weightNumerator y h
    let B := (num 6*h)*unit r
    let C := Z*(weightNumerator y h*refinedRowNumerator q J L' T X p T)
    let D := weightDenominator h S*refinedRowDenominator q J L' T X p T
    Γ ⊢[PRAAx] le L L' ⋏ distanceBounded
      (qsub (perRootFold Q V W Z) (qmul (radiusPoint two one) (rootContribution Q V W Z (length R))))
      (refinedWindow K y h q S H U m X p) (A*D+C*B) (B*D) := by
  intro m T X N L' p R Q V W Z A B C D
  let u := pred (T*T)
  let G := reportLength (quotientStage q J r H)
  let F := reportLength (foldClock r q J y h H)
  let old := qsub (perRootFold Q V W Z) (qmul (radiusPoint two one) (rootContribution Q V W Z (length R)))
  let early := scheduledRightFold K y h q J L S H U
  let late := scheduledRightFold K y h q J L' S H U
  let euler := refinedWindow K y h q S H U m X p
  have hOld := le_trans (maximum_left F G) hL
  have hRet := le_trans (maximum_right F G) hL
  have hPaid := natural_le_paid_report (Γ := Γ) N
  have hGN : Γ ⊢[PRAAx] le G N := le_trans (le_add_right G L) (le_add_left _ _)
  have hLater : Γ ⊢[PRAAx] le G L' := le_trans hGN hPaid
  have hLaterL : Γ ⊢[PRAAx] le L L' := le_trans (le_trans (le_add_left L G) (le_add_left _ _)) hPaid
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 5)) hh) (unit_positive r)
  have first : Γ ⊢[PRAAx] distanceBounded old early one B :=
    principal_right_fold_at_clock K y h q J L S H U r hy hh hq hOld hS hH hU
  have second : Γ ⊢[PRAAx] distanceBounded early late ((two*H)*weightNumerator y h) B :=
    scheduled_fold_retiming K y h q J L L' S H U r hy hh hq hS hH hU hRet hLater
  have mid : Γ ⊢[PRAAx] distanceBounded old late A B :=
    distance_triangle_same _ _ _ _ _ _ hB first second
  have mesh := refined_cutoff_fits S b hS
  have hT : Γ ⊢[PRAAx] le one T := mesh.andE₂.andE₁
  have read : Γ ⊢[PRAAx] T*T ≐ X := Common.pos_of_one_le (positive_product _ _ hT hT)
  have bits : Γ ⊢[PRAAx] binaryLength (T*T) ≐ binaryLength X := by
    ipra_congr (binaryLength (var 0) : PTm 1) with [read] using [subst_binaryLength]
  have floor := later_report_pays q J N L' hq (le_refl L')
  have hX : Γ ⊢[PRAAx] le X (cutoff q J L') :=
    le_trans (le_congr read (.eqRefl _) (le_trans (le_add_right (T*T) M) (le_add_right _ _)))
      floor.andE₂.andE₂.andE₂
  have clock := later_clocks_pay q J L' T f hT
  have last : Γ ⊢[PRAAx] distanceBounded late euler C D :=
    scheduled_refined_window_against_bare K y h q J L' S H U m u p T
      hy hh hq floor.andE₁ hS mesh.andE₁ hU hH hX (le_congr bits (.eqRefl _) mesh.andE₂.andE₂.andE₁)
      clock.andE₁ hT (le_congr (.eqRefl _) read (le_refl _))
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (weight_denominator_positive h S hh hS)
    (refined_row_denominator_positive q J L' T X p T hT (Common.one_le_succ u) hT)
  exact .andI hLaterL (GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hB hD mid last)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightCofinalBareEulerWindow
