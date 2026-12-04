import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightCorrectedFold
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformSplitTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourValueTransfer

/-! # The scheduled principal quotient on the selected original right mesh -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightScheduledFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage splitBuffer)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalRiemannRefinement (sum_distance)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSumSegments (segment_lookup subst_segment)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianTaylorSplitLogDerivative (logDerivative)
open PrincipalPoleContourGuards (pole subst_pole)
open PrincipalRightContourRootSum (subst_splitBuffer)
open PrincipalRightCorrectedFold (principalFoldBody principalFoldData principalRightFold foldWithPoleData
  fold_with_pole_body_at subst_foldWithPoleData principal_right_fold_corrected_contour)
open PrincipalRightScheduledQuotient (scheduledPrincipalRow)
open PrincipalRightUniformSplitTransfer (splitTransferCost right_strip_split_transfer)
open PrincipalTaylorSplit (roots source subst_roots subst_source)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedContourAppendPoint (appendPoint)
open RetainedRegularContourColumns (windowWeights)
open RetainedRightContourKernelError (phaseBudget subst_phaseBudget)
open RetainedRightContourValueTransfer (weight_bound weight_denominator_positive)
open RetainedRightContourPrecision (windowQueries)
open RetainedRightContourRootSum (perRootFold queryRows query_lookup right_height_window_fits rootContribution
  rowCount rowWeight subst_queryRows subst_weightRows weightRows weight_lookup)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scheduledFoldData (q J L V W : PTm n) : PTm n :=
  let t := reportSplitStage q J L
  foldWithPoleData (source q J (succ t)) (roots q J t) (pole J) V W

def scheduledRightFold (K y h q J L S H U : PTm n) : PTm n :=
  sum principalFoldBody (two*U)
    (scheduledFoldData q J L (windowQueries J S H U) (windowWeights K y h S H U))

theorem scheduled_fold_body_at (q J L V W j : PTm n) :
    Γ ⊢[PRAAx] inst2 principalFoldBody j (scheduledFoldData q J L V W) ≐
      qmul (entry W j) (scheduledPrincipalRow q J L (entry V j)) :=
  fold_with_pole_body_at _ _ _ V W j

private theorem subst_report_stage {m : ℕ} (σ : Fin n → PTm m) (q J L : PTm n) :
    Syn.subst σ (reportSplitStage q J L) =
      reportSplitStage (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ L) := by
  simp only [reportSplitStage,PrincipalTaylorPrescribedBudget.prescribedStage,PTm.subst_pred,
    PrincipalRightGridFormula.samplingPrecisionT,QuarticTaylorBudgets.subst_strictBinaryLength,
    PrincipalTaylorPrescribedAcceptance.subst_resolutionT,PTm.subst_add,PTm.subst_num,
    PTm.subst_succ,PTm.subst_zero]

private theorem subst_transfer_cost {m : ℕ} (σ : Fin n → PTm m) (q J : PTm n) :
    Syn.subst σ (splitTransferCost q J) = splitTransferCost (Syn.subst σ q) (Syn.subst σ J) := by
  simp only [splitTransferCost,RetainedTaylorSplitQuotientError.comparisonCost,
    PrincipalRightUniformDerivative.derivativeCap,PrincipalTaylorUniformCoefficientBound.subst_sourceCoefficientCap,
    PrincipalRightUniformDerivative.outerNumerator,PrincipalRightUniformDerivative.innerNumerator,
    QuarticTaylorCoefficientProgram.subst_anchor,PTm.subst_monus,PTm.subst_succ,
    PTm.subst_add,PTm.subst_mul,PTm.subst_num]

private theorem weight_row_congr (P a : PTm n) {v v' w w' : PTm n}
    (hv : Γ ⊢[PRAAx] v ≐ v') (hw : Γ ⊢[PRAAx] w ≐ w') :
    Γ ⊢[PRAAx] qmul w (qsub (logDerivative P v) (reciprocal (qsub v a))) ≐
      qmul w' (qsub (logDerivative P v') (reciprocal (qsub v' a))) := by
  have hp : Γ ⊢[PRAAx] logDerivative P v ≐ logDerivative P v' := by
    ipra_congr (logDerivative (var 0) (var 1) : PTm 2) with [.eqRefl P,hv] using [logDerivative]
  have hr : Γ ⊢[PRAAx] reciprocal (qsub v a) ≐ reciprocal (qsub v' a) := by
    ipra_congr (reciprocal (qsub (var 0) (var 1)) : PTm 2) with [hv,.eqRefl a]
  exact qmul_congr hw (qsub_congr hp hr)

private theorem fold_distance_on_mesh (K y h q J L S H U : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hU : Γ ⊢[PRAAx] le U (S*H)) :
    let t := reportSplitStage q J L
    Γ ⊢[PRAAx] distanceBounded (principalRightFold K y h q J L S H U)
      (scheduledRightFold K y h q J L S H U)
      ((two*U)*((num 3*phaseBudget y h)*splitTransferCost q J)) ((S*(num 6*h))*unit (succ t)) := by
  intro t
  let M := two*U
  let V := windowQueries J S H U
  let W := windowWeights K y h S H U
  let A := num 3*phaseBudget y h
  let D := S*(num 6*h)
  let B := unit (succ t)
  have hD : Γ ⊢[PRAAx] le one D :=
    weight_denominator_positive h S hh hS
  have hB := unit_positive (Γ := Γ) (succ t)
  refine sum_distance principalFoldBody principalFoldBody M (principalFoldData q J L V W)
    (scheduledFoldData q J L V W) (A*splitTransferCost q J) (D*B) (positive_product _ _ hD hB)
    (.allI (.impI ?_))
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let j := monus (s S*s H) (s U)+i
  let Δ := lt i (s M) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (two*s U) := by
    have h : Δ ⊢[PRAAx] lt i (s M) := Prf.hyp0
    simpa only [s,M,Syn.shift,PTm.subst_mul,two,PTm.subst_succ,PTm.subst_zero] using h
  have hU' : Δ ⊢[PRAAx] le (s U) (s S*s H) := by
    have h : Δ ⊢[PRAAx] le (s U) (s (S*H)) := (Order.shift_le hU).wk
    simpa only [s,Syn.shift,PTm.subst_mul] using h
  have hj : Δ ⊢[PRAAx] lt j (rowCount (s S) (s H)) :=
    le_trans (le_congr (add_succ _ i) (.eqRefl _)
      (add_le_add_left _ hi)) (right_height_window_fits _ _ _ hU')
  let V' := windowQueries (s J) (s S) (s H) (s U)
  let W' := windowWeights (s K) (s y) (s h) (s S) (s H) (s U)
  let z := centeredVertex (s J) (s S) (s H) (two*s S) j
  let w := rowWeight (s K) (s y) (s h) (s S) (s H) j
  let t' := reportSplitStage (s q) (s J) (s L)
  have ez : Δ ⊢[PRAAx] entry V' i ≐ z :=
    (segment_lookup _ _ _ _ hi).eqTrans (query_lookup _ _ _ _ hj)
  have ew : Δ ⊢[PRAAx] entry W' i ≐ w :=
    (segment_lookup _ _ _ _ hi).eqTrans (weight_lookup _ _ _ _ _ _ hj)
  have hy' : Δ ⊢[PRAAx] le one (s y) := (Order.shift_one_le hy).wk
  have hh' : Δ ⊢[PRAAx] le one (s h) := (Order.shift_one_le hh).wk
  have hq' : Δ ⊢[PRAAx] le one (s q) := (Order.shift_one_le hq).wk
  have hS' : Δ ⊢[PRAAx] le one (s S) := (Order.shift_one_le hS).wk
  have hL' : Δ ⊢[PRAAx] le (num 8) (s L) := by
    have h : Δ ⊢[PRAAx] le (s (num 8)) (s L) := (Order.shift_le hL).wk
    simpa only [s,Syn.shift,PTm.subst_num] using h
  have hH' : Δ ⊢[PRAAx] le (s H) (s J+num 8) := by
    have h : Δ ⊢[PRAAx] le (s H) (s (J+num 8)) := (Order.shift_le hH).wk
    simpa only [s,Syn.shift,PTm.subst_add,PTm.subst_num] using h
  have hright : Δ ⊢[PRAAx] le (two*s S) (num 4*s S) :=
    le_of_eq_add (d := two*s S) (by ipra_ring)
  have rate := right_strip_split_transfer (s q) (s J) (s L) (s S) (s H) (two*s S) j
    hq' hL' hS' (le_refl _) hright (le_of_lt hj) hH'
  have wt := weight_bound (s K) (s y) (s h) (s S) (s H) j hy' hh' hS'
  have left := (PrincipalRightCorrectedFold.principal_fold_body_at (Γ := Δ) (s q) (s J) (s L) V' W' i).eqTrans
    (weight_row_congr (splitBuffer (s q) (s J) t') (pole (s J)) ez ew)
  have right := (scheduled_fold_body_at (Γ := Δ) (s q) (s J) (s L) V' W' i).eqTrans
    (weight_row_congr (source (s q) (s J) (succ t')) (pole (s J)) ez ew)
  have hd : Δ ⊢[PRAAx] le one (s S*(num 6*s h)) :=
    weight_denominator_positive (s h) (s S) hh' hS'
  change Δ ⊢[PRAAx] distanceBounded
    (inst2 principalFoldBody i (s (principalFoldData q J L V W)))
    (inst2 principalFoldBody i (s (scheduledFoldData q J L V W)))
    (s (A*splitTransferCost q J)) (s (D*B))
  have eV : s V = V' := by
    simp only [s,V,V',windowQueries,Syn.shift,subst_segment,subst_queryRows,PTm.subst_monus,two,PTm.subst_succ,PTm.subst_zero,PTm.subst_mul]
  have eW : s W = W' := by
    simp only [s,W,W',windowWeights,Syn.shift,subst_segment,subst_weightRows,PTm.subst_monus,two,PTm.subst_succ,PTm.subst_zero,PTm.subst_mul]
  simp only [s,Syn.shift] at eV eW
  have eP : s (principalFoldData q J L V W) = principalFoldData (s q) (s J) (s L) V' W' := by
    simp only [principalFoldData,s,Syn.shift,subst_foldWithPoleData,subst_splitBuffer,subst_report_stage,
      subst_roots,subst_pole]
    rw [eV,eW]
  have eC : s (scheduledFoldData q J L V W) = scheduledFoldData (s q) (s J) (s L) V' W' := by
    simp only [scheduledFoldData,s,Syn.shift,subst_foldWithPoleData,subst_source,PTm.subst_succ,subst_report_stage,
      subst_roots,subst_pole]
    rw [eV,eW]
  rw [eP,eC]
  simp only [s,A,D,B,t,Syn.shift,PTm.subst_mul,PTm.subst_num,PTm.subst_succ,
    subst_report_stage,subst_phaseBudget,subst_transfer_cost,GaussianCoefficientNameBounds.subst_unit]
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left hd (unit_positive (succ t')) wt rate)

/-- The error estimate retains the original kernel denominator and the
height cutoff while the height mesh cancels with its segment count. -/
theorem principal_right_fold_against_schedule (K y h q J L S H U : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hU : Γ ⊢[PRAAx] le U (S*H)) :
    let t := reportSplitStage q J L
    let R := roots q J t
    let Q := appendPoint R (pole J)
    let V := windowQueries J S H U
    let W := windowWeights K y h S H U
    let M := two*U
    Γ ⊢[PRAAx] distanceBounded
      (qsub (perRootFold Q V W M) (qmul (radiusPoint two one) (rootContribution Q V W M (length R))))
      (scheduledRightFold K y h q J L S H U)
      ((two*H)*((num 3*phaseBudget y h)*splitTransferCost q J)) (num 6*h*unit (succ t)) := by
  intro t R Q V W M
  let A := (num 3*phaseBudget y h)*splitTransferCost q J
  let D := num 6*h*unit (succ t)
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 5)) hh) (unit_positive (succ t))
  have hSD := positive_product _ _ hS hD
  have cap : Γ ⊢[PRAAx] le ((M*A)*D) (((two*H)*A)*(S*D)) :=
    le_congr (by unfold M; ipra_ring) (by ipra_ring)
      (mul_le_mul_left (two*A*D) hU)
  have d : Γ ⊢[PRAAx] distanceBounded
      (qsub (perRootFold Q V W M) (qmul (radiusPoint two one) (rootContribution Q V W M (length R))))
      (scheduledRightFold K y h q J L S H U) (M*A) (S*D) := distance_congr
    (principal_right_fold_corrected_contour K y h q J L S H U hq hL hS hH hU) (.eqRefl _)
    (.eqRefl _) (mul_assoc S (num 6*h) (unit (succ t)))
    (fold_distance_on_mesh K y h q J L S H U hy hh hq hL hS hH hU)
  exact distance_radius_mono _ _ _ _ _ _ hSD hD cap d

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightScheduledFold
