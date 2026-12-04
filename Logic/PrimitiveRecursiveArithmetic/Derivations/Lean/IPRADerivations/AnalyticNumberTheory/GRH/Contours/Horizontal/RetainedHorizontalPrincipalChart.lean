import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalChartCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalMarkOfSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalPrincipalCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorSplitQuotientError

/-! The center margin at the prescribed principal stage supplies the
normalized chart and leaves only its two boundary caps for mark search. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalPrincipalChart

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskCauchyUnitCircle (unitCircleCap)
open CountedDiskPrincipalSplitCenter (report_split_success)
open CountedDiskPrincipalSplitChart (reportSplitStage source_value)
open GaussianCoefficientNameBounds (unit_positive bounded_radius_mono_one)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono_den distance_symmetric norm_from_distance_same)
open GaussianRationalHorner (canonical evaluate qzero)
open GaussianRationalMetric (bounded qnormSq)
open GaussianRationalPowerAlgebra (unit_bounded)
open GaussianRationalReciprocal (bound_congr)
open GeneratedVertexNormSamples (principalValue)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSplitValueError (scheduled_error)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalTranslation (evaluate_congr)
open RetainedHorizontalChartCoordinates (bin_at_center)
open RetainedHorizontalChartProduct (binSplitChart bin_split_chart_value subst_binSplitChart)
open RetainedHorizontalMarkOfSplit (principalChart principal_computed_mark)
open RetainedHorizontalMarkSearch (eligible findMark)
open RetainedHorizontalPrincipalCenter (bin_split_center_lower)
open RetainedHorizontalWideChart (atPoint binAtPoint bin_query_inside)
open RetainedTaylorSplitQuotientError (report_anchor_disk)
open RetainedRadiusMark (radiusMark)
open RetainedSelectedMeshSchedule (reportHeightDivisions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The returned principal split at bin height `j` in report `J`. -/
def principalBinChart (q J j k : PTm n) (top : Bool) : PTm n :=
  binSplitChart (PrincipalTaylorSplit.source q J (succ k)) (QuadraticTaylorSplit.horizon q J (succ k))
    (QuadraticTaylorSplit.splitStage q J k) J j top

ipra_subst principalBinChart [subst_binSplitChart, PrincipalTaylorSplit.subst_source,
  QuadraticTaylorSplit.subst_horizon, QuadraticTaylorSplit.subst_splitStage]

theorem bin_center_lower (q J j L : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    Γ ⊢[PRAAx] lower (evaluate (principalBinChart q J j (reportSplitStage q J L) top) qzero) one (num 8) := by
  let k := reportSplitStage q J L
  let S := PrincipalTaylorSplit.source q J (succ k)
  let B := QuadraticTaylorSplit.horizon q J (succ k)
  let T := QuadraticTaylorSplit.splitStage q J k
  have status : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S B ≐ one :=
    (GaussianTaylorSplitCore.returned_status S B T).eqSymm.eqTrans (report_split_success q J L hq hL)
  have e := (bin_split_chart_value S B T J j qzero top status).eqTrans
    (evaluate_congr (.eqRefl _) (bin_at_center J j top))
  exact lower_congr e.eqSymm (.eqRefl _) (.eqRefl _) (bin_split_center_lower q J j L top hj hq hL)

theorem center_lower (q J L : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    Γ ⊢[PRAAx] lower (evaluate (principalChart q J (reportSplitStage q J L) top) qzero) one (num 8) :=
  bin_center_lower q J J L top (le_refl J) hq hL

/-- The original scheduled scorer on the actual circle. -/
def binScorerCircleCap (q J j L M : PTm n) (top : Bool) : Fm PTm n :=
  .all ((canonical (var 0) ⋏ qnormSq (var 0) ≐ fraction one one) ⟶
    bounded (principalValue (Syn.shift q) (Syn.shift J) (prescribedStage (Syn.shift q) (Syn.shift J) (Syn.shift L))
      (binAtPoint (Syn.shift J) (Syn.shift j) (var 0) top)) (Syn.shift M) one)

def scorerCircleCap (q J L M : PTm n) (top : Bool) : Fm PTm n :=
  binScorerCircleCap q J J L M top

/-- The unchanged split tolerance spends at most one integer unit of
the boundary budget at the literal rational horizontal query. -/
theorem bin_split_cap_at (q J j L M w : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hw : Γ ⊢[PRAAx] bounded w one one)
    (hm : Γ ⊢[PRAAx] bounded (principalValue q J (prescribedStage q J L) (binAtPoint J j w top)) M one) :
    Γ ⊢[PRAAx] bounded (evaluate (principalBinChart q J j (reportSplitStage q J L) top) w) (one+M) one := by
  let k := reportSplitStage q J L
  let z := binAtPoint J j w top
  let S := PrincipalTaylorSplit.source q J (succ k)
  let B := QuadraticTaylorSplit.horizon q J (succ k)
  let T := QuadraticTaylorSplit.splitStage q J k
  have hs := report_split_success q J L hq hL
  have htag := (GaussianTaylorSplitCore.returned_status S B T).eqSymm.eqTrans hs
  have room := bounded_radius_mono_one (le_succ_self (QuarticTaylorCoefficientProgram.anchor J))
    (report_anchor_disk J z (bin_query_inside J j w top hj hw))
  have h := scheduled_error q J k z hs room
  have e := distance_congr (source_value q J L z) (bin_split_chart_value S B T J j w top htag).eqSymm
    (.eqRefl _) (.eqRefl _) h
  exact norm_from_distance_same (le_refl one)
    (distance_radius_mono_den (le_refl one) (unit_positive _)
      (distance_symmetric _ _ _ _ (unit_positive _) e)) hm

theorem split_cap_at (q J L M w : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hw : Γ ⊢[PRAAx] bounded w one one)
    (hm : Γ ⊢[PRAAx] bounded (principalValue q J (prescribedStage q J L) (atPoint J w top)) M one) :
    Γ ⊢[PRAAx] bounded (evaluate (principalChart q J (reportSplitStage q J L) top) w) (one+M) one :=
  bin_split_cap_at q J J L M w top (le_refl J) hq hL hw hm

private theorem subst_reportSplitStage {m : ℕ} (σ : Fin n → PTm m) (q J L : PTm n) :
    Syn.subst σ (reportSplitStage q J L) = reportSplitStage (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ L) := by
  simp only [reportSplitStage,prescribedStage,PTm.subst_pred,
    PrincipalRightGridFormula.samplingPrecisionT,QuarticTaylorBudgets.subst_strictBinaryLength,
    PrincipalTaylorPrescribedAcceptance.subst_resolutionT,PTm.subst_add,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

theorem bin_split_circle_cap (q J j L M : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hm : Γ ⊢[PRAAx] binScorerCircleCap q J j L M top) :
    Γ ⊢[PRAAx] unitCircleCap (principalBinChart q J j (reportSplitStage q J L) top) (one+M) := by
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let w : PTm (n+1) := var 0
  let Δ := (canonical w ⋏ qnormSq w ≐ fraction one one) :: Γ.map Fm.shift
  have j' : Δ ⊢[PRAAx] le (s j) (s J) := (Order.shift_le hj).wk
  have q' : Δ ⊢[PRAAx] le one (s q) := (Order.shift_one_le hq).wk
  have L' : Δ ⊢[PRAAx] le (num 8) (s L) := by
    simpa only [Δ,s,Syn.shift,PTm.subst_num] using (Order.shift_le hL).wk
  have h := bin_split_cap_at (s q) (s J) (s j) (s L) (s M) w top j' q' L'
    (unit_bounded w (Prf.hyp0 : Δ ⊢[PRAAx] canonical w ⋏ qnormSq w ≐ fraction one one).andE₂)
    (Prf.impE hm.allOpen.wk Prf.hyp0)
  change Δ ⊢[PRAAx] bounded
    (evaluate (s (principalBinChart q J j (reportSplitStage q J L) top)) w) (s (one+M)) one
  simpa only [s,Syn.shift,subst_principalBinChart,subst_reportSplitStage,PTm.subst_add,one,
    PTm.subst_succ,PTm.subst_zero] using h

theorem split_circle_cap (q J L M : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hm : Γ ⊢[PRAAx] scorerCircleCap q J L M top) :
    Γ ⊢[PRAAx] unitCircleCap (principalChart q J (reportSplitStage q J L) top) (one+M) :=
  bin_split_circle_cap q J J L M top (le_refl J) hq hL hm

/-- With the two caps on the prescribed source disks, the actual
principal splitter supplies the original radius and height marks. -/
theorem prescribed_principal_mark (q J L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (ht : Γ ⊢[PRAAx] unitCircleCap (principalChart q J (reportSplitStage q J L) true)
      (num 200*q*(J+num 8)*(J+num 8)))
    (hb : Γ ⊢[PRAAx] unitCircleCap (principalChart q J (reportSplitStage q J L) false)
      (num 200*q*(J+num 8)*(J+num 8))) :
    let R := PrincipalTaylorSplit.roots q J (reportSplitStage q J L)
    let a := radiusMark J R true
    let c := radiusMark J R false
    let b := findMark q J R a c
    Γ ⊢[PRAAx] le b (reportHeightDivisions R) ⋏ eligible q J R a c b :=
  principal_computed_mark q J (reportSplitStage q J L) hq (report_split_success q J L hq hL)
    (.andI ht (center_lower q J L true hq hL)) (.andI hb (center_lower q J L false hq hL))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalPrincipalChart
