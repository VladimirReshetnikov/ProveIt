import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHorizontalChartCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHorizontalMarkOfSplit
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHorizontalPrincipalCenter
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedTaylorSplitQuotientError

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
open RetainedHorizontalChartCoordinates (at_center)
open RetainedHorizontalChartProduct (split_chart_value)
open RetainedHorizontalMarkOfSplit (principalChart principal_computed_mark)
open RetainedHorizontalMarkSearch (eligible findMark)
open RetainedHorizontalPrincipalCenter (split_center_lower)
open RetainedHorizontalWideChart (atPoint query_inside)
open RetainedTaylorSplitQuotientError (report_anchor_disk)
open RetainedRadiusMark (radiusMark)
open RetainedSelectedMeshSchedule (reportHeightDivisions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem center_lower (q J L : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    Γ ⊢[PRAAx] lower (evaluate (principalChart q J (reportSplitStage q J L) top) qzero) one (num 8) := by
  let k := reportSplitStage q J L
  let S := PrincipalTaylorSplit.source q J (succ k)
  let B := QuadraticTaylorSplit.horizon q J (succ k)
  let T := QuadraticTaylorSplit.splitStage q J k
  have status : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S B ≐ one :=
    (GaussianTaylorSplitCore.returned_status S B T).eqSymm.eqTrans (report_split_success q J L hq hL)
  have e := (split_chart_value S B T J qzero top status).eqTrans
    (evaluate_congr (.eqRefl _) (at_center J top))
  exact lower_congr e.eqSymm (.eqRefl _) (.eqRefl _) (split_center_lower q J L top hq hL)

/-- The original scheduled scorer on the actual circle. -/
def scorerCircleCap (q J L M : PTm n) (top : Bool) : Fm PTm n :=
  .all ((canonical (var 0) ⋏ qnormSq (var 0) ≐ fraction one one) ⟶
    bounded (principalValue (Syn.shift q) (Syn.shift J) (prescribedStage (Syn.shift q) (Syn.shift J) (Syn.shift L))
      (atPoint (Syn.shift J) (var 0) top)) (Syn.shift M) one)

/-- The unchanged split tolerance spends at most one integer unit of
the boundary budget at the literal rational horizontal query. -/
theorem split_cap_at (q J L M w : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hw : Γ ⊢[PRAAx] bounded w one one)
    (hm : Γ ⊢[PRAAx] bounded (principalValue q J (prescribedStage q J L) (atPoint J w top)) M one) :
    Γ ⊢[PRAAx] bounded (evaluate (principalChart q J (reportSplitStage q J L) top) w) (one+M) one := by
  let k := reportSplitStage q J L
  let z := atPoint J w top
  let S := PrincipalTaylorSplit.source q J (succ k)
  let B := QuadraticTaylorSplit.horizon q J (succ k)
  let T := QuadraticTaylorSplit.splitStage q J k
  have hs := report_split_success q J L hq hL
  have htag := (GaussianTaylorSplitCore.returned_status S B T).eqSymm.eqTrans hs
  have room := bounded_radius_mono_one (le_succ_self (QuarticTaylorCoefficientProgram.anchor J))
    (report_anchor_disk J z (query_inside J w top hw))
  have h := scheduled_error q J k z hs room
  have e := distance_congr (source_value q J L z) (split_chart_value S B T J w top htag).eqSymm
    (.eqRefl _) (.eqRefl _) h
  exact norm_from_distance_same (le_refl one)
    (distance_radius_mono_den (le_refl one) (unit_positive _)
      (distance_symmetric _ _ _ _ (unit_positive _) e)) hm

private theorem subst_reportSplitStage {m : ℕ} (σ : Fin n → PTm m) (q J L : PTm n) :
    Syn.subst σ (reportSplitStage q J L) = reportSplitStage (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ L) := by
  simp only [reportSplitStage,prescribedStage,PTm.subst_pred,
    PrincipalRightGridFormula.samplingPrecisionT,QuarticTaylorBudgets.subst_strictBinaryLength,
    PrincipalTaylorPrescribedAcceptance.subst_resolutionT,PTm.subst_add,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

private theorem subst_diskRadius {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (RetainedHorizontalWideChart.diskRadius : PTm n) = RetainedHorizontalWideChart.diskRadius := by
  simp [RetainedHorizontalWideChart.diskRadius,GaussianRationalTravelScaling.radius,
    GaussianDominantPairAlgebra.radiusPoint,GaussianDominantPairAlgebra.radiusNumerator]

theorem split_circle_cap (q J L M : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hm : Γ ⊢[PRAAx] scorerCircleCap q J L M top) :
    Γ ⊢[PRAAx] unitCircleCap (principalChart q J (reportSplitStage q J L) top) (one+M) := by
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let w : PTm (n+1) := var 0
  let Δ := (canonical w ⋏ qnormSq w ≐ fraction one one) :: Γ.map Fm.shift
  have q' : Δ ⊢[PRAAx] le one (s q) := (Order.shift_one_le hq).wk
  have L' : Δ ⊢[PRAAx] le (num 8) (s L) := by
    simpa [Δ,s,Fm.shift,Syn.shift] using hL.shift.wk
  have h := split_cap_at (s q) (s J) (s L) (s M) w top q' L'
    (unit_bounded w (Prf.hyp0 : Δ ⊢[PRAAx] canonical w ⋏ qnormSq w ≐ fraction one one).andE₂)
    (Prf.impE hm.allOpen.wk Prf.hyp0)
  have chart_shift : s (principalChart q J (reportSplitStage q J L) top) =
      principalChart (s q) (s J) (reportSplitStage (s q) (s J) (s L)) top := by
    simp only [s,Syn.shift,principalChart,RetainedHorizontalChartProduct.splitChart,
      RetainedHorizontalWideChart.chart,GaussianRationalPolynomialDilation.subst_dilated,
      GaussianRationalTranslation.subst_translated,RetainedHorizontalCostDiskMask.subst_center,
      GaussianTaylorSplitCore.subst_returnedPolynomial,GaussianTaylorSplitCore.subst_degree,
      PrincipalTaylorSplit.subst_source,QuadraticTaylorSplit.subst_horizon,QuadraticTaylorSplit.subst_splitStage,
      ConciseIPRA.PTm.subst_succ,subst_reportSplitStage, subst_diskRadius]
  change Δ ⊢[PRAAx] bounded (evaluate (s (principalChart q J (reportSplitStage q J L) top)) w) (s (one+M)) one
  rw [chart_shift]
  simpa only [s,Syn.shift,PTm.subst_add,one,PTm.subst_succ,PTm.subst_zero] using h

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
