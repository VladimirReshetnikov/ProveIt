import IPRADerivations.AnalyticNumberTheory.GRH.RetainedFullReportEvaluatorAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHorizontalMarkOfSplit
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHorizontalNonprincipalCenter
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedTaylorSplitQuotientError

/-! # Boundary cap and passing mark for the original nonprincipal split -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 2500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalNonprincipalChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CountedDiskCauchyUnitCircle (unitCircleCap)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono_den distance_symmetric norm_from_distance_same distance_two_errors
    distance_triangle_same)
open GaussianNameEquivalence (cross_at)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalMetric (bounded distanceBounded qnormSq qsub_canonical)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRationalPowerAlgebra (unit_bounded)
open GeneratedExponentTables (block count subst_block subst_count)
open NonprincipalExponentTaylorSplit (source roots subst_source)
open QuadraticTaylorSplit (horizon splitStage)
open RetainedHorizontalChartProduct (split_chart_value)
open RetainedHorizontalMarkOfSplit (nonprincipalChart nonprincipal_computed_mark)
open RetainedHorizontalMarkSearch (eligible findMark)
open RetainedHorizontalNonprincipalCenter (center_lower split_success)
open RetainedHorizontalWideChart (atPoint query_inside)
open RetainedLocalEvaluatorAgreement (centeredQuery taylorData)
open RetainedRadiusMark (radiusMark)
open RetainedSelectedMeshSchedule (reportHeightDivisions)
open RetainedTaylorSplitQuotientError (report_anchor_disk)
open RetainedTaylorSplitValueError (scheduled_error)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact scheduled source of the returned split for a generated ordinal. -/
def sourceTable (q ordinal J k : PTm n) : PTm n :=
  let A := entry (block q) ordinal
  source (sndT A) q (fstT A) J (succ k)

ipra_subst sourceTable [subst_source,subst_block,subst_entry]

/-- A bound on the original scheduled scorer along the actual chart circle. -/
def scorerCircleCap (q ordinal J k M : PTm n) (top : Bool) : Fm PTm n :=
  .all ((canonical (var 0) ⋏ qnormSq (var 0) ≐ fraction one one) ⟶
    bounded (evaluate (Syn.shift (sourceTable q ordinal J k)) (atPoint (Syn.shift J) (var 0) top))
      (Syn.shift M) one)

/-- Compare the actual scorer at a chart query to the original raw name
matched by the centered query and its original guard. -/
theorem scorer_against_raw (q ordinal J k w r s a b p t d R : PTm n) (top : Bool)
    (hraw : Γ ⊢[PRAAx] RetainedFullReportEvaluatorAgreement.source q ordinal J a b p t d R)
    (hw : Γ ⊢[PRAAx] centeredQuery J a b p t d ≐ atPoint J w top)
    (hrs : Γ ⊢[PRAAx] le r s)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) (succ k)) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (sourceTable q ordinal J k) (atPoint J w top))
      (ap2 RawCharacterStridedName.nameF s (RetainedFullReportEvaluatorAgreement.rawData q ordinal a b p t d R))
      (num 3) (unit r) := by
  let z := centeredQuery J a b p t d
  let f := RetainedTaylorEvaluationName.nameF
  let g := RawCharacterStridedName.nameF
  let x := taylorData q ordinal J a b p t d
  let y := RetainedFullReportEvaluatorAgreement.rawData q ordinal a b p t d R
  let U := ap2 f r x
  let V := ap2 g s y
  have sourceGuard : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q ordinal J z :=
    .andI (Common.pos_of_one_le hraw.andE₁.andE₁)
      (.andI hraw.andE₁.andE₂.andE₁ (.andI (qsub_canonical _ _) hraw.andE₂))
  have agreement := RetainedFullReportEvaluatorAgreement.cross_agreement q ordinal J a b p t d R hraw
  have rawClose : Γ ⊢[PRAAx] distanceBounded U V two (unit r) :=
    distance_two_errors U V _ _ _ (unit_positive r) (unit_positive s) (unit_positive r)
      (le_refl _) (GaussianExponentialReference.unit_monotone hrs) (cross_at f g x y r s agreement)
  have stored := RetainedTaylorEvaluationName.later_observation r (succ k) q ordinal J z sourceGuard hk
  have reading := (RetainedTaylorEvaluationName.scheduled_at q ordinal J (succ k) z).eqTrans
    (evaluate_congr (.eqRefl (sourceTable q ordinal J k)) hw)
  have reTimed := distance_congr reading (RetainedTaylorEvaluationName.sample_at r q ordinal J z).eqSymm
    (.eqRefl _) (.eqRefl _) stored
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ U V _ _ _ (unit_positive r) reTimed rawClose)

/-- The unchanged split tolerance spends at most one unit of the real budget. -/
theorem split_cap_at (q ordinal J k M w : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hw : Γ ⊢[PRAAx] bounded w one one)
    (hm : Γ ⊢[PRAAx] bounded (evaluate (sourceTable q ordinal J k) (atPoint J w top)) M one) :
    let A := entry (block q) ordinal
    Γ ⊢[PRAAx] bounded (evaluate (nonprincipalChart (sndT A) q (fstT A) J k top) w) (one+M) one := by
  intro A
  let z := atPoint J w top
  let S := sourceTable q ordinal J k
  let B := horizon q J (succ k)
  let T := splitStage q J k
  have hs := split_success q ordinal J k hq ho hk
  have htag : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S B ≐ one :=
    (GaussianTaylorSplitCore.returned_status S B T).eqSymm.eqTrans hs
  have room := bounded_radius_mono_one (le_succ_self (QuarticTaylorCoefficientProgram.anchor J))
    (report_anchor_disk J z (query_inside J w top hw))
  have he := scheduled_error q ordinal J k z (Common.pos_of_one_le hq) ho hs room
  have e := distance_congr (.eqRefl (evaluate S z)) (split_chart_value S B T J w top htag).eqSymm
    (.eqRefl _) (.eqRefl _) he
  exact norm_from_distance_same (le_refl one)
    (distance_radius_mono_den (le_refl one) (unit_positive _)
      (distance_symmetric _ _ _ _ (unit_positive _) e)) hm

private theorem subst_diskRadius {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (RetainedHorizontalWideChart.diskRadius : PTm n) = RetainedHorizontalWideChart.diskRadius := by
  simp [RetainedHorizontalWideChart.diskRadius,GaussianRationalTravelScaling.radius,
    GaussianDominantPairAlgebra.radiusPoint,GaussianDominantPairAlgebra.radiusNumerator]

/-- Retiming the scheduled raw table to the returned split preserves the
original circle bound with the explicit one-unit allowance. -/
theorem split_circle_cap (q ordinal J k M : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hm : Γ ⊢[PRAAx] scorerCircleCap q ordinal J k M top) :
    let A := entry (block q) ordinal
    Γ ⊢[PRAAx] unitCircleCap (nonprincipalChart (sndT A) q (fstT A) J k top) (one+M) := by
  intro A
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let w : PTm (n+1) := var 0
  let Δ := (canonical w ⋏ qnormSq w ≐ fraction one one) :: Γ.map Fm.shift
  have q' : Δ ⊢[PRAAx] le one (s q) := (Order.shift_one_le hq).wk
  have o' : Δ ⊢[PRAAx] lt (s ordinal) (count (s q)) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_lt,subst_count] using ho.shift.wk
  have k' : Δ ⊢[PRAAx] le (num 550) (s k) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hk.shift.wk
  have hs : Δ ⊢[PRAAx] bounded (evaluate (sourceTable (s q) (s ordinal) (s J) (s k))
      (atPoint (s J) w top)) (s M) one := by
    have h := Prf.impE hm.allOpen.wk (Prf.hyp0 :
      Δ ⊢[PRAAx] canonical w ⋏ qnormSq w ≐ fraction one one)
    simpa only [s,Syn.shift,subst_sourceTable] using h
  have h := split_cap_at (s q) (s ordinal) (s J) (s k) (s M) w top q' o' k'
    (unit_bounded w (Prf.hyp0 : Δ ⊢[PRAAx] canonical w ⋏ qnormSq w ≐ fraction one one).andE₂) hs
  let A' := entry (block (s q)) (s ordinal)
  have e : s (nonprincipalChart (sndT A) q (fstT A) J k top) =
      nonprincipalChart (sndT A') (s q) (fstT A') (s J) (s k) top := by
    simp only [s,A,A',Syn.shift,nonprincipalChart,RetainedHorizontalChartProduct.splitChart,
      RetainedHorizontalWideChart.chart,GaussianRationalPolynomialDilation.subst_dilated,
      GaussianRationalTranslation.subst_translated,RetainedHorizontalCostDiskMask.subst_center,
      GaussianTaylorSplitCore.subst_returnedPolynomial,GaussianTaylorSplitCore.subst_degree,
      subst_source,QuadraticTaylorSplit.subst_horizon,QuadraticTaylorSplit.subst_splitStage,
      ConciseIPRA.PTm.subst_succ,subst_sndT,subst_fstT,subst_entry,subst_block,subst_diskRadius]
  change Δ ⊢[PRAAx] bounded (evaluate (s (nonprincipalChart (sndT A) q (fstT A) J k top)) w) (s (one+M)) one
  rw [e]
  simpa only [A',s,Syn.shift,PTm.subst_add,one,PTm.subst_succ,PTm.subst_zero] using h

/-- The two boundary caps suffice for the original radius choices and
the passing height mark of the actual generated nonprincipal split. -/
theorem prescribed_nonprincipal_mark (q ordinal J k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k)
    (ht : let A := entry (block q) ordinal
      Γ ⊢[PRAAx] unitCircleCap (nonprincipalChart (sndT A) q (fstT A) J k true)
        (num 200*q*(J+num 8)*(J+num 8)))
    (hb : let A := entry (block q) ordinal
      Γ ⊢[PRAAx] unitCircleCap (nonprincipalChart (sndT A) q (fstT A) J k false)
        (num 200*q*(J+num 8)*(J+num 8))) :
    let A := entry (block q) ordinal
    let R := roots (sndT A) q (fstT A) J k
    let a := radiusMark J R true
    let c := radiusMark J R false
    let b := findMark q J R a c
    Γ ⊢[PRAAx] le b (reportHeightDivisions R) ⋏ eligible q J R a c b :=
  nonprincipal_computed_mark _ q _ J k hq (split_success q ordinal J k hq ho hk)
    (.andI ht (center_lower q ordinal J k true hq ho hk))
    (.andI hb (center_lower q ordinal J k false hq ho hk))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalNonprincipalChart
