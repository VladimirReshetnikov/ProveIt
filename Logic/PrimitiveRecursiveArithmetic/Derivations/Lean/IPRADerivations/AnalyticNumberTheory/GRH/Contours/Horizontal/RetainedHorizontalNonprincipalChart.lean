import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedFullReportEvaluatorAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalMarkOfSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalNonprincipalCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorSplitQuotientError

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
  (distance_congr distance_radius_mono_den distance_symmetric norm_from_distance_same)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalMetric (bounded distanceBounded qnormSq)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRationalPowerAlgebra (unit_bounded)
open GeneratedExponentTables (block count subst_block subst_count)
open NonprincipalExponentTaylorSplit (source roots subst_source)
open QuadraticTaylorSplit (horizon splitStage)
open RetainedHorizontalChartProduct (binSplitChart subst_binSplitChart bin_split_chart_value)
open RetainedHorizontalMarkOfSplit (nonprincipalChart nonprincipal_computed_mark)
open RetainedHorizontalMarkSearch (eligible findMark)
open RetainedHorizontalNonprincipalCenter (center_lower split_success)
open RetainedHorizontalWideChart (atPoint binAtPoint bin_query_inside)
open RetainedLocalEvaluatorAgreement (centeredQuery)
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

/-- Compare the scheduled scorer at an exact retained query to the original raw name. -/
theorem scorer_against_raw_at (q ordinal J k z r s a b p t d R : PTm n)
    (hraw : Γ ⊢[PRAAx] RetainedFullReportEvaluatorAgreement.source q ordinal J a b p t d R)
    (hw : Γ ⊢[PRAAx] centeredQuery J a b p t d ≐ z)
    (hrs : Γ ⊢[PRAAx] le r s)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) (succ k)) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (sourceTable q ordinal J k) z)
      (ap2 RawCharacterStridedName.nameF s (RetainedFullReportEvaluatorAgreement.rawData q ordinal a b p t d R))
      (num 3) (unit r) := by
  let w := centeredQuery J a b p t d
  have sourceGuard := RetainedFullReportEvaluatorAgreement.taylor_source q ordinal J a b p t d R hraw
  have agreement := RetainedFullReportEvaluatorAgreement.cross_agreement q ordinal J a b p t d R hraw
  have error := RetainedFullReportEvaluatorAgreement.scheduled_against_raw r s q ordinal J (succ k) w _
    sourceGuard agreement hrs hk
  have reading := (RetainedTaylorEvaluationName.scheduled_at q ordinal J (succ k) w).eqTrans
    (evaluate_congr (.eqRefl (sourceTable q ordinal J k)) hw)
  exact distance_congr reading (.eqRefl _) (.eqRefl _) (.eqRefl _) error

/-- Compare the actual scorer at a chart query to the original raw name
matched by the centered query and its original guard. -/
theorem scorer_against_raw (q ordinal J k w r s a b p t d R : PTm n) (top : Bool)
    (hraw : Γ ⊢[PRAAx] RetainedFullReportEvaluatorAgreement.source q ordinal J a b p t d R)
    (hw : Γ ⊢[PRAAx] centeredQuery J a b p t d ≐ atPoint J w top)
    (hrs : Γ ⊢[PRAAx] le r s)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) (succ k)) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (sourceTable q ordinal J k) (atPoint J w top))
      (ap2 RawCharacterStridedName.nameF s (RetainedFullReportEvaluatorAgreement.rawData q ordinal a b p t d R))
      (num 3) (unit r) :=
  scorer_against_raw_at q ordinal J k (atPoint J w top) r s a b p t d R hraw hw hrs hk

/-- The original returned nonprincipal split on a signed bin of report J. -/
def nonprincipalBinChart (C q h J j k : PTm n) (top : Bool) : PTm n :=
  binSplitChart (source C q h J (succ k)) (horizon q J (succ k)) (splitStage q J k) J j top

ipra_subst nonprincipalBinChart [subst_binSplitChart,subst_source,QuadraticTaylorSplit.subst_horizon,
  QuadraticTaylorSplit.subst_splitStage]

/-- The original scheduled scorer evaluated along the local signed bin. -/
def binScorerCircleCap (q ordinal J j k M : PTm n) (top : Bool) : Fm PTm n :=
  .all ((canonical (var 0) ⋏ qnormSq (var 0) ≐ fraction one one) ⟶
    bounded (evaluate (Syn.shift (sourceTable q ordinal J k)) (binAtPoint (Syn.shift J) (Syn.shift j) (var 0) top))
      (Syn.shift M) one)

/-- The unchanged split tolerance spends at most one unit of the real budget. -/
theorem bin_split_cap_at (q ordinal J j k M w : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hw : Γ ⊢[PRAAx] bounded w one one)
    (hm : Γ ⊢[PRAAx] bounded (evaluate (sourceTable q ordinal J k) (binAtPoint J j w top)) M one) :
    let A := entry (block q) ordinal
    Γ ⊢[PRAAx] bounded (evaluate (nonprincipalBinChart (sndT A) q (fstT A) J j k top) w) (one+M) one := by
  intro A
  let z := binAtPoint J j w top
  let S := sourceTable q ordinal J k
  let B := horizon q J (succ k)
  let T := splitStage q J k
  have hs := split_success q ordinal J k hq ho hk
  have htag : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S B ≐ one :=
    (GaussianTaylorSplitCore.returned_status S B T).eqSymm.eqTrans hs
  have room := bounded_radius_mono_one (le_succ_self (QuarticTaylorCoefficientProgram.anchor J))
    (report_anchor_disk J z (bin_query_inside J j w top hj hw))
  have he := scheduled_error q ordinal J k z (Common.pos_of_one_le hq) ho hs room
  have e := distance_congr (.eqRefl (evaluate S z)) (bin_split_chart_value S B T J j w top htag).eqSymm
    (.eqRefl _) (.eqRefl _) he
  exact norm_from_distance_same (le_refl one)
    (distance_radius_mono_den (le_refl one) (unit_positive _)
      (distance_symmetric _ _ _ _ (unit_positive _) e)) hm

theorem split_cap_at (q ordinal J k M w : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hw : Γ ⊢[PRAAx] bounded w one one)
    (hm : Γ ⊢[PRAAx] bounded (evaluate (sourceTable q ordinal J k) (atPoint J w top)) M one) :
    let A := entry (block q) ordinal
    Γ ⊢[PRAAx] bounded (evaluate (nonprincipalChart (sndT A) q (fstT A) J k top) w) (one+M) one :=
  bin_split_cap_at q ordinal J J k M w top (le_refl J) hq ho hk hw hm

/-- Retiming the scheduled raw table to the returned split preserves the
original circle bound with the explicit one-unit allowance. -/
theorem bin_split_circle_cap (q ordinal J j k M : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hm : Γ ⊢[PRAAx] binScorerCircleCap q ordinal J j k M top) :
    let A := entry (block q) ordinal
    Γ ⊢[PRAAx] unitCircleCap (nonprincipalBinChart (sndT A) q (fstT A) J j k top) (one+M) := by
  intro A
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let w : PTm (n+1) := var 0
  let Δ := (canonical w ⋏ qnormSq w ≐ fraction one one) :: Γ.map Fm.shift
  have j' : Δ ⊢[PRAAx] le (s j) (s J) := (Order.shift_le hj).wk
  have q' : Δ ⊢[PRAAx] le one (s q) := (Order.shift_one_le hq).wk
  have o' : Δ ⊢[PRAAx] lt (s ordinal) (count (s q)) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_lt,subst_count] using ho.shift.wk
  have k' : Δ ⊢[PRAAx] le (num 550) (s k) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hk.shift.wk
  have hs : Δ ⊢[PRAAx] bounded (evaluate (sourceTable (s q) (s ordinal) (s J) (s k))
      (binAtPoint (s J) (s j) w top)) (s M) one := by
    have h := Prf.impE hm.allOpen.wk (Prf.hyp0 :
      Δ ⊢[PRAAx] canonical w ⋏ qnormSq w ≐ fraction one one)
    simpa only [s,Syn.shift,subst_sourceTable] using h
  have h := bin_split_cap_at (s q) (s ordinal) (s J) (s j) (s k) (s M) w top j' q' o' k'
    (unit_bounded w (Prf.hyp0 : Δ ⊢[PRAAx] canonical w ⋏ qnormSq w ≐ fraction one one).andE₂) hs
  change Δ ⊢[PRAAx] bounded (evaluate (s (nonprincipalBinChart (sndT A) q (fstT A) J j k top)) w) (s (one+M)) one
  simpa only [A,s,Syn.shift,subst_nonprincipalBinChart,subst_entry,subst_block,subst_fstT,subst_sndT,
    PTm.subst_add,one,PTm.subst_succ,PTm.subst_zero] using h

theorem split_circle_cap (q ordinal J k M : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hm : Γ ⊢[PRAAx] scorerCircleCap q ordinal J k M top) :
    let A := entry (block q) ordinal
    Γ ⊢[PRAAx] unitCircleCap (nonprincipalChart (sndT A) q (fstT A) J k top) (one+M) :=
  bin_split_circle_cap q ordinal J J k M top (le_refl J) hq ho hk hm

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
