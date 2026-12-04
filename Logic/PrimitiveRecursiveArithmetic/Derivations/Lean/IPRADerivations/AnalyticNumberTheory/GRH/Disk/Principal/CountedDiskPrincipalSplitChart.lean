import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalReportMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorSplitValueError

/-! Transport the existing returned principal split to the counted
chart and pay its comparison to the actual scorer schedule. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalSplitChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalReportMargin (CountedMargin separationPrecision)
open CountedDiskPrincipalTaylorChart (chartTable vertexCenter vertexQuery vertex_query_readback vertex_value)
open CountedDiskRetainedTaylorChart (circleRadius chartPoint)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalHorner (evaluate qmul positive_product)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation)
open GaussianRationalTranslation (translated translated_length translation_evaluation evaluate_congr)
open GaussianTaylorSplitCore (returnedPolynomial returned_status returned_monic_length returned_product_evaluation)
open GeneratedVertexNormSamples (principalValue)
open PrincipalRightGridFormula (denominatorT denominator_positive firstT denominator_le_of_active)
open PrincipalTaylorActiveAgreement (sample sampling_denominator)
open PrincipalTaylorCommonCutoff (report_integral_radius)
open PrincipalTaylorPrescribedBudget (majorantBits prescribedStage)
open PrincipalTaylorScheduledTable (scheduledTable scheduled_table_at subst_scheduledTable)
open PrincipalTaylorSplit (source status roots leading)
open QuadraticRightBoxGrid (centeredVertex)
open QuadraticTaylorSplit (horizon splitStage)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RightGridVertexTranslation (centered_vertex_inner_disk)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def splitBuffer (q J t : PTm n) : PTm n :=
  returnedPolynomial (source q J (succ t)) (horizon q J (succ t)) (splitStage q J t)

def splitDegree (q J t : PTm n) : PTm n :=
  GaussianTaylorSplitCore.degree (source q J (succ t)) (horizon q J (succ t))

def reference (q J t c : PTm n) : PTm n :=
  let d := splitDegree q J t
  dilated (translated (splitBuffer q J t) d c) d circleRadius

private theorem source_tag (q J t : PTm n) (hs : Γ ⊢[PRAAx] status q J t ≐ one) :
    Γ ⊢[PRAAx] GaussianTaylorSplitCore.status (source q J (succ t)) (horizon q J (succ t)) ≐ one :=
  (returned_status (source q J (succ t)) (horizon q J (succ t)) (splitStage q J t)).eqSymm.eqTrans hs

theorem reference_length (q J t c : PTm n) :
    Γ ⊢[PRAAx] length (reference q J t c) ≐ succ (splitDegree q J t) :=
  dilated_length _ _ _

/-- Evaluate the exact returned polynomial at the chart's physical query. -/
theorem reference_value (q J t c w : PTm n) (hs : Γ ⊢[PRAAx] status q J t ≐ one) :
    Γ ⊢[PRAAx] evaluate (reference q J t c) w ≐ evaluate (splitBuffer q J t) (chartPoint c w) := by
  let C := splitBuffer q J t
  let d := splitDegree q J t
  have hLen : Γ ⊢[PRAAx] length C ≐ succ d :=
    (GaussianRationalCoefficientScaling.scaled_length _ _).eqTrans
      (returned_monic_length _ _ _ (source_tag q J t hs))
  exact (dilation_evaluation (translated C d c) d circleRadius w (translated_length C d c)).eqTrans
    (translation_evaluation C d c (qmul circleRadius w) hLen)

/-- The reference represents the computed leading coefficient and
the actual returned root packet. -/
theorem reference_product (q J t c w : PTm n) (hs : Γ ⊢[PRAAx] status q J t ≐ one) :
    Γ ⊢[PRAAx] evaluate (reference q J t c) w ≐
      qmul (leading q J t) (GaussianRationalReconstruction.product (roots q J t) (splitDegree q J t) (chartPoint c w)) :=
  (reference_value q J t c w hs).eqTrans
    (returned_product_evaluation _ _ _ _ (source_tag q J t hs))

/-- The splitter's successor source stage is the original scorer stage
at this argument. -/
def reportSplitStage (q J L : PTm n) : PTm n := pred (prescribedStage q J L)

private theorem scorer_stage_readback (q J L : PTm n) :
    Γ ⊢[PRAAx] succ (reportSplitStage q J L) ≐ prescribedStage q J L := by
  have h : Γ ⊢[PRAAx] le one (prescribedStage q J L) := le_trans Common.one_le_two (le_add_right two _)
  exact (Common.pos_of_one_le h).eqSymm

/-- The chosen input to the existing splitter reads the literal
principal scorer source at every centered query. -/
theorem source_value (q J L z : PTm n) :
    Γ ⊢[PRAAx] evaluate (source q J (succ (reportSplitStage q J L))) z ≐
      principalValue q J (prescribedStage q J L) z := by
  let k := prescribedStage q J L
  let t := reportSplitStage q J L
  let B := source q J (succ t)
  have hStage := scorer_stage_readback (Γ := Γ) q J L
  have eB : Γ ⊢[PRAAx] B ≐ scheduledTable q J k := by
    ipra_congr (scheduledTable (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl q,.eqRefl J,hStage] using [B,PrincipalTaylorSplit.source,subst_scheduledTable]
  exact evaluate_congr (eB.eqTrans (scheduled_table_at q J k).eqSymm) (.eqRefl z)

/-- The existing successful split at the preceding stage supplies
the counted reference with the exact scorer comparison budget. -/
theorem vertex_gap (q J L S i j : PTm n)
    (hs : Γ ⊢[PRAAx] status q J (reportSplitStage q J L) ≐ one)
    (hS : Γ ⊢[PRAAx] le one S)
    (hz : Γ ⊢[PRAAx] bounded (centeredVertex J S (J+num 8) i j) (succ (anchor J)) one) :
    let H := J+num 8
    let D := resolutionT q L H
    let k := prescribedStage q J L
    let t := reportSplitStage q J L
    let c := vertexCenter J S H j
    let w := vertexQuery S i
    Γ ⊢[PRAAx] distanceBounded (evaluate (reference q J t c) w) (evaluate (chartTable q J k c) w)
      two (num 16*D) := by
  let H := J+num 8
  let D := resolutionT q L H
  let k := prescribedStage q J L
  let t := reportSplitStage q J L
  let c := vertexCenter J S H j
  let w := vertexQuery S i
  let z := centeredVertex J S H i j
  let A := splitBuffer q J t
  let B := source q J (succ t)
  have hStage := scorer_stage_readback (Γ := Γ) q J L
  have p : Γ ⊢[PRAAx] evaluate (reference q J t c) w ≐ evaluate A z :=
    (reference_value q J t c w hs).eqTrans (evaluate_congr (.eqRefl A) (vertex_query_readback J S H i j hS))
  have v : Γ ⊢[PRAAx] evaluate (chartTable q J k c) w ≐ evaluate B z :=
    (vertex_value q J k S H i j hS).eqTrans
      (source_value q J L z).eqSymm
  have native := PrincipalTaylorSplitValueError.scheduled_error q J t z hs hz
  have hU := unit_positive (Γ := Γ) (succ t)
  have hT : Γ ⊢[PRAAx] le one (num 16*D) :=
    positive_product _ _ (Common.one_le_succ (num 15)) (unit_positive _)
  have scale : Γ ⊢[PRAAx] unit (succ t) ≐ num 8*D :=
    (congrAp2 powF hStage (.eqRefl two)).eqTrans (sampling_denominator q J L)
  have cross : Γ ⊢[PRAAx] le (one*(num 16*D)) (two*unit (succ t)) :=
    le_congr (by ipra_ring) (congrMul (.eqRefl two) scale.eqSymm) (le_refl (two*(num 8*D)))
  exact distance_congr p.eqSymm v.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ hU hT cross (distance_symmetric _ _ _ _ hU native))

/-- The actual returned reference and its finite counted hypotheses
now supply the original left raw margin with no extra comparison input. -/
theorem raw_margin (q J L i j C R d N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hs : Γ ⊢[PRAAx] status q J (reportSplitStage q J L) ≐ one) :
    let H := J+num 8
    let D := resolutionT q L H
    let S := denominatorT q L H D
    (Γ ⊢[PRAAx] le (firstT q L H D) i) →
    (Γ ⊢[PRAAx] le i (two*S)) →
    (Γ ⊢[PRAAx] le j (two*H*S)) →
    CountedMargin Γ (reference q J (reportSplitStage q J L) (vertexCenter J S H j))
      (vertexQuery S i) (majorantBits q J) (separationPrecision L) C R d N →
    let z := centeredVertex J S H i j
    Γ ⊢[PRAAx] lower (sample q J L i S j (S*H) S z) (num 23) (num 16*D) := by
  intro H D S hl hr hj h z
  have hS := denominator_positive q L H D hq (le_trans (Common.one_le_succ (num 7)) hL) (unit_positive _)
  have left : Γ ⊢[PRAAx] le S (num 32*i) := le_trans (denominator_le_of_active q L H D i hl)
    (mul_le_mul_right i (le_of_eq_add (d := num 30) (by ipra_ring)))
  have row : Γ ⊢[PRAAx] two*H*S ≐ two*(H*S) := by ipra_ring
  have top := le_congr (.eqRefl j) row hj
  have right : Γ ⊢[PRAAx] le i (num 4*S) := le_trans hr (le_of_eq_add (d := two*S) (by ipra_ring))
  have inside := equivalent_inner_radius J z (centered_vertex_inner_disk J S H i j hS left right top (le_refl H))
  have hz := bounded_radius_mono_one (le_succ_self (anchor J)) (report_integral_radius J z inside)
  exact CountedDiskPrincipalReportMargin.raw_margin q J L i j _ C R d N hq hL hl hr hj h (vertex_gap q J L S i j hs hS hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalSplitChart
