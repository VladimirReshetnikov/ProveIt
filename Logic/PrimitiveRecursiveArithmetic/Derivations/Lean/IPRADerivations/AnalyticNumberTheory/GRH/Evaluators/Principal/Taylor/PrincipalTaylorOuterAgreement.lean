import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCommonCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorOuterRows
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorSharedObservation

/-! The original scheduled principal Horner observation agrees with
the literal corrected raw prefix at the explicit larger geometric
cutoff and the common harmonic clock. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorOuterAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono distance_radius_mono_den distance_triangle_same distance_symmetric)
open PrincipalTaylorOuterRows (samplingClock rawClockAtStage rawSamplingClock rows_with_guards)
open PrincipalTaylorCommonCutoff
  (cutoffCost cutoffCostAt table_cutoff_distance table_cutoff_distance_at report_integral_radius report_integral_radius_at)
open NonprincipalOuterGainDyadicRate (blockWidth)
open NonprincipalTaylorWideWeight (radiusNumeratorAt)
open RetainedTaylorWideCutoffTail (reducedAnchor)
open PrincipalTaylorCommonClock (retimingCost)
open PrincipalTaylorCommonPoleTable (table commonClock scheduled_retimed_error atSchedule)
open PrincipalTaylorSharedObservation (rawCorrected rowCost raw_against_shared_table)
open RawCharacterCommonTaylorRow (meshPrecisionAtRadius)
open RetainedLocalComparisonSchedule (degreeStage outerShell outerRadius outerPrecision suffixPrecision principal_outer_window scale scale_lower outer_bounds)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedTaylorDegreeBudget (innerNumerator)
open RawCharacterPrunedSampling (shortCutoff inputPrecision)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (coefficientPrecisionFor termCountFor termCountFor_positive)
open PrincipalTaylorCoefficientProgram (cutoff)
open GeneratedVertexNormSamples (principalValue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def prefixCost (A : PTm n) : PTm n := (monus A one+A+one)*num 15

def comparisonCost (q A : PTm n) : PTm n := prefixCost A+(cutoffCost q A+(retimingCost A+one))

private theorem raw_against_paid_prefix (q J s k H B a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hzA : Γ ⊢[PRAAx] bounded (centeredQuery J a b tpos tneg den) (anchor J) one)
    (hH : Γ ⊢[PRAAx] le one H) (hcap : Γ ⊢[PRAAx] le H (unit B))
    (hmesh : Γ ⊢[PRAAx] le (meshPrecisionAtRadius (inputPrecision s H) B (anchor J)) (commonClock q J k))
    (hdegree : Γ ⊢[PRAAx] le (inputPrecision s H+one+num 4*(B*anchor J)) (pred (termCountFor q J k))) :
    let A := anchor J
    let P := inputPrecision s H
    let K := samplingClock q J k B P b
    let z := centeredQuery J a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (rawCorrected H q K P a b tpos tneg den A z)
      (evaluate (table q H (commonClock q J k) A (pred (termCountFor q J k))) z) (prefixCost A) (unit s) := by
  let A := anchor J
  let P := inputPrecision s H
  let K := samplingClock q J k B P b
  let z := centeredQuery J a b tpos tneg den
  let j := commonClock q J k
  let M := termCountFor q J k
  let d := pred M
  let U := unit s
  have hU := unit_positive (Γ := Γ) s
  have hd : Γ ⊢[PRAAx] le one d :=
    le_trans (le_trans (le_add_left one P) (le_add_right (P+one) _)) hdegree
  have rows := rows_with_guards q J k H B P a b tpos tneg den hb hden hzA hcap hmesh hdegree
  have raw := raw_against_shared_table H q K P a b tpos tneg den A j d z A (num 15) (unit P)
    (Common.pos_of_one_le hq) hH hd (unit_positive P) hzA rows.andE₁ rows.andE₂
  have binary : Γ ⊢[PRAAx] le (H*U) (unit P) :=
    le_congr (.eqRefl _) ((pw_add two s (GaussianRootSchedule.binaryLength H)).eqTrans (mul_comm _ _)).eqSymm
      (mul_le_mul_right U (GaussianRootSchedule.binary_length_correct H).andE₁)
  have pay : Γ ⊢[PRAAx] le (rowCost H A A (num 15)*U) (prefixCost A*unit P) :=
    le_congr (by unfold rowCost prefixCost; ipra_ring) (.eqRefl _) (mul_le_mul_left (prefixCost A) binary)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive P) hU pay raw

private theorem cutoff_to_schedule (q J k H z C s : PTm n)
    (hcut : Γ ⊢[PRAAx] le H (cutoff J (coefficientPrecisionFor q J k)))
    (shorten :
      let A := anchor J
      let j := commonClock q J k
      let d := pred (termCountFor q J k)
      let N := cutoff J (coefficientPrecisionFor q J k)
      Γ ⊢[PRAAx] distanceBounded (evaluate (table q (H+monus N H) j A d) z)
        (evaluate (table q H j A d) z) C (unit s)) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (table q H (commonClock q J k) (anchor J) (pred (termCountFor q J k))) z)
      (evaluate (atSchedule q J k) z) C (unit s) := by
  let A := anchor J
  let j := commonClock q J k
  let d := pred (termCountFor q J k)
  let N := cutoff J (coefficientPrecisionFor q J k)
  let L := monus N H
  let U := unit s
  have hU := unit_positive (Γ := Γ) s
  have length : Γ ⊢[PRAAx] N ≐ H+L := eq_add_of_le hcut
  have eval_eq : Γ ⊢[PRAAx] evaluate (table q (H+L) j A d) z ≐ evaluate (table q N j A d) z := by
    ipra_congr (evaluate (table (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) : PTm 6)
      with [.eqRefl _,length.eqSymm,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _]
  exact distance_symmetric _ _ _ _ hU (distance_congr eval_eq (.eqRefl _) (.eqRefl _) (.eqRefl _) shorten)

/-- The finite comparison works for any aligned window whose numerical
row, tail and original-schedule guards have been paid. -/
theorem against_paid_window (q J s k H B r a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b tpos tneg den) (innerNumerator J) (num 128))
    (hH : Γ ⊢[PRAAx] le one H) (hcap : Γ ⊢[PRAAx] le H (unit B))
    (hcut : Γ ⊢[PRAAx] le H (cutoff J (coefficientPrecisionFor q J k)))
    (hmesh : Γ ⊢[PRAAx] le (meshPrecisionAtRadius (inputPrecision s H) B (anchor J)) (commonClock q J k))
    (hdegree : Γ ⊢[PRAAx] le (inputPrecision s H+one+num 4*(B*anchor J)) (pred (termCountFor q J k)))
    (hTail : Γ ⊢[PRAAx] le (unit (num 257*r)) H)
    (hSum : Γ ⊢[PRAAx] le (termCountFor q J k*unit s) (unit r))
    (hs : Γ ⊢[PRAAx] le s (succ k)) :
    let A := anchor J
    let P := inputPrecision s H
    let K := samplingClock q J k B P b
    let z := centeredQuery J a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (rawCorrected H q K P a b tpos tneg den A z)
      (principalValue q J k z) (comparisonCost q A) (unit s) := by
  let A := anchor J
  let z := centeredQuery J a b tpos tneg den
  let j := commonClock q J k
  let M := termCountFor q J k
  let d := pred M
  let N := cutoff J (coefficientPrecisionFor q J k)
  let L := monus N H
  let U := unit s
  have hU := unit_positive (Γ := Γ) s
  have hzA := report_integral_radius J z hz
  have hc : Γ ⊢[PRAAx] GaussianRationalHorner.canonical z := GaussianRationalMetric.qsub_canonical _ _
  have d_as : Γ ⊢[PRAAx] M ≐ succ d := Common.pos_of_one_le (termCountFor_positive q J k)
  have first := raw_against_paid_prefix q J s k H B a b tpos tneg den hq hb hden hzA hH hcap hmesh hdegree
  have shorten := table_cutoff_distance q H L j J z d r s hq hc hz hTail
    (le_congr (congrMul d_as (.eqRefl _) ) (.eqRefl _) hSum)
  have second := cutoff_to_schedule q J k H z (cutoffCost q A) s hcut shorten
  have third := distance_radius_mono_den hU (GaussianExponentialReference.unit_monotone hs)
    (scheduled_retimed_error q J k z hq (GaussianCoefficientNameBounds.bounded_radius_mono_one (le_succ_self A) hzA))
  exact distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU first (distance_triangle_same _ _ _ _ _ _ hU second third))

/-- With the active-radius tail, the expensive prefix and cutoff
comparisons run at their own precision against the common-clock table. -/
theorem against_active_window (q J s k H B r a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b tpos tneg den)
      (radiusNumeratorAt 3 (succ (succ (reducedAnchor J)))) (num 4))
    (hH : Γ ⊢[PRAAx] le one H) (hcap : Γ ⊢[PRAAx] le H (unit B))
    (hcut : Γ ⊢[PRAAx] le H (cutoff J (coefficientPrecisionFor q J k)))
    (hmesh : Γ ⊢[PRAAx] le (meshPrecisionAtRadius (inputPrecision s H) B (anchor J)) (commonClock q J k))
    (hdegree : Γ ⊢[PRAAx] le (inputPrecision s H+one+num 4*(B*anchor J)) (pred (termCountFor q J k)))
    (hTail : Γ ⊢[PRAAx] le (unit (num 9*r)) H)
    (hSum : Γ ⊢[PRAAx] le (termCountFor q J k*unit s) (unit r)) :
    let A := anchor J
    let P := inputPrecision s H
    let K := samplingClock q J k B P b
    let z := centeredQuery J a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (rawCorrected H q K P a b tpos tneg den A z)
      (evaluate (atSchedule q J k) z) (comparisonCost q A) (unit s) := by
  let A := anchor J
  let z := centeredQuery J a b tpos tneg den
  let j := commonClock q J k
  let M := termCountFor q J k
  let d := pred M
  let N := cutoff J (coefficientPrecisionFor q J k)
  let L := monus N H
  let U := unit s
  have hU := unit_positive (Γ := Γ) s
  have hzA := report_integral_radius_at 3 J z hz
  have hc : Γ ⊢[PRAAx] GaussianRationalHorner.canonical z := GaussianRationalMetric.qsub_canonical _ _
  have d_as : Γ ⊢[PRAAx] M ≐ succ d := Common.pos_of_one_le (termCountFor_positive q J k)
  have first := raw_against_paid_prefix q J s k H B a b tpos tneg den hq hb hden hzA hH hcap hmesh hdegree
  have tail : Γ ⊢[PRAAx] le (unit (blockWidth 3*r)) H :=
    le_congr (congrAp2 powF (by change Γ ⊢[PRAAx] num 9*r ≐ succ (two*succ (num 3))*r; ipra_ring)
      (.eqRefl two)) (.eqRefl _) hTail
  have shorten := table_cutoff_distance_at 3 q H L j J z d r s (Common.one_le_succ two) hq hc hz tail
    (le_congr (congrMul d_as (.eqRefl _) ) (.eqRefl _) hSum)
  have second := cutoff_to_schedule q J k H z (cutoffCostAt 3 q A) s hcut shorten
  have cost : Γ ⊢[PRAAx] le (prefixCost A+cutoffCostAt 3 q A) (comparisonCost q A) := by
    unfold comparisonCost cutoffCost cutoffCostAt
    change Γ ⊢[PRAAx] le (prefixCost A+((A+A)*(two*(q*two)*(num 18*A)+two*(q*two))+
      ((num 4*succ (two*succ (num 3)))*A*A+num 4*A)))
      (prefixCost A+((A+A)*(two*(q*two)*(num 514*A)+two*(q*two))+(num 1028*A*A+num 4*A)+(retimingCost A+one)))
    ipra_le 3968*sl (zero_le (q*A*A)) + 992*sl (zero_le (A*A)) + sl (zero_le (retimingCost A+one))
  exact GaussianRationalDistanceOrder.distance_radius_mono_same hU cost
    (distance_triangle_same _ _ _ _ _ _ hU first second)

/-- Compare the common geometric prefix with the literal report
value at any stage in the dyadic window. -/
theorem against_stage (q J s R k a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b tpos tneg den) (innerNumerator J) (num 128))
    (hlo : Γ ⊢[PRAAx] le (degreeStage q J s R) k)
    (hhi : Γ ⊢[PRAAx] le k (unit (succ (scale q J s R)))) :
    let A := anchor J
    let H := shortCutoff q (outerShell q J s R)
    let K := rawClockAtStage q J s R k b
    let P := outerPrecision q J s R
    let z := centeredQuery J a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (rawCorrected H q K P a b tpos tneg den A z)
      (principalValue q J k z) (comparisonCost q A) (unit s) := by
  let u := scale q J s R
  have lo := scale_lower (Γ := Γ) q J s R
  have hM := RetainedLocalTermCountBound.term_count_upper q J u lo.andE₁ lo.andE₂.andE₁ lo.andE₂.andE₂.andE₁
  have outer := outer_bounds q J s R hq hM
  have principal := principal_outer_window q J s R k hq hlo hhi
  have hs : Γ ⊢[PRAAx] le s (succ k) :=
    le_trans (le_add_right s (num 543)) (le_trans outer.taylorStage (le_trans hlo (le_succ_self k)))
  exact against_paid_window q J s k (shortCutoff q (outerShell q J s R)) (outerRadius q J s R) (suffixPrecision q J s R)
    a b tpos tneg den hq hb hden hz (Common.one_le_mul _ _ hq (unit_positive _)) outer.cap principal.andE₁
    principal.andE₂.andE₁ principal.andE₂.andE₂.andE₁ principal.andE₂.andE₂.andE₂.andE₁ principal.andE₂.andE₂.andE₂.andE₂ hs

/-- At the computed later original report stage, both the raw-prefix
comparison and the scheduled Taylor retiming are certified in iPRA. -/
theorem against_later_original (q J s R a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b tpos tneg den) (innerNumerator J) (num 128)) :
    let A := anchor J
    let k := degreeStage q J s R
    let H := shortCutoff q (outerShell q J s R)
    let K := rawSamplingClock q J s R b
    let P := outerPrecision q J s R
    let z := centeredQuery J a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (rawCorrected H q K P a b tpos tneg den A z)
      (principalValue q J k z) (comparisonCost q A) (unit s) :=
  against_stage q J s R (degreeStage q J s R) a b tpos tneg den hq hb hden hz
    (le_refl _) (GaussianExponentialReference.unit_monotone (le_succ_self _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorOuterAgreement
