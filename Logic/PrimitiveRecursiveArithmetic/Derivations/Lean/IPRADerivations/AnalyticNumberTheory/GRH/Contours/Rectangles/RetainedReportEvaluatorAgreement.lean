import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedWideEvaluatorAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorOuterCutoffTail

/-!
# Agreement of the original retained evaluators on the report disk

The original Taylor stage and a common geometric prefix suffice up to
the report's entire inner disk. The Taylor suffix uses character
cancellation, paying the literal root-table mean at the same clocks.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportEvaluatorAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalMetric (bounded distanceBounded qsub_canonical subst_bounded)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNamedDiagonalRate (diagonalRate cross_of_diagonal_rate)
open NonprincipalTaylorCoefficientProgram (cutoff)
open QuarticTaylorBudgets (coefficientPrecisionFor termCountFor termCountFor_positive)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open RetainedTaylorDegreeBudget
  (innerNumerator outerNumerator subst_innerNumerator blockSize radius_numerators)
open RetainedLocalEvaluatorAgreement
  (centeredQuery subst_centeredQuery rawData subst_rawData taylorData subst_taylorData)
open RetainedLocalComparisonSchedule
  (scale degreeStage scale_lower outerShell outerRadius outerPrecision suffixPrecision outer_bounds outer_mean_guards)
open RetainedWideEvaluatorAgreement (rowInputs weight_rows_at_anchor_radius)
open RetainedExponentialFoldComparison
  (comparisonCostWithTail prefixComparisonCost taylorPrefixDistance observation_against_taylor_of_prefix)
open RetainedTaylorCommonSampling (logClock rootClock)
open RetainedOuterWindowRootBudget (meanPrecision)
open RetainedTaylorOuterSuffix (suffixCost)
open RawCharacterPrunedSampling (shortCutoff)
open RawCharacterCommonTaylorRow (observationClockAtRadius)
open RawCharacterRealWeightAgreement (rawClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (q ordinal J a b tpos tneg den R : PTm n) : Fm PTm n :=
  RawCharacterCauchyName.source q ordinal a b tpos tneg den R ⋏
    bounded (centeredQuery J a b tpos tneg den) (innerNumerator J) (num 128)

ipra_subst source [RawCharacterCauchyName.subst_source]

def comparisonCost (q J R : PTm n) : PTm n :=
  comparisonCostWithTail q R (num 15) (suffixCost q J)

ipra_subst comparisonCost [comparisonCostWithTail,prefixComparisonCost,suffixCost,
  RawCharacterPrunedSampling.comparisonCost,RawCharacterCofinalTail.subst_cost,
  RawCharacterPrecision.subst_rowCost,RawCharacterWeightPrecision.subst_rowWeightCost,
  RetainedTaylorCommonSampling.errorCost,CharacterRootPhaseCutoffs.productBudget,
  pw,subst_ap2,one,two]

private theorem taylor_source (q ordinal J a b tpos tneg den R : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal J a b tpos tneg den R) :
    Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q ordinal J (centeredQuery J a b tpos tneg den) :=
  .andI (Common.pos_of_one_le h.andE₁.andE₁)
    (.andI h.andE₁.andE₂.andE₁ (.andI (qsub_canonical _ _) h.andE₂))

private theorem outer_and_integral_radius (J z : PTm n)
    (h : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128)) :
    Γ ⊢[PRAAx] bounded z (outerNumerator J) (num 128) ⋏ bounded z (anchor J) one := by
  have h128 : Γ ⊢[PRAAx] le one (num 128) := Common.one_le_succ (num 127)
  have hl : Γ ⊢[PRAAx] le (innerNumerator J) (outerNumerator J) := le_succ_self _
  have h1 := bounded_radius_mono _ _ _ _ _ h128 h128 (mul_le_mul_right (num 128) hl) h
  have eqBlock : Γ ⊢[PRAAx] blockSize J ≐ anchor J*num 128 :=
    (congrMul (pw_numeral 2 7) (.eqRefl _)).eqTrans (mul_comm _ _)
  have cap : Γ ⊢[PRAAx] le (outerNumerator J*one) (anchor J*num 128) :=
    le_congr (Common.mul_one_right _).eqSymm eqBlock (radius_numerators J).andE₂.andE₁
  exact .andI h1 (bounded_radius_mono _ _ _ _ _ h128 (le_refl one) cap h1)

/-- Common raw weight clock used for the full inner-disk comparison. -/
def prefixWeightClock (q J b s R : PTm n) : PTm n :=
  let k := degreeStage q J s R
  let P := outerPrecision q J s R
  P+rawClock (observationClockAtRadius P (outerRadius q J s R) (anchor J) (termCountFor q J k)) b

/-- The common Taylor receiver uses the literal raw prefix at the common
root and weight clocks. It applies to any raw name that reaches that prefix. -/
theorem same_precision_of_raw_prefix (q ordinal J a b tpos tneg den R s rawSample Rcost : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (GeneratedExponentTables.count q))
    (hb : Γ ⊢[PRAAx] le one b) (hDen : Γ ⊢[PRAAx] le one den)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b tpos tneg den) (innerNumerator J) (num 128))
    (clocks : RetainedLocalComparisonSchedule.OuterBounds Γ q J s R)
    (hRawPrefix : Γ ⊢[PRAAx] distanceBounded rawSample
      (RawCharacterPrunedSampling.shortPrefix (shortCutoff q (outerShell q J s R)) q ordinal
        (rootClock q J (degreeStage q J s R)) (prefixWeightClock q J b s R) (outerPrecision q J s R)
        a b tpos tneg den) Rcost (unit s)) :
    Γ ⊢[PRAAx] distanceBounded rawSample
      (ap2 RetainedTaylorEvaluationName.nameF s (taylorData q ordinal J a b tpos tneg den))
      (prefixComparisonCost Rcost (num 15) (suffixCost q J)) (unit s) := by
  let k := degreeStage q J s R
  let t := outerShell q J s R
  let H := shortCutoff q t
  let z := centeredQuery J a b tpos tneg den
  let B := outerRadius q J s R
  let A := anchor J
  let P := outerPrecision q J s R
  let M := termCountFor q J k
  let j := logClock q J k
  let K := prefixWeightClock q J b s R
  let r := suffixPrecision q J s R
  let N := cutoff q J (coefficientPrecisionFor q J k)
  let v := meanPrecision N r
  have hRad := outer_and_integral_radius J z hz
  have hTaylor : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q ordinal J z :=
    .andI (Common.pos_of_one_le hq) (.andI ho (.andI (qsub_canonical _ _) hz))
  have mean := outer_mean_guards q J s R hq clocks.taylorCutoff
  have hInputs : Γ ⊢[PRAAx] rowInputs H B M P K b den j A :=
    .andI clocks.cap (.andI (termCountFor_positive q J k)
      (.andI hb (.andI hDen
        (.andI (le_add_left _ P) (.andI clocks.mesh clocks.factorial)))))
  have hphase : Γ ⊢[PRAAx] le (CharacterRootPhaseCutoffs.phasePrecisionFloor s) (RetainedTaylorEvaluationName.clock s) :=
    le_of_eq_add (d := num 17) (by unfold RetainedTaylorEvaluationName.clock CharacterRootPhaseCutoffs.phasePrecisionFloor; ipra_ring)
  have fold : Γ ⊢[PRAAx] taylorPrefixDistance q ordinal J s k H z (suffixCost q J) :=
    RetainedTaylorOuterCutoffTail.scheduled_short_cutoff_sampling q ordinal J k s z (unit (two*t)) r v
      hTaylor.andE₁ hTaylor.andE₂.andE₁ (le_trans hphase clocks.taylorStage)
      hTaylor.andE₂.andE₂.andE₁ hRad.andE₁ clocks.taylorCutoff clocks.suffix
      mean.andE₁ mean.andE₂ clocks.suffixPayment
  exact observation_against_taylor_of_prefix q ordinal J s k H z K P a b tpos tneg den rawSample Rcost (num 15) (suffixCost q J)
    hTaylor clocks.taylorStage hRawPrefix fold
    (weight_rows_at_anchor_radius H B M P K j J a b tpos tneg den hInputs hRad.andE₂)

theorem same_precision (q ordinal J a b tpos tneg den R s : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal J a b tpos tneg den R) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 RawCharacterGrowingWeightName.nameF s (rawData q ordinal a b tpos tneg den R))
      (ap2 RetainedTaylorEvaluationName.nameF s (taylorData q ordinal J a b tpos tneg den))
      (comparisonCost q J R) (unit s) := by
  let u := scale q J s R
  let t := outerShell q J s R
  let k := degreeStage q J s R
  let P := outerPrecision q J s R
  let K := prefixWeightClock q J b s R
  have hRaw := h.andE₁
  have lo := scale_lower (Γ := Γ) q J s R
  have hDegree : Γ ⊢[PRAAx] le (termCountFor q J k) (unit (num 21*u)) :=
    RetainedLocalTermCountBound.term_count_upper q J u lo.andE₁ lo.andE₂.andE₁ lo.andE₂.andE₂.andE₁
  have clocks := outer_bounds q J s R hRaw.andE₁ hDegree
  have hK : Γ ⊢[PRAAx] le P K := le_add_right _ _
  have raw := RawCharacterPrunedSampling.name_against_prefix s t q ordinal (rootClock q J k) K P a b tpos tneg den R
    hRaw clocks.rawCutoff clocks.start clocks.root hK (le_refl P)
  exact same_precision_of_raw_prefix q ordinal J a b tpos tneg den R s _ _
    hRaw.andE₁ hRaw.andE₂.andE₁ hRaw.andE₂.andE₂.andE₁ hRaw.andE₂.andE₂.andE₂.andE₂.andE₁
    h.andE₂ clocks raw

/-- The original evaluators agree at independent precisions throughout the
report inner disk for every admissible rational raw query. -/
theorem cross_agreement (q ordinal J a b tpos tneg den R : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal J a b tpos tneg den R) :
    Γ ⊢[PRAAx] crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterGrowingWeightName.nameF
      (taylorData q ordinal J a b tpos tneg den) (rawData q ordinal a b tpos tneg den R) := by
  let z := centeredQuery J a b tpos tneg den
  let f := RetainedTaylorEvaluationName.nameF
  let g := RawCharacterGrowingWeightName.nameF
  let x := taylorData q ordinal J a b tpos tneg den
  let y := rawData q ordinal a b tpos tneg den R
  have cf := RetainedTaylorEvaluationName.name_pointCN q ordinal J z (taylor_source q ordinal J a b tpos tneg den R h)
  have cg := RawCharacterGrowingWeightName.name_pointCN q ordinal a b tpos tneg den R h.andE₁
  have diagonal : Γ ⊢[PRAAx] diagonalRate f g x y (comparisonCost q J R) := by
    refine .allI ?_
    let sh (v : PTm n) := Syn.shift v
    have hs : Γ.map Fm.shift ⊢[PRAAx] source (sh q) (sh ordinal) (sh J) (sh a) (sh b)
        (sh tpos) (sh tneg) (sh den) (sh R) := by
      simpa only [sh,Fm.shift,Syn.shift,subst_source] using h.shift
    simpa only [diagonalRate,f,g,x,y,sh,Syn.shift,subst_taylorData,subst_rawData,subst_comparisonCost] using
      distance_symmetric _ _ _ _ (unit_positive (var 0))
        (same_precision (sh q) (sh ordinal) (sh J) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh R) (var 0) hs)
  exact cross_of_diagonal_rate f g x y (comparisonCost q J R) cf cg diagonal

theorem agreement_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (source (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) ⟶
      crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterGrowingWeightName.nameF
        (taylorData (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7))
        (rawData (var 0) (var 1) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8))) :=
  closeUniv 9 (.impI (cross_agreement _ _ _ _ _ _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportEvaluatorAgreement
