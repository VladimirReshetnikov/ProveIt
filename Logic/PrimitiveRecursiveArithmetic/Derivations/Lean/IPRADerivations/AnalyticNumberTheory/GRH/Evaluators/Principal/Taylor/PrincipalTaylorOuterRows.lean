import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedWideEvaluatorAgreement

/-! The explicit larger geometric schedule supplies both adjacent
principal row comparisons at the single original common log clock. -/

set_option autoImplicit false
set_option maxHeartbeats 140000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorOuterRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (bounded)
open RetainedLocalComparisonSchedule
  (degreeStage outerShell outerRadius outerPrecision outer_bounds scale scale_lower principal_outer_window)
open RawCharacterPrunedSampling (shortCutoff)
open RawCharacterCommonTaylorRow (meshPrecisionAtRadius observationClockAtRadius)
open RetainedWideEvaluatorAgreement (rowInputs weight_rows_at_anchor_radius)
open RawCharacterRealWeightAgreement (rawClock)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedExponentialFoldComparison (weightRows)
open PrincipalTaylorCommonPoleTable (commonClock)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (termCountFor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def samplingClock (q J k B P b : PTm n) : PTm n :=
  rawClock (observationClockAtRadius P B (anchor J) (termCountFor q J k)) b

def rawClockAtStage (q J s R k b : PTm n) : PTm n :=
  samplingClock q J k (outerRadius q J s R) (outerPrecision q J s R) b

def rawSamplingClock (q J s R b : PTm n) : PTm n := rawClockAtStage q J s R (degreeStage q J s R) b

private theorem raw_clock_mono (b : PTm n) {p q : PTm n} (h : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] le (rawClock p b) (rawClock q b) :=
  add_le_add_right _ (Order.succ_le_succ (mul_le_mul_right b h))

/-- The finite sample comparisons require only the radius, mesh and
adjacent-degree estimates for the actual scheduled stage. -/
theorem rows_with_guards (q J k H B P a b tpos tneg den : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b tpos tneg den) (anchor J) one)
    (hcap : Γ ⊢[PRAAx] le H (unit B))
    (hmesh : Γ ⊢[PRAAx] le (meshPrecisionAtRadius P B (anchor J)) (commonClock q J k))
    (hd : Γ ⊢[PRAAx] le (P+one+num 4*(B*anchor J)) (pred (termCountFor q J k))) :
    let K := samplingClock q J k B P b
    let A := anchor J
    let j := commonClock q J k
    let d := pred (termCountFor q J k)
    let z := centeredQuery J a b tpos tneg den
    Γ ⊢[PRAAx] weightRows H K P a b tpos tneg den A j d z (num 15) (unit P) ⋏
      weightRows H K P a b tpos tneg den A j (pred d) z (num 15) (unit P) := by
  let K := samplingClock q J k B P b
  let A := anchor J
  let j := commonClock q J k
  let M := termCountFor q J k
  let d := pred M
  let z := centeredQuery J a b tpos tneg den
  have one_d : Γ ⊢[PRAAx] le one d :=
    le_trans (le_trans (le_add_left one P) (le_add_right (P+one) _)) hd
  have hdm : Γ ⊢[PRAAx] le d M :=
    le_congr (.eqRefl _) (Common.pos_of_one_le (QuarticTaylorBudgets.termCountFor_positive q J k)).eqSymm
      (le_succ_self d)
  have h_early : Γ ⊢[PRAAx] le (rawClock (observationClockAtRadius P B A d) b) K :=
    raw_clock_mono b (add_le_add_left (meshPrecisionAtRadius P B A) hdm)
  have full : Γ ⊢[PRAAx] rowInputs H B M P K b den j A :=
    .andI hcap (.andI (QuarticTaylorBudgets.termCountFor_positive q J k)
      (.andI hb (.andI hden (.andI (le_refl _) (.andI hmesh (le_trans hd hdm))))))
  have prev : Γ ⊢[PRAAx] rowInputs H B d P K b den j A :=
    .andI hcap (.andI one_d (.andI hb (.andI hden (.andI h_early (.andI hmesh hd)))))
  exact .andI (weight_rows_at_anchor_radius H B M P K j J a b tpos tneg den full hz)
    (weight_rows_at_anchor_radius H B d P K j J a b tpos tneg den prev hz)

/-- Both scheduled degrees compare with exactly the same raw samples
up to the explicit later geometric cutoff. -/
theorem rows_at_stage (q J s R k a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b tpos tneg den) (anchor J) one)
    (hlo : Γ ⊢[PRAAx] le (degreeStage q J s R) k)
    (hhi : Γ ⊢[PRAAx] le k (unit (succ (scale q J s R)))) :
    let H := shortCutoff q (outerShell q J s R)
    let P := outerPrecision q J s R
    let K := rawClockAtStage q J s R k b
    let A := anchor J
    let j := commonClock q J k
    let d := pred (termCountFor q J k)
    let z := centeredQuery J a b tpos tneg den
    Γ ⊢[PRAAx] weightRows H K P a b tpos tneg den A j d z (num 15) (unit P) ⋏
      weightRows H K P a b tpos tneg den A j (pred d) z (num 15) (unit P) := by
  let u := scale q J s R
  have lo := scale_lower (Γ := Γ) q J s R
  have hM := RetainedLocalTermCountBound.term_count_upper q J u lo.andE₁ lo.andE₂.andE₁ lo.andE₂.andE₂.andE₁
  have outer := outer_bounds q J s R hq hM
  have principal := principal_outer_window q J s R k hq hlo hhi
  exact rows_with_guards q J k (shortCutoff q (outerShell q J s R)) (outerRadius q J s R) (outerPrecision q J s R)
    a b tpos tneg den hb hden hz outer.cap principal.andE₂.andE₁ principal.andE₂.andE₂.andE₁

/-- Both scheduled degrees compare with exactly the same raw samples
up to the explicit later geometric cutoff. -/
theorem row_pair (q J s R a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b tpos tneg den) (anchor J) one) :
    let k := degreeStage q J s R
    let H := shortCutoff q (outerShell q J s R)
    let P := outerPrecision q J s R
    let K := rawSamplingClock q J s R b
    let A := anchor J
    let j := commonClock q J k
    let d := pred (termCountFor q J k)
    let z := centeredQuery J a b tpos tneg den
    Γ ⊢[PRAAx] weightRows H K P a b tpos tneg den A j d z (num 15) (unit P) ⋏
      weightRows H K P a b tpos tneg den A j (pred d) z (num 15) (unit P) :=
  rows_at_stage q J s R (degreeStage q J s R) a b tpos tneg den hq hb hden hz
    (le_refl _) (GaussianExponentialReference.unit_monotone (le_succ_self _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorOuterRows
