import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedLocalEvaluatorAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorWidePrunedSampling
import IPRADerivations.Analysis.Names.Rates.GaussianNamedDiagonalRate

/-!
# Agreement on the wider clipped report disk

At the original report anchor A, compare both original retained names
at rational queries with displacement of norm at most A - 2 - 1/128.
The same short geometric cutoff pays the inverse-square Taylor suffix.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedWideEvaluatorAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalMetric (bounded distanceBounded subst_bounded qsub_canonical)
open GaussianRationalHorner (canonical)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNamedDiagonalRate (diagonalRate cross_of_diagonal_rate)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open QuarticTaylorBudgets (termCountFor termCountFor_positive)
open RetainedTaylorDegreeBudget (blockSize innerNumerator)
open RetainedTaylorWideCutoffTail
  (wideRadiusNumerator subst_wideRadiusNumerator anchor_decomposition)
open RetainedTaylorWidePrunedSampling (scheduled_short_cutoff_sampling)
open RetainedLocalEvaluatorAgreement
  (centeredQuery subst_centeredQuery rawData subst_rawData taylorData subst_taylorData
    comparisonCost subst_comparisonCost)
open RetainedLocalComparisonSchedule (scale degreeStage shell radius precision scale_lower)
open RetainedExponentialFoldComparison
  (finiteWeight weightRows taylorPrefixDistance names_against_common_rows_of_taylor_prefix)
open RawCharacterPrunedSampling (shortCutoff)
open RetainedTaylorCommonSampling (logClock)
open RawCharacterTaylorMeshRetiming (actualRowMesh)
open RawCharacterCommonTaylorRow
  (observationClockAtRadius meshPrecisionAtRadius commonRow weighted_phase_against_common_row_at_radius)
open RawCharacterRealWeightAgreement (rawClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (q ordinal J a b tpos tneg den R : PTm n) : Fm PTm n :=
  RawCharacterCauchyName.source q ordinal a b tpos tneg den R ⋏
    bounded (centeredQuery J a b tpos tneg den) (wideRadiusNumerator J) (num 128)

ipra_subst source [RawCharacterCauchyName.subst_source]

private theorem report_and_integral_radius (J z : PTm n)
    (h : Γ ⊢[PRAAx] bounded z (wideRadiusNumerator J) (num 128)) :
    Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128) ⋏ bounded z (anchor J) one := by
  let W := wideRadiusNumerator J
  have e : Γ ⊢[PRAAx] blockSize J ≐ two+(W+num 255) := by
    unfold blockSize
    exact (congrMul (pw_numeral 2 7) (anchor_decomposition J)).eqTrans
      (by unfold W wideRadiusNumerator NonprincipalTaylorWideWeight.radiusNumerator; ipra_ring)
  have eqInner : Γ ⊢[PRAAx] innerNumerator J ≐ W+num 255 :=
    (congrMonus e (.eqRefl _)).eqTrans (add_monus' _ _)
  have hInner : Γ ⊢[PRAAx] le W (innerNumerator J) :=
    le_congr (.eqRefl _) eqInner.eqSymm (le_add_right W (num 255))
  have h128 : Γ ⊢[PRAAx] le one (num 128) := Common.one_le_succ (num 127)
  have anchorPrice : Γ ⊢[PRAAx] le (W*one) (anchor J*num 128) :=
    le_of_eq_add (d := num 257)
      ((congrMul (anchor_decomposition J) (.eqRefl _)).eqTrans
        (by unfold W wideRadiusNumerator NonprincipalTaylorWideWeight.radiusNumerator; ipra_ring))
  exact .andI
    (bounded_radius_mono _ _ _ _ _ h128 h128 (mul_le_mul_right (num 128) hInner) h)
    (bounded_radius_mono _ _ _ _ _ h128 (le_refl one) anchorPrice h)

/-- All guards for the uniform original raw row comparison at the anchor radius. -/
def rowInputs (H B M P K b den j A : PTm n) : Fm PTm n :=
  le H (unit B) ⋏ le one M ⋏ le one b ⋏ le one den ⋏
    le (rawClock (observationClockAtRadius P B A M) b) K ⋏
    le (meshPrecisionAtRadius P B A) j ⋏ le (P+one+num 4*(B*A)) M

ipra_subst rowInputs [rawClock,RawCharacterRealWeightAgreement.comparisonBit]

private theorem one_row (H B M P K j J a b tpos tneg den i : PTm n)
    (h : Γ ⊢[PRAAx] rowInputs H B M P K b den j (anchor J))
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b tpos tneg den) (anchor J) one)
    (hi : Γ ⊢[PRAAx] lt i H) :
    Γ ⊢[PRAAx] distanceBounded (ComplexQuarticVariation.weightedPhase K P a b tpos tneg den (succ i))
      (finiteWeight (anchor J) j (pred M) (centeredQuery J a b tpos tneg den) (succ i)) (num 15) (unit P) := by
  let z := centeredQuery J a b tpos tneg den
  let A := anchor J
  let N := succ i
  let t := observationClockAtRadius P B A M
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_succ i
  have cap : Γ ⊢[PRAAx] le N (unit B) := le_trans hi h.andE₁
  have hb := h.andE₂.andE₂.andE₁
  have hd := h.andE₂.andE₂.andE₂.andE₁
  have hK := h.andE₂.andE₂.andE₂.andE₂.andE₁
  have hj := h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hlinear := h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hsucc := le_congr (congrAdd (succ_eq_add_one P).eqSymm (.eqRefl _)) (.eqRefl _) hlinear
  have fact := RawCharacterTaylorLinearFactorialBudget.factorial_guards_of_linear_cutoff P (B*A) M hsucc
  have logBound (v : PTm n) :=
    NonprincipalHarmonicLogDyadicBound.negative_log_bounded (Γ := Γ) v N B hN cap
  have near := weighted_phase_against_common_row_at_radius P j M K N A a b tpos tneg den B A
    hN hb hd hK hz hj (logBound (actualRowMesh t N A z)) (logBound j) fact.andE₁ fact.andE₂
  have countEq := Common.pos_of_one_le h.andE₂.andE₁
  have exactRow : Γ ⊢[PRAAx] commonRow j M N A z ≐ finiteWeight A j (pred M) z N :=
    GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _)
      (GaussianRationalFiniteSum.sum_index_congr GaussianRationalPolynomialExponential.scalarBody countEq (.eqRefl _))
  exact distance_congr (.eqRefl _) exactRow (.eqRefl _) (.eqRefl _) near

/-- Lift the original raw row comparison to every row of the supplied prefix. -/
theorem weight_rows_at_anchor_radius (H B M P K j J a b tpos tneg den : PTm n)
    (h : Γ ⊢[PRAAx] rowInputs H B M P K b den j (anchor J))
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b tpos tneg den) (anchor J) one) :
    Γ ⊢[PRAAx] weightRows H K P a b tpos tneg den (anchor J) j (pred M)
      (centeredQuery J a b tpos tneg den) (num 15) (unit P) := by
  refine .allI (.impI ?_)
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh H) :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] rowInputs (sh H) (sh B) (sh M) (sh P) (sh K) (sh b) (sh den) (sh j) (anchor (sh J)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_rowInputs,subst_anchor] using h.shift.wk
  have zs : Δ ⊢[PRAAx] bounded (centeredQuery (sh J) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)) (anchor (sh J)) one := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_bounded,subst_centeredQuery,subst_anchor,
      one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hz.shift.wk
  simpa only [Δ,sh,i,weightRows,Syn.shift,subst_anchor,PTm.subst_pred,subst_unit,subst_centeredQuery,PTm.subst_num] using
    one_row (sh H) (sh B) (sh M) (sh P) (sh K) (sh j) (sh J) (sh a) (sh b) (sh tpos) (sh tneg)
      (sh den) i hs zs (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh H))

/-- The actual raw and Taylor samples share the dyadic same-clock rate on
the wider clipped disk, with the same comparison cost as on the unit disk. -/
theorem same_precision (q ordinal J a b tpos tneg den R s : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal J a b tpos tneg den R) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 RawCharacterGrowingWeightName.nameF s (rawData q ordinal a b tpos tneg den R))
      (ap2 RetainedTaylorEvaluationName.nameF s (taylorData q ordinal J a b tpos tneg den))
      (comparisonCost q R) (unit s) := by
  let u := scale q J s R
  let k := degreeStage q J s R
  let t := shell q J s R
  let H := shortCutoff q t
  let z := centeredQuery J a b tpos tneg den
  let B := radius q J s R
  let A := anchor J
  let P := precision q J s R
  let M := termCountFor q J k
  let j := logClock q J k
  let C := rawClock (observationClockAtRadius P B A M) b
  let K := P+C
  have hRaw := h.andE₁
  have hRad := report_and_integral_radius J z h.andE₂
  have hC : Γ ⊢[PRAAx] canonical z := qsub_canonical _ _
  have hTaylor : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q ordinal J z :=
    .andI (Common.pos_of_one_le hRaw.andE₁) (.andI hRaw.andE₂.andE₁ (.andI hC hRad.andE₁))
  have lo := scale_lower (Γ := Γ) q J s R
  have hDegree : Γ ⊢[PRAAx] le M (unit (num 21*u)) :=
    RetainedLocalTermCountBound.term_count_upper q J u lo.andE₁ lo.andE₂.andE₁ lo.andE₂.andE₂.andE₁
  have clocks := RetainedLocalComparisonSchedule.bounds q J s R hRaw.andE₁ hDegree
  have expClocks := RetainedLocalComparisonSchedule.wide_row_guards q J s R A (le_refl A : Γ ⊢[PRAAx] le A A)
  have hCap : Γ ⊢[PRAAx] le H (unit B) :=
    le_congr (.eqRefl _) (pw_add two (binaryLength q) (two*t)).eqSymm
      (mul_le_mul_right (unit (two*t)) (binary_length_correct (Γ := Γ) q).andE₁)
  have hInputs : Γ ⊢[PRAAx] rowInputs H B M P K b den j A :=
    .andI hCap (.andI (termCountFor_positive q J k)
      (.andI hRaw.andE₂.andE₂.andE₁ (.andI hRaw.andE₂.andE₂.andE₂.andE₂.andE₁
        (.andI (le_add_left C P) (.andI expClocks.andE₁ expClocks.andE₂)))))
  have hH : Γ ⊢[PRAAx] le one H :=
    Common.one_le_mul _ _ hRaw.andE₁ (unit_positive (two*t))
  have hphase : Γ ⊢[PRAAx] le (CharacterRootPhaseCutoffs.phasePrecisionFloor s) (RetainedTaylorEvaluationName.clock s) :=
    le_of_eq_add (d := num 17) (by unfold RetainedTaylorEvaluationName.clock CharacterRootPhaseCutoffs.phasePrecisionFloor; ipra_ring)
  have fold : Γ ⊢[PRAAx] taylorPrefixDistance q ordinal J s k H z :=
    scheduled_short_cutoff_sampling q ordinal J k s z H hTaylor.andE₁ hTaylor.andE₂.andE₁
      (le_trans hphase clocks.taylorStage) hC h.andE₂ hH clocks.taylorCutoff clocks.degreePayment
  exact names_against_common_rows_of_taylor_prefix q ordinal J s k t z K P a b tpos tneg den R (num 15)
    hRaw hTaylor clocks.taylorStage clocks.rawCutoff clocks.start fold clocks.root (le_add_right P C)
    (le_refl P) (weight_rows_at_anchor_radius H B M P K j J a b tpos tneg den hInputs hRad.andE₂)

/-- The two original retained evaluator names agree in iPRA at all
precisions for every admissible rational query in the wider clipped disk. -/
theorem cross_agreement (q ordinal J a b tpos tneg den R : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal J a b tpos tneg den R) :
    Γ ⊢[PRAAx] crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterGrowingWeightName.nameF
      (taylorData q ordinal J a b tpos tneg den) (rawData q ordinal a b tpos tneg den R) := by
  let z := centeredQuery J a b tpos tneg den
  let f := RetainedTaylorEvaluationName.nameF
  let g := RawCharacterGrowingWeightName.nameF
  let x := taylorData q ordinal J a b tpos tneg den
  let y := rawData q ordinal a b tpos tneg den R
  have hTaylor : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q ordinal J z :=
    .andI (Common.pos_of_one_le h.andE₁.andE₁)
      (.andI h.andE₁.andE₂.andE₁ (.andI (qsub_canonical _ _) (report_and_integral_radius J z h.andE₂).andE₁))
  have cf := RetainedTaylorEvaluationName.name_pointCN q ordinal J z hTaylor
  have cg := RawCharacterGrowingWeightName.name_pointCN q ordinal a b tpos tneg den R h.andE₁
  have diagonal : Γ ⊢[PRAAx] diagonalRate f g x y (comparisonCost q R) := by
    refine .allI ?_
    let sh (v : PTm n) := Syn.shift v
    have hs : Γ.map Fm.shift ⊢[PRAAx] source (sh q) (sh ordinal) (sh J) (sh a) (sh b)
        (sh tpos) (sh tneg) (sh den) (sh R) := by
      simpa only [sh,Fm.shift,Syn.shift,subst_source] using h.shift
    simpa only [diagonalRate,f,g,x,y,sh,Syn.shift,subst_taylorData,subst_rawData,subst_comparisonCost] using
      distance_symmetric _ _ _ _ (unit_positive (var 0))
        (same_precision (sh q) (sh ordinal) (sh J) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh R) (var 0) hs)
  exact cross_of_diagonal_rate f g x y (comparisonCost q R) cf cg diagonal

theorem agreement_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (source (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) ⟶
      crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterGrowingWeightName.nameF
        (taylorData (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7))
        (rawData (var 0) (var 1) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8))) :=
  closeUniv 9 (.impI (cross_agreement _ _ _ _ _ _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedWideEvaluatorAgreement
