import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedLocalComparisonSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedLocalTermCountBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalHarmonicLogDyadicBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterCommonTaylorRow
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterTaylorLinearFactorialBudget

/-!
# Local agreement of the original retained Dirichlet names

At a rational query in the unit disk about the report anchor, retime both
original evaluators to the same finite geometric cutoff and root table.
The harmonic radius and the original Taylor degree pay the row errors.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLocalEvaluatorAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianRootSchedule (binary_length_correct)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub subst_bounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_through_diagonal)
open GaussianRationalSlackRemoval (slack_removal)
open GaussianNameEquivalence (crossEquivalent point_at)
open GeneratedExponentTables (count)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open QuarticTaylorBudgets (termCountFor)
open RetainedTaylorDegreeBudget (blockSize innerNumerator)
open RetainedExponentialFoldComparison (finiteWeight weightRows names_against_common_rows)
open RawCharacterPrunedSampling (shortCutoff)
open RawCharacterTaylorMeshRetiming (meshPrecision actualRowMesh)
open RawCharacterCommonTaylorRow (observationClock commonRow weighted_phase_against_common_row)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterWeightedPhaseAgreement (displacement coordinate ordinate)
open RawCharacterNamedRationalPower (weightCoordinate)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def centeredQuery (J a b tpos tneg den : PTm n) : PTm n :=
  displacement (anchor J) a b tpos tneg den

ipra_subst centeredQuery [displacement,coordinate,ordinate,weightCoordinate,
  GaussianDominantPairAlgebra.subst_radiusPoint,ComplexPhase.subst_numerator]

/-- The positive raw query and its centered Taylor argument are the
original ones. The unit disk is contained in the report inner disk. -/
def source (q ordinal J a b tpos tneg den R : PTm n) : Fm PTm n :=
  RawCharacterCauchyName.source q ordinal a b tpos tneg den R ⋏
    bounded (centeredQuery J a b tpos tneg den) one one

ipra_subst source [RawCharacterCauchyName.subst_source,one]

def rawData (q ordinal a b tpos tneg den R : PTm n) : PTm n :=
  RawCharacterGrowingWeightName.data q ordinal a b tpos tneg den R

def taylorData (q ordinal J a b tpos tneg den : PTm n) : PTm n :=
  RetainedTaylorEvaluationName.data q ordinal J (centeredQuery J a b tpos tneg den)

ipra_subst rawData [RawCharacterGrowingWeightName.subst_data]
ipra_subst taylorData [RetainedTaylorEvaluationName.subst_data]

private theorem unit_inside (J z : PTm n) (hz : Γ ⊢[PRAAx] bounded z one one) :
    Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128) := by
  let A := anchor J
  let S := blockSize J
  have h₀ : Γ ⊢[PRAAx] le two (unit (num 10)) :=
    le_congr (Common.pw_one two) (.eqRefl _) (pw_le_pw_exp Common.one_le_two
      (le_of_eq_add (d := num 9) (by ipra_ring)))
  have pp : Γ ⊢[PRAAx] le one (pw (J+num 12) two) :=
    GaussianFactorBudget.power_positive _ _
      (le_trans (le_of_eq_add (d := num 11) (by ipra_ring)) (le_add_left _ _))
  have hA : Γ ⊢[PRAAx] le two A :=
    le_congr (Common.mul_one_right two) (.eqRefl _) (le_mul_mono h₀ pp)
  have h256 : Γ ⊢[PRAAx] le (num 256) S := by
    have e : Γ ⊢[PRAAx] unit (num 7)*two ≐ (num 256 : PTm n) :=
      (congrMul (pw_numeral 2 7) (.eqRefl _)).eqTrans (by ipra_ring)
    exact le_congr e (.eqRefl _) (mul_le_mul_left (unit (num 7)) hA)
  have h130 : Γ ⊢[PRAAx] le (num 130) S :=
    le_trans (le_of_eq_add (d := num 126) (by ipra_ring)) h256
  let L := monus S (num 130)
  have e : Γ ⊢[PRAAx] S ≐ two+(num 128+L) :=
    (eq_add_of_le h130).eqTrans (by ipra_ring)
  have hinner : Γ ⊢[PRAAx] innerNumerator J ≐ num 128+L :=
    (congrMonus e (.eqRefl _)).eqTrans (add_monus' _ _)
  exact bounded_radius_mono _ _ _ _ _ (le_refl one) (Common.one_le_succ (num 127))
    (le_congr (one_mul _).eqSymm
      (hinner.eqSymm.eqTrans (Common.mul_one_right _).eqSymm) (le_add_right _ _)) hz

private theorem taylor_source (q ordinal J a b tpos tneg den R : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal J a b tpos tneg den R) :
    Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q ordinal J (centeredQuery J a b tpos tneg den) :=
  .andI (Common.pos_of_one_le h.andE₁.andE₁)
    (.andI h.andE₁.andE₂.andE₁ (.andI (GaussianRationalMetric.qsub_canonical _ _) (unit_inside J _ h.andE₂)))

private def rowInputs (H B M P K b den j : PTm n) : Fm PTm n :=
  le H (unit B) ⋏ le one M ⋏ le one b ⋏ le one den ⋏
    le (rawClock (observationClock P B M) b) K ⋏
    le (meshPrecision P B) j ⋏ le (P+one+num 4*B) M

ipra_subst rowInputs [rawClock,RawCharacterRealWeightAgreement.comparisonBit,
  observationClock,meshPrecision]

private theorem one_row (H B M P K j J a b tpos tneg den i : PTm n)
    (h : Γ ⊢[PRAAx] rowInputs H B M P K b den j)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b tpos tneg den) one one)
    (hi : Γ ⊢[PRAAx] lt i H) :
    Γ ⊢[PRAAx] distanceBounded (ComplexQuarticVariation.weightedPhase K P a b tpos tneg den (succ i))
      (finiteWeight (anchor J) j (pred M) (centeredQuery J a b tpos tneg den) (succ i))
      (num 15) (unit P) := by
  let z := centeredQuery J a b tpos tneg den
  let A := anchor J
  let N := succ i
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_succ i
  have cap : Γ ⊢[PRAAx] le N (unit B) := le_trans hi h.andE₁
  have hb := h.andE₂.andE₂.andE₁
  have hd := h.andE₂.andE₂.andE₂.andE₁
  have hK := h.andE₂.andE₂.andE₂.andE₂.andE₁
  have hj := h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hlinear := h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hsucc := le_congr (congrAdd (succ_eq_add_one P).eqSymm (.eqRefl _)) (.eqRefl _) hlinear
  have fact := RawCharacterTaylorLinearFactorialBudget.factorial_guards_of_linear_cutoff P B M hsucc
  have log_bounded (v : PTm n) :=
    NonprincipalHarmonicLogDyadicBound.negative_log_bounded (Γ := Γ) v N B hN cap
  have near := weighted_phase_against_common_row P j M K N A a b tpos tneg den B hN hb hd hK hz hj
    (log_bounded (actualRowMesh (observationClock P B M) N A z)) (log_bounded j) fact.andE₁ fact.andE₂
  have countEq := Common.pos_of_one_le h.andE₂.andE₁
  have exactRow : Γ ⊢[PRAAx] commonRow j M N A z ≐ finiteWeight A j (pred M) z N :=
    GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _)
      (GaussianRationalFiniteSum.sum_index_congr GaussianRationalPolynomialExponential.scalarBody countEq (.eqRefl _))
  exact distance_congr (.eqRefl _) exactRow (.eqRefl _) (.eqRefl _) near

private theorem rows (H B M P K j J a b tpos tneg den : PTm n)
    (h : Γ ⊢[PRAAx] rowInputs H B M P K b den j)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b tpos tneg den) one one) :
    Γ ⊢[PRAAx] weightRows H K P a b tpos tneg den (anchor J) j (pred M)
      (centeredQuery J a b tpos tneg den) (num 15) (unit P) := by
  refine .allI (.impI ?_)
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh H) :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] rowInputs (sh H) (sh B) (sh M) (sh P) (sh K) (sh b) (sh den) (sh j) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_rowInputs] using h.shift.wk
  have zs : Δ ⊢[PRAAx] bounded (centeredQuery (sh J) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)) one one := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_bounded,subst_centeredQuery,
      one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hz.shift.wk
  simpa only [Δ,sh,i,weightRows,Syn.shift,subst_anchor,PTm.subst_pred,subst_unit,subst_centeredQuery,PTm.subst_num] using
    one_row (sh H) (sh B) (sh M) (sh P) (sh K) (sh j) (sh J) (sh a) (sh b) (sh tpos) (sh tneg)
      (sh den) i hs zs (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh H))

open RetainedLocalComparisonSchedule (scale degreeStage shell radius precision scale_lower)
open RetainedTaylorCommonSampling (logClock)
open QuarticTaylorBudgets (termCountFor_positive)
open GaussianRootSchedule (binaryLength)

def comparisonCost (q R : PTm n) : PTm n :=
  RetainedExponentialFoldComparison.comparisonCost q R (num 15)

ipra_subst comparisonCost [RetainedExponentialFoldComparison.comparisonCost,
  RetainedExponentialFoldComparison.comparisonCostWithTail,RetainedExponentialFoldComparison.prefixComparisonCost,
  RawCharacterPrunedSampling.comparisonCost,RawCharacterCofinalTail.subst_cost,
  RawCharacterPrecision.subst_rowCost,RawCharacterWeightPrecision.subst_rowWeightCost,
  RetainedTaylorCommonSampling.errorCost,CharacterRootPhaseCutoffs.productBudget,
  pw,subst_ap2,one,two]

/-- The explicit short comparison schedule bounds the distance of the
actual samplers at every common requested precision. -/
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
  let P := precision q J s R
  let M := termCountFor q J k
  let j := logClock q J k
  let C := rawClock (observationClock P B M) b
  let K := P+C
  have hRaw := h.andE₁
  have lo := scale_lower (Γ := Γ) q J s R
  have hDegree : Γ ⊢[PRAAx] le M (unit (num 21*u)) :=
    RetainedLocalTermCountBound.term_count_upper q J u lo.andE₁ lo.andE₂.andE₁ lo.andE₂.andE₂.andE₁
  have clocks := RetainedLocalComparisonSchedule.bounds q J s R hRaw.andE₁ hDegree
  have hCap : Γ ⊢[PRAAx] le H (unit B) :=
    le_congr (.eqRefl _) (pw_add two (binaryLength q) (two*t)).eqSymm
      (mul_le_mul_right (unit (two*t)) (binary_length_correct (Γ := Γ) q).andE₁)
  have hInputs : Γ ⊢[PRAAx] rowInputs H B M P K b den j :=
    .andI hCap (.andI (termCountFor_positive q J k)
      (.andI hRaw.andE₂.andE₂.andE₁ (.andI hRaw.andE₂.andE₂.andE₂.andE₂.andE₁
        (.andI (le_add_left C P) (.andI clocks.mesh clocks.factorial)))))
  exact names_against_common_rows q ordinal J s k t z K P a b tpos tneg den R (num 15)
    hRaw (taylor_source q ordinal J a b tpos tneg den R h) clocks.taylorStage h.andE₂
    clocks.rawCutoff clocks.start clocks.taylorCutoff clocks.degreePayment clocks.root (le_add_right P C)
    (le_refl P) (rows H B M P K j J a b tpos tneg den hInputs h.andE₂)

private theorem agreement_with_slack (q ordinal J a b tpos tneg den R s t m : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal J a b tpos tneg den R) :
    Γ ⊢[PRAAx] GaussianRationalSlackRemoval.slack
      (qsub (ap2 RetainedTaylorEvaluationName.nameF s (taylorData q ordinal J a b tpos tneg den))
        (ap2 RawCharacterGrowingWeightName.nameF t (rawData q ordinal a b tpos tneg den R)))
      (unit s+unit t) (unit s*unit t) (comparisonCost q R+two) m := by
  let f := RetainedTaylorEvaluationName.nameF
  let g := RawCharacterGrowingWeightName.nameF
  let x := taylorData q ordinal J a b tpos tneg den
  let y := rawData q ordinal a b tpos tneg den R
  have cf : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN f x :=
    RetainedTaylorEvaluationName.name_pointCN q ordinal J (centeredQuery J a b tpos tneg den)
      (taylor_source q ordinal J a b tpos tneg den R h)
  have cg : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN g y :=
    RawCharacterGrowingWeightName.name_pointCN q ordinal a b tpos tneg den R h.andE₁
  have mid := distance_symmetric _ _ _ _ (unit_positive m)
    (same_precision q ordinal J a b tpos tneg den R m h)
  exact distance_through_diagonal s t m (comparisonCost q R)
    (point_at f x s m cf) mid (point_at g y m t cg)

private theorem agreement_at (q ordinal J a b tpos tneg den R s t : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal J a b tpos tneg den R) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 RetainedTaylorEvaluationName.nameF s (taylorData q ordinal J a b tpos tneg den))
      (ap2 RawCharacterGrowingWeightName.nameF t (rawData q ordinal a b tpos tneg den R))
      (unit s+unit t) (unit s*unit t) := by
  apply slack_removal _ _ _ (comparisonCost q R+two) (positive_product _ _ (unit_positive s) (unit_positive t))
  refine .allI ?_
  let sh (v : PTm n) := Syn.shift v
  have hs : Γ.map Fm.shift ⊢[PRAAx] source (sh q) (sh ordinal) (sh J) (sh a) (sh b)
      (sh tpos) (sh tneg) (sh den) (sh R) := by
    simpa only [sh,Fm.shift,Syn.shift,subst_source] using h.shift
  simpa only [sh,Syn.shift,subst_ap2,GaussianRationalMetric.subst_qsub,subst_unit,PTm.subst_add,PTm.subst_mul,
    subst_taylorData,subst_rawData,subst_comparisonCost,two,one,ConciseIPRA.PTm.subst_zero,
    ConciseIPRA.PTm.subst_succ] using
    agreement_with_slack (sh q) (sh ordinal) (sh J) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
      (sh R) (sh s) (sh t) (var 0) hs

/-- At every positive raw query in the centered unit disk, the two
original evaluators agree at independent precisions in iPRA. -/
theorem cross_agreement (q ordinal J a b tpos tneg den R : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal J a b tpos tneg den R) :
    Γ ⊢[PRAAx] crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterGrowingWeightName.nameF
      (taylorData q ordinal J a b tpos tneg den) (rawData q ordinal a b tpos tneg den R) := by
  refine .allI (.allI ?_)
  let sh (v : PTm n) := Syn.shift (Syn.shift v)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  have hs : Δ ⊢[PRAAx] source (sh q) (sh ordinal) (sh J) (sh a) (sh b)
      (sh tpos) (sh tneg) (sh den) (sh R) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_source] using h.shift.shift
  simpa only [Δ,sh,Syn.shift,subst_taylorData,subst_rawData] using
    agreement_at (sh q) (sh ordinal) (sh J) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh R)
      (var 1) (var 0) hs

theorem agreement_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (source (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) ⟶
      crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterGrowingWeightName.nameF
        (taylorData (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7))
        (rawData (var 0) (var 1) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8))) :=
  closeUniv 9 (.impI (cross_agreement _ _ _ _ _ _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLocalEvaluatorAgreement
