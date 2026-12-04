import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedReportVertexAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterStridedName

/-!
# Agreement through the full report rectangle

Retiming the literal raw observations at stride sixteen gives a regular
name at real part at least 1/32. Its samples reach the same geometric
prefix as the original Taylor evaluator at the full report radius.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedFullReportEvaluatorAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (bounded distanceBounded qsub_canonical subst_bounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_two_errors distance_triangle_same)
open GaussianNameEquivalence (crossEquivalent cross_at cross_data_congr)
open GaussianNamedDiagonalRate (diagonalRate cross_of_diagonal_rate)
open QuarticTaylorBudgets (termCountFor)
open RetainedTaylorDegreeBudget (innerNumerator subst_innerNumerator)
open RetainedLocalEvaluatorAgreement (centeredQuery subst_centeredQuery taylorData subst_taylorData)
open RetainedLocalComparisonSchedule (scale degreeStage scale_lower outerShell outerPrecision outer_bounds)
open RetainedReportEvaluatorAgreement (prefixWeightClock same_precision_of_raw_prefix)
open RetainedExponentialFoldComparison (prefixComparisonCost)
open RetainedTaylorCommonSampling (rootClock errorCost)
open RetainedTaylorOuterSuffix (suffixCost)
open QuarticTaylorCoefficientProgram (subst_anchor)
open RawCharacterPrunedSampling
  (shortCutoff shortPrefix inputPrecision stridedComparisonCost subst_stridedComparisonCost strided_name_against_prefix)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open GeneratedExponentTables (count)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedWideVertexAgreement (query_eq_vertex vertex_ordinate_bound)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RightGridVertexTranslation (centered_vertex_inner_disk)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (q ordinal J a b tpos tneg den R : PTm n) : Fm PTm n :=
  RawCharacterStridedName.source q ordinal a b tpos tneg den R (num 16) ⋏
    bounded (centeredQuery J a b tpos tneg den) (innerNumerator J) (num 128)

ipra_subst source [RawCharacterStridedName.subst_source]

def rawData (q ordinal a b tpos tneg den R : PTm n) : PTm n :=
  RawCharacterStridedName.data q ordinal a b tpos tneg den R (num 16)

ipra_subst rawData [RawCharacterStridedName.subst_data]

def comparisonCost (q J R : PTm n) : PTm n :=
  prefixComparisonCost (stridedComparisonCost q R (num 16)) (num 15) (suffixCost q J)

ipra_subst comparisonCost [prefixComparisonCost,suffixCost,errorCost,productBudget,pw,subst_ap2,one,two]

theorem same_precision (q ordinal J a b tpos tneg den R s : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal J a b tpos tneg den R) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 RawCharacterStridedName.nameF s (rawData q ordinal a b tpos tneg den R))
      (ap2 RetainedTaylorEvaluationName.nameF s (taylorData q ordinal J a b tpos tneg den))
      (comparisonCost q J R) (unit s) := by
  let u := scale q J s R
  let k := degreeStage q J s R
  let t := outerShell q J s R
  let r := num 512*u
  let H := shortCutoff q t
  let W := shortCutoff q (num 16*r)
  let P := outerPrecision q J s R
  let K := prefixWeightClock q J b s R
  let c := rootClock q J k
  let p := inputPrecision s W
  have hRaw := h.andE₁
  have lo := scale_lower (Γ := Γ) q J s R
  have hDegree : Γ ⊢[PRAAx] le (termCountFor q J k) (unit (num 21*u)) :=
    RetainedLocalTermCountBound.term_count_upper q J u lo.andE₁ lo.andE₂.andE₁ lo.andE₂.andE₂.andE₁
  have clocks := outer_bounds q J s R hRaw.andE₁ hDegree
  have hsr : Γ ⊢[PRAAx] le s r :=
    le_trans lo.andE₂.andE₂.andE₂.andE₁ (by dsimp only [r]; ipra_le 511*sl (zero_le u))
  have eShell : Γ ⊢[PRAAx] num 16*r ≐ t := by dsimp only [r,t,outerShell,u]; ipra_ring
  have eH : Γ ⊢[PRAAx] W ≐ H :=
    congrMul (.eqRefl _) (congrAp2 powF (congrMul (.eqRefl _) eShell) (.eqRefl _))
  have eP : Γ ⊢[PRAAx] p ≐ P := by
    change Γ ⊢[PRAAx] s+GaussianRootSchedule.binaryLength W ≐ s+GaussianRootSchedule.binaryLength H
    refine congrAdd (.eqRefl _) ?_
    ipra_congr (GaussianRootSchedule.binaryLength (var 0) : PTm 1) with [eH]
  have ePhase : Γ ⊢[PRAAx] phasePrecisionFloor p ≐ phasePrecisionFloor P := congrAdd eP (.eqRefl _)
  have hK : Γ ⊢[PRAAx] le P K := le_add_right _ _
  have raw := strided_name_against_prefix s r q ordinal c K P a b tpos tneg den R (num 16)
    hRaw hsr (le_congr (.eqRefl _) eH.eqSymm clocks.start)
    (le_congr ePhase.eqSymm (.eqRefl _) clocks.root)
    (le_congr eP.eqSymm (.eqRefl _) hK) (le_congr eP.eqSymm (.eqRefl _) (le_refl P))
  have ePrefix : Γ ⊢[PRAAx] shortPrefix W q ordinal c K P a b tpos tneg den ≐
      shortPrefix H q ordinal c K P a b tpos tneg den := by
    unfold shortPrefix CorrectedCharacterScheduledTail.rawFiniteValue
    exact GaussianRationalFiniteSum.sum_index_congr CorrectedCharacterWeightedTail.body eH (.eqRefl _)
  exact same_precision_of_raw_prefix q ordinal J a b tpos tneg den R s _ _
    hRaw.andE₁ hRaw.andE₂.andE₁ hRaw.andE₂.andE₂.andE₁ hRaw.andE₂.andE₂.andE₂.andE₂.andE₁
    h.andE₂ clocks (distance_congr (.eqRefl _) ePrefix (.eqRefl _) (.eqRefl _) raw)

/-- The literal Taylor query is admissible under the combined report guard. -/
theorem taylor_source (q ordinal J a b tpos tneg den R : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal J a b tpos tneg den R) :
    Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q ordinal J (centeredQuery J a b tpos tneg den) :=
  .andI (Common.pos_of_one_le h.andE₁.andE₁)
    (.andI h.andE₁.andE₂.andE₁ (.andI (qsub_canonical _ _) h.andE₂))

theorem cross_agreement (q ordinal J a b tpos tneg den R : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal J a b tpos tneg den R) :
    Γ ⊢[PRAAx] crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterStridedName.nameF
      (taylorData q ordinal J a b tpos tneg den) (rawData q ordinal a b tpos tneg den R) := by
  let z := centeredQuery J a b tpos tneg den
  let f := RetainedTaylorEvaluationName.nameF
  let g := RawCharacterStridedName.nameF
  let x := taylorData q ordinal J a b tpos tneg den
  let y := rawData q ordinal a b tpos tneg den R
  have hTaylor := taylor_source q ordinal J a b tpos tneg den R h
  have cf := RetainedTaylorEvaluationName.name_pointCN q ordinal J z hTaylor
  have cg := RawCharacterStridedName.name_pointCN q ordinal a b tpos tneg den R (num 16) h.andE₁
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

/-- The finite Taylor observation and a later raw observation spend one
Taylor error and two errors from the common name comparison. -/
theorem scheduled_against_raw (r s q ordinal J k z y : PTm n)
    (hTaylor : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q ordinal J z)
    (agreement : Γ ⊢[PRAAx] crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterStridedName.nameF
      (RetainedTaylorEvaluationName.data q ordinal J z) y)
    (hrs : Γ ⊢[PRAAx] le r s) (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) k) :
    Γ ⊢[PRAAx] distanceBounded (RetainedTaylorEvaluationName.scheduled q ordinal J k z)
      (ap2 RawCharacterStridedName.nameF s y) (num 3) (unit r) := by
  let f := RetainedTaylorEvaluationName.nameF
  let g := RawCharacterStridedName.nameF
  let x := RetainedTaylorEvaluationName.data q ordinal J z
  let U := ap2 f r x
  let V := ap2 g s y
  have hU := unit_positive (Γ := Γ) r
  have rawClose : Γ ⊢[PRAAx] distanceBounded U V two (unit r) :=
    distance_two_errors U V _ _ _ hU (unit_positive s) hU
      (le_refl _) (GaussianExponentialReference.unit_monotone hrs) (cross_at f g x y r s agreement)
  have stored := distance_congr (.eqRefl _)
    (RetainedTaylorEvaluationName.sample_at r q ordinal J z).eqSymm (.eqRefl _) (.eqRefl _)
    (RetainedTaylorEvaluationName.later_observation r k q ordinal J z hTaylor hk)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ U V _ _ _ hU stored rawClose)

/-- Every original report vertex from real part 1/32 to 4 uses the same
value in the Taylor evaluator and the retimed literal raw name. -/
theorem cross_agreement_at_vertex (q ordinal J S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (num 32*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterStridedName.nameF
      (RetainedTaylorEvaluationName.data q ordinal J (centeredVertex J S H i j)) (rawData q ordinal i S j (S*H) S H) := by
  let z := centeredQuery J i S j (S*H) S
  have e := query_eq_vertex J S H i j hS
  have ordinate : Γ ⊢[PRAAx] le j (two*(H*S)) :=
    le_congr (.eqRefl _) (congrMul (.eqRefl _) (mul_comm _ _)) hj
  have hDisk := centered_vertex_inner_disk J S H i j hS hl hr ordinate hH
  have hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128) :=
    GaussianRationalReciprocal.bound_congr e.eqSymm (.eqRefl _) (.eqRefl _)
      (equivalent_inner_radius J _ hDisk)
  have hLeft : Γ ⊢[PRAAx] le S ((two*num 16)*i) := le_congr (.eqRefl _) (by ipra_ring) hl
  have hRaw : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal i S j (S*H) S H (num 16) :=
    .andI hq (.andI ho (.andI hS (.andI hLeft (.andI hS
      (.andI (vertex_ordinate_bound S H j hS hj) (Common.one_le_succ (num 15)))))))
  have target := cross_agreement q ordinal J i S j (S*H) S H (.andI hRaw hz)
  exact cross_data_congr _ _ _ _ _ _ (congrPairT (.eqRefl _) (congrPairT (.eqRefl _) e)) (.eqRefl _) target

theorem vertex_agreement_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    ((le one (var 0) ⋏ lt (var 1) (count (var 0)) ⋏ le one (var 3) ⋏
      le (var 3) (num 32*var 5) ⋏ le (var 5) (num 4*var 3) ⋏
      le (var 6) (two*(var 3*var 4)) ⋏ le (var 4) (var 2+num 8)) ⟶
      crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterStridedName.nameF
        (RetainedTaylorEvaluationName.data (var 0) (var 1) (var 2)
          (centeredVertex (var 2) (var 3) (var 4) (var 5) (var 6)))
        (rawData (var 0) (var 1) (var 5) (var 3) (var 6) (var 3*var 4) (var 3) (var 4))) := by
  apply closeUniv 7
  refine .impI ?_
  exact cross_agreement_at_vertex (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedFullReportEvaluatorAgreement
