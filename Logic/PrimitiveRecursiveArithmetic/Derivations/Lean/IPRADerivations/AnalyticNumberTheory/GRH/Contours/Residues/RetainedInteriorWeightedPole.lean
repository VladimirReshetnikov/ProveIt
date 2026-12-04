import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorRootTrim
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourPoleDecomposition
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleResidueSampling
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftContourFold

/-! # The weighted pole of one original returned root on the selected mesh -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorWeightedPole

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open ComplexLogarithmRemainder (code eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values)
open GaussianRationalHorner (qadd qmul positive_product ofGaussian_canonical ofGaussian_represents canonical_unique represents_congr)
open GaussianRationalMetric (qsub)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalFiniteSum (sum)
open RetainedHorizontalContourGeometry (point subst_point centered subst_centered rowCount subst_rowCount)
open RetainedInteriorRootSquare (strictInterior centerX centerY)
open RetainedInteriorRootTrim (squareLower squareUpper before after trim_selected)
open GaussianRationalL1 (rawDen raw_den_positive)
open RetainedRightContourRootSum (contourStep subst_contourStep)
open RetainedRectangleAntiderivative (signed upper_corner)
open RetainedRectangleSubdivision (segment segmentBody segmentData subst_segmentData segment_at segment_congr rectangle)
open RetainedContourPoleDecomposition (poleSum weightedPoleBody weightedPoleData subst_weightedPoleData
  weighted_pole_at weighted_pole_sum)
open RetainedRightContourPrecision (windowQueries)
open RetainedRectangleResidueSampling (rootKernel)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev horizontalStep (S : PTm n) : PTm n := point one S zero zero

ipra_subst horizontalStep

def weightedPole (step c r z : PTm n) : PTm n :=
  qmul (qmul step c) (reciprocal (qsub z r))

def data (J S U r c : PTm n) : PTm n := pairT (pairT J S) (pairT U (pairT r c))

private def packed (step : PR 1) (x j u : PTm n) : PTm n :=
  let a := fstT u
  let b := sndT u
  let rc := sndT b
  weightedPole (ap1 step (sndT a)) (sndT rc) (fstT rc) (centered (fstT a) x (sndT a) j (fstT b))

private def horizontalStepF : PR 1 := PTm.toPR (horizontalStep (var 0))
private def verticalStepF : PR 1 := PTm.toPR (contourStep (var 0))

def horizontalF : PR 3 := PTm.toPR (packed horizontalStepF (var 0) (var 1) (var 2))
def verticalF : PR 3 := PTm.toPR (packed verticalStepF (var 1) (var 0) (var 2))

ipra_subst weightedPole
ipra_subst data
ipra_subst packed

private theorem packed_at (step : PR 1) (x j J S U r c : PTm n) :
    Γ ⊢[PRAAx] packed step x j (data J S U r c) ≐ weightedPole (ap1 step S) c r (centered J x S j U) := by
  have a := fst_pair (Γ := Γ) (pairT J S) (pairT U (pairT r c))
  have b := snd_pair (Γ := Γ) (pairT J S) (pairT U (pairT r c))
  unfold packed
  ipra_congr (weightedPole (ap1 step (var 0)) (var 1) (var 2)
    (centered (var 3) (var 4) (var 0) (var 5) (var 6)) : PTm 7)
    with [a.sndE,b.sndE.sndE,b.sndE.fstE,a.fstE,.eqRefl x,.eqRefl j,b.fstE] using [data]

private theorem horizontal_step_at (S : PTm n) :
    Γ ⊢[PRAAx] ap1 horizontalStepF S ≐ horizontalStep S := by
  simpa only [horizontalStepF,ap1,subst_horizontalStep,Syn.subst_var,Matrix.cons_val_zero] using
    toPR_eq (Γ := Γ) (horizontalStep (var 0) : PTm 1) ![S]

private theorem vertical_step_at (S : PTm n) :
    Γ ⊢[PRAAx] ap1 verticalStepF S ≐ contourStep S := by
  simpa only [verticalStepF,ap1,subst_contourStep,Syn.subst_var,Matrix.cons_val_zero] using
    toPR_eq (Γ := Γ) (contourStep (var 0) : PTm 1) ![S]

theorem horizontal_at (x j J S U r c : PTm n) :
    Γ ⊢[PRAAx] ap3 horizontalF x j (data J S U r c) ≐ weightedPole (horizontalStep S) c r (centered J x S j U) := by
  let d := data J S U r c
  have run : Γ ⊢[PRAAx] ap3 horizontalF x j d ≐ packed horizontalStepF x j d := by
    simpa only [horizontalF,ap3,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one] using
      toPR_eq (Γ := Γ) (packed horizontalStepF (var 0) (var 1) (var 2) : PTm 3) ![x,j,d]
  exact run.eqTrans ((packed_at horizontalStepF x j J S U r c).eqTrans
    (qmul_congr (qmul_congr (horizontal_step_at S) (.eqRefl _)) (.eqRefl _)))

theorem vertical_at (x j J S U r c : PTm n) :
    Γ ⊢[PRAAx] ap3 verticalF j x (data J S U r c) ≐ weightedPole (contourStep S) c r (centered J x S j U) := by
  let d := data J S U r c
  have run : Γ ⊢[PRAAx] ap3 verticalF j x d ≐ packed verticalStepF x j d := by
    simpa only [verticalF,ap3,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one] using
      toPR_eq (Γ := Γ) (packed verticalStepF (var 1) (var 0) (var 2) : PTm 3) ![j,x,d]
  exact run.eqTrans ((packed_at verticalStepF x j J S U r c).eqTrans
    (qmul_congr (qmul_congr (vertical_step_at S) (.eqRefl _)) (.eqRefl _)))

private def rowMatch (f : PR 3) (a b u R V M i c : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶
    ap3 f (Syn.shift a+var 0) (Syn.shift b) (Syn.shift u) ≐
      qmul (Syn.shift c) (reciprocal (qsub (entry (Syn.shift V) (var 0)) (entry (Syn.shift R) (Syn.shift i)))))

private theorem matched_segment (f : PR 3) (a b u R V M i c : PTm n)
    (h : Γ ⊢[PRAAx] rowMatch f a b u R V M i c) :
    Γ ⊢[PRAAx] segment f a b u M ≐ qmul c (poleSum R V M i) := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded (segmentBody f) weightedPoleBody M (segmentData a b u)
    (weightedPoleData R V i c) (.allI (.impI ?_))).eqTrans (weighted_pole_sum R V M i c)
  let s (z : PTm n) := Syn.shift z
  let j : PTm (n+1) := var 0
  let Δ := lt j (s M) :: Γ.map Fm.shift
  have h' : Δ ⊢[PRAAx] ap3 f (s a+j) (s b) (s u) ≐
      qmul (s c) (reciprocal (qsub (entry (s V) j) (entry (s R) (s i)))) := .impE h.allOpen.wk Prf.hyp0
  simpa only [s,j,Δ,Syn.shift,subst_segmentData,subst_weightedPoleData] using
    (segment_at (Γ := Δ) f (s a) (s b) (s u) j).eqTrans
      (h'.eqTrans (weighted_pole_at (s R) (s V) (s i) (s c) j).eqSymm)

private theorem weighted_query_congr (step c r : PTm n) {z z' : PTm n} (h : Γ ⊢[PRAAx] z ≐ z') :
    Γ ⊢[PRAAx] weightedPole step c r z ≐ weightedPole step c r z' := by
  ipra_congr (weightedPole (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl step,.eqRefl c,.eqRefl r,h]

theorem bottom_segment (J S L U R i c : PTm n) :
    Γ ⊢[PRAAx] segment horizontalF L zero (data J S U (entry R i) c) (rowCount S L) ≐
      qmul (qmul (horizontalStep S) c) (poleSum R (RetainedHorizontalContourFold.queryRows J S L zero U) (rowCount S L) i) := by
  refine matched_segment _ _ _ _ _ _ _ _ _ (.allI (.impI ?_))
  let s (z : PTm n) := Syn.shift z
  let j : PTm (n+1) := var 0
  let Δ := lt j (rowCount (s S) (s L)) :: Γ.map Fm.shift
  let r := entry (s R) (s i)
  have lookup := RetainedHorizontalContourFold.query_lookup (Γ := Δ) (s J) (s S) (s L) zero (s U) j Prf.hyp0
  have e := (horizontal_at (Γ := Δ) (s L+j) zero (s J) (s S) (s U) r (s c)).eqTrans
    (weighted_query_congr _ _ _ lookup.eqSymm)
  simpa [s,j,Δ,r,Syn.shift,weightedPole] using e

theorem top_segment (J S L U R i c : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] segment horizontalF L (two*U) (data J S U (entry R i) c) (rowCount S L) ≐
      qmul (qmul (horizontalStep S) c) (poleSum R (RetainedHorizontalContourFold.queryRows J S L U zero) (rowCount S L) i) := by
  refine matched_segment _ _ _ _ _ _ _ _ _ (.allI (.impI ?_))
  let s (z : PTm n) := Syn.shift z
  let j : PTm (n+1) := var 0
  let Δ := lt j (rowCount (s S) (s L)) :: Γ.map Fm.shift
  let r := entry (s R) (s i)
  have lookup := RetainedHorizontalContourFold.query_lookup (Γ := Δ) (s J) (s S) (s L) (s U) zero j Prf.hyp0
  have corner := upper_corner (Γ := Δ) (s J) (s L+j) (s S) (s U) (Order.shift_one_le hS).wk
  have e := (horizontal_at (Γ := Δ) (s L+j) (two*s U) (s J) (s S) (s U) r (s c)).eqTrans
    (weighted_query_congr _ _ _ (corner.eqTrans lookup.eqSymm))
  simpa [s,j,Δ,r,Syn.shift,weightedPole] using e

theorem left_segment (J S L U R i c : PTm n) :
    Γ ⊢[PRAAx] segment verticalF zero L (data J S U (entry R i) c) (two*U) ≐
      qmul (qmul (contourStep S) c) (poleSum R (RetainedLeftContourFold.queryRows J S L U) (two*U) i) := by
  refine matched_segment _ _ _ _ _ _ _ _ _ (.allI (.impI ?_))
  let s (z : PTm n) := Syn.shift z
  let j : PTm (n+1) := var 0
  let Δ := lt j (two*s U) :: Γ.map Fm.shift
  let r := entry (s R) (s i)
  let d := data (s J) (s S) (s U) r (s c)
  have lookup := RetainedLeftContourFold.query_lookup (Γ := Δ) (s J) (s S) (s L) (s U) j Prf.hyp0
  have e := (congrAp3 verticalF (zero_add (Γ := Δ) j) (.eqRefl (s L)) (.eqRefl d)).eqTrans
    ((vertical_at (s L) j (s J) (s S) (s U) r (s c)).eqTrans (weighted_query_congr _ _ _ lookup.eqSymm))
  simpa [s,j,Δ,r,d,Syn.shift,weightedPole] using e

theorem window_query (J S H U j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hj : Γ ⊢[PRAAx] lt j (two*U)) :
    Γ ⊢[PRAAx] entry (windowQueries J S H U) j ≐ centered J (two*S) S j U := by
  let a := monus (S*H) U
  let x := two*S
  let e := centered J x S j U
  let z := QuadraticRightBoxGrid.centeredVertex J S H x (a+j)
  have ea : Γ ⊢[PRAAx] a+U ≐ S*H := (add_comm _ _).eqTrans (eq_add_of_le hU).eqSymm
  have cnt : Γ ⊢[PRAAx] le (a+two*U) (RetainedRightContourRootSum.rowCount S H) := by
    apply le_of_eq_add (d := a)
    unfold RetainedRightContourRootSum.rowCount
    exact (congrMul (.eqRefl two) ea.eqSymm).eqTrans (by ipra_ring)
  have box : Γ ⊢[PRAAx] lt (a+j) (RetainedRightContourRootSum.rowCount S H) :=
    le_trans (le_congr (add_succ a j) (.eqRefl _) (add_le_add_left a hj)) cnt
  have query : Γ ⊢[PRAAx] entry (windowQueries J S H U) j ≐ z :=
    (GaussianRationalSumSegments.segment_lookup _ _ _ _ hj).eqTrans
      (RetainedRightContourRootSum.query_lookup J S H (a+j) box)
  let P := RightGridVertexTranslation.vertexNumerator J S H x (a+j)
  let C := code (⟨x,S*anchor J⟩ : ZT n) (⟨j,U⟩ : ZT n)
  have e' : Γ ⊢[PRAAx] GaussianRootAlgebra.equal P C := by
    apply equal_of_values
    · simp only [P,C,RightGridVertexTranslation.vertexNumerator,eval_re_code]
    · dsimp only [P,C,RightGridVertexTranslation.vertexNumerator]
      rw [eval_im_code,eval_im_code]
      simp only [ZT.toZ]
      have q := natEq ea
      simp only [Q.mk_add,Q.mk_mul,map_add,map_mul] at q
      ipra_simps
      linear_combination q
  have c : Γ ⊢[PRAAx] GaussianRationalHorner.canonical z := GaussianRationalHorner.canonical_pair _ _
    (RationalNormalForm.normalize_well_formed _ _ hS) (RationalNormalForm.normalize_well_formed _ _ hS)
  exact query.eqTrans (canonical_unique z e _ _ c (ofGaussian_canonical C S hS) hS
    (represents_congr (.eqRefl _) e' (.eqRefl _) (RightGridVertexTranslation.centered_vertex_represents J S H x (a+j) hS))
    (ofGaussian_represents C S hS))

ipra_subst windowQueries [GaussianRationalSumSegments.subst_segment,RetainedRightContourRootSum.subst_queryRows]

theorem right_segment (J S H U R i c : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H)) :
    Γ ⊢[PRAAx] segment verticalF zero (two*S) (data J S U (entry R i) c) (two*U) ≐
      qmul (qmul (contourStep S) c) (poleSum R (windowQueries J S H U) (two*U) i) := by
  refine matched_segment _ _ _ _ _ _ _ _ _ (.allI (.impI ?_))
  let s (z : PTm n) := Syn.shift z
  let j : PTm (n+1) := var 0
  let Δ := lt j (two*s U) :: Γ.map Fm.shift
  let r := entry (s R) (s i)
  let d := data (s J) (s S) (s U) r (s c)
  have hu : Δ ⊢[PRAAx] le (s U) (s S*s H) := by simpa [s,Fm.shift,Syn.shift] using hU.shift.wk
  have lookup := window_query (Γ := Δ) (s J) (s S) (s H) (s U) j (Order.shift_one_le hS).wk hu Prf.hyp0
  have e := (congrAp3 verticalF (zero_add (Γ := Δ) j) (.eqRefl (two*s S)) (.eqRefl d)).eqTrans
    ((vertical_at (two*s S) j (s J) (s S) (s U) r (s c)).eqTrans (weighted_query_congr _ _ _ lookup.eqSymm))
  simpa [s,j,Δ,r,d,Syn.shift,weightedPole] using e

/-- The constant-residue part of the four exact original root columns. -/
def originalPole (p y h J S L U H R i : PTm n) : PTm n :=
  let c := rootKernel p y h J (entry R i)
  let b := qmul (horizontalStep S) c
  let a := qmul (contourStep S) c
  signed (qmul b (poleSum R (RetainedHorizontalContourFold.queryRows J S L zero U) (rowCount S L) i))
    (qmul b (poleSum R (RetainedHorizontalContourFold.queryRows J S L U zero) (rowCount S L) i))
    (qmul a (poleSum R (windowQueries J S H U) (two*U) i))
    (qmul a (poleSum R (RetainedLeftContourFold.queryRows J S L U) (two*U) i))

/-- Same original root occurrence, original residue coefficient and
original query arrays, expressed as one exactly subdividable rectangle. -/
theorem original_constant_pole (p y h J S L U H R i : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hU : Γ ⊢[PRAAx] le U (S*H)) :
    let r := entry R i
    let c := rootKernel p y h J r
    Γ ⊢[PRAAx] rectangle horizontalF verticalF L zero (data J S U r c) (rowCount S L) (two*U) ≐
      originalPole p y h J S L U H R i := by
  let r := entry R i
  let c := rootKernel p y h J r
  have b := bottom_segment (Γ := Γ) J S L U R i c
  have t := (segment_congr (Γ := Γ) horizontalF (.eqRefl L) (zero_add (two*U)) (.eqRefl _) (.eqRefl _)).eqTrans
    (top_segment J S L U R i c hS)
  have a := (segment_congr (Γ := Γ) verticalF (.eqRefl zero) (eq_add_of_le hL).eqSymm (.eqRefl _) (.eqRefl _)).eqTrans
    (right_segment J S H U R i c hS hU)
  have l := left_segment (Γ := Γ) J S L U R i c
  exact qsub_congr (GaussianRationalSyntheticDivision.qadd_congr (qsub_congr b t) a) l

/-- A constant circular pole contribution, sampled on the four strips
and the central square around the prescribed pole. -/
def trimmedConstantPole (J S L U r c K : PTm n) : PTm n :=
  let Sd := S*rawDen r
  let Ld := L*rawDen r
  let Ud := U*rawDen r
  let x := centerX J S r
  let y₀ := centerY S U r
  let u := data J (K*Sd) (K*Ud) r c
  let box := rectangle horizontalF verticalF
  let A := squareLower K x
  let B := squareLower K y₀
  let w := two*K
  let H := two*(K*Ud)
  qadd (box (K*Ld) zero u (before K Ld x) H)
    (qadd
      (qadd (box A zero u w (before K zero y₀))
        (qadd (box A B u w w) (box A (squareUpper K y₀) u w (after K y₀ (two*Ud)))))
      (box (squareUpper K x) zero u (after K x (two*Sd)) H))

/-- The same weighted pole sampled on the four exterior strips and
central square around this one returned root occurrence. -/
def trimmedPole (p y h J S L U R i K : PTm n) : PTm n :=
  let r := entry R i
  trimmedConstantPole J S L U r (rootKernel p y h J r) K

/-- Exact subdivision of the refined original constant-pole fold
around its literal interior square. The coefficient is untouched. -/
theorem original_constant_pole_trim (p y h J S L U H R i K : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hK : Γ ⊢[PRAAx] le one K)
    (hi : Γ ⊢[PRAAx] strictInterior J S L U (entry R i)) :
    let D := rawDen (entry R i)
    Γ ⊢[PRAAx] originalPole p y h J (K*(S*D)) (K*(L*D)) (K*(U*D)) H R i ≐
      trimmedPole p y h J S L U R i K := by
  let r := entry R i
  let D := rawDen r
  have hp : Γ ⊢[PRAAx] le one (K*(S*D)) :=
    positive_product _ _ hK (positive_product _ _ hS (raw_den_positive r))
  have hl : Γ ⊢[PRAAx] le (K*(L*D)) (two*(K*(S*D))) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left K (mul_le_mul_right D hL))
  have hu : Γ ⊢[PRAAx] le (K*(U*D)) (K*(S*D)*H) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left K (mul_le_mul_right D hU))
  exact (original_constant_pole p y h J _ _ _ H R i hp hl hu).eqSymm.eqTrans
    (trim_selected horizontalF verticalF (data J (K*(S*D)) (K*(U*D)) r (rootKernel p y h J r))
      J S L U r K hS hi)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorWeightedPole
