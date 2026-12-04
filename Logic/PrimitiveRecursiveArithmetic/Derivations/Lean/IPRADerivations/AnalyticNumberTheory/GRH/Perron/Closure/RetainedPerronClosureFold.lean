import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronClosureCells
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedPolynomialContourFold
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRegularContourColumns

/-! The signed Perron closure on the original rational chart, decomposed into
the regular polynomial and the constant residues at zero and minus one. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronClosureFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qzero qadd qmul evaluate subst_qzero subst_qadd subst_qmul subst_evaluate)
open GaussianRationalMetric (qsub qnegative subst_qsub subst_qnegative)
open GaussianRationalReciprocal (reciprocal subst_reciprocal)
open GaussianRationalLowerBounds (lower)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalSyntheticDivision (qone subst_qone qadd_congr qsub_congr)
open GaussianInverseBinomialRows (pairAddBody pair_add_at pair_sum_add)
open RetainedHorizontalContourGeometry (point centered subst_point subst_centered rowCount)
open RetainedInteriorWeightedPole (horizontalStep subst_horizontalStep)
open RetainedRightContourRootSum (contourStep subst_contourStep)
open RetainedRectangleSubdivision (rectangle segment segmentBody segmentData segment_at subst_segmentData)
open RetainedPerronRationalWinding (chartDilation chartDenominator chartLeft chartPole chartPoleNumerator)
open RetainedPerronRegularChartBuffer (chartRegularBuffer physicalArgument physicalShift)
open RetainedPerronClosureCells (closureCell closure_cell_split)
open RetainedPerronTwoPoleWinding (poleRectangle)
open RetainedPerronWindingGeometry (closingScale poleNumerator)
open RetainedPerronTwoPoleAlgebra (regularBuffer)
open GaussianRationalSyntheticDivision (subst_quotient)
open GaussianRationalCoefficientScaling (subst_scaled)
open GaussianRationalPolynomialDilation (subst_dilated)
open GaussianRationalTranslation (subst_translated)
open RetainedRectangleAntiderivative (signed)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def closureData (C M S U : PTm n) : PTm n := pairT (pairT C M) (pairT S U)

ipra_subst closureData

private def rowValue (a b C M S U : PTm n) (left horizontal : Bool) : PTm n :=
  let x := if horizontal then a else b
  let j := if horizontal then b else a
  let step := if horizontal then horizontalStep S else contourStep S
  closureCell C M (point x S j U) step left

private def packed (a b u : PTm n) (left horizontal : Bool) : PTm n :=
  rowValue a b (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u)) left horizontal

private theorem subst_rowValue {m : ℕ} (σ : Fin n → PTm m) (a b C M S U : PTm n)
    (left horizontal : Bool) :
    Syn.subst σ (rowValue a b C M S U left horizontal) =
      rowValue (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ C) (Syn.subst σ M) (Syn.subst σ S)
        (Syn.subst σ U) left horizontal := by
  cases left <;> cases horizontal <;>
    simp only [rowValue,closureCell,physicalArgument,physicalShift,chartDilation,closingScale,
      Bool.false_eq_true,if_false,if_true,subst_qadd,subst_qsub,subst_qmul,subst_reciprocal,subst_qone,
      subst_evaluate,subst_naturalPoint,subst_point,subst_horizontalStep,subst_contourStep,
      PTm.subst_add,PTm.subst_mul,PTm.subst_succ,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

private theorem subst_packed {m : ℕ} (σ : Fin n → PTm m) (a b u : PTm n)
    (left horizontal : Bool) :
    Syn.subst σ (packed a b u left horizontal) =
      packed (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ u) left horizontal := by
  simp only [packed,subst_rowValue,subst_fstT,subst_sndT]

theorem subst_chart_pole {m : ℕ} (σ : Fin n → PTm m) (J M S₀ U : PTm n) (left atZero : Bool) :
    Syn.subst σ (chartPole J M S₀ U left atZero) =
      chartPole (Syn.subst σ J) (Syn.subst σ M) (Syn.subst σ S₀) (Syn.subst σ U) left atZero := by
  cases left <;> cases atZero <;>
    simp only [chartPole,chartPoleNumerator,chartDenominator,chartDilation,closingScale,poleNumerator,
      Bool.false_eq_true,if_false,if_true,subst_centered,PTm.subst_add,PTm.subst_mul,PTm.subst_pred,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

private theorem subst_chart_regular {m : ℕ} (σ : Fin n → PTm m) (C d M : PTm n) (left : Bool) :
    Syn.subst σ (chartRegularBuffer C d M left) =
      chartRegularBuffer (Syn.subst σ C) (Syn.subst σ d) (Syn.subst σ M) left := by
  cases left <;>
    simp only [chartRegularBuffer,regularBuffer,physicalShift,chartDilation,closingScale,
      Bool.false_eq_true,if_false,if_true,subst_scaled,subst_dilated,subst_translated,subst_quotient,
      subst_qone,subst_qzero,subst_qnegative,subst_naturalPoint,PTm.subst_pred,PTm.subst_succ,
      PTm.subst_add,PTm.subst_mul,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

/-- The compiled rectangle row, with rightward horizontal cells and
upward vertical cells. The signed rectangle applies the boundary signs. -/
def rowF (left horizontal : Bool) : PR 3 := PTm.toPR (packed (var 0) (var 1) (var 2) left horizontal)

theorem closure_row_at (C M S U a b : PTm n) (left horizontal : Bool) :
    let x := if horizontal then a else b
    let j := if horizontal then b else a
    let step := if horizontal then horizontalStep S else contourStep S
    Γ ⊢[PRAAx] ap3 (rowF left horizontal) a b (closureData C M S U) ≐ closureCell C M (point x S j U) step left := by
  let u := closureData C M S U
  have run : Γ ⊢[PRAAx] ap3 (rowF left horizontal) a b u ≐ packed a b u left horizontal := by
    simpa only [rowF,ap3,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one] using
      toPR_eq (Γ := Γ) (packed (var 0) (var 1) (var 2) left horizontal : PTm 3) ![a,b,u]
  refine run.eqTrans ?_
  have p : Γ ⊢[PRAAx] fstT u ≐ pairT C M := fst_pair _ _
  have q : Γ ⊢[PRAAx] sndT u ≐ pairT S U := snd_pair _ _
  change Γ ⊢[PRAAx] rowValue a b (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    left horizontal ≐ rowValue a b C M S U left horizontal
  ipra_congr (rowValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) left horizontal : PTm 6)
    with [.eqRefl a,.eqRefl b,p.fstE,p.sndE,q.fstE,q.sndE] using [subst_rowValue]

private def regularF (horizontal : Bool) : PR 3 :=
  if horizontal then RetainedPolynomialContourCells.horizontalF else RetainedPolynomialContourCells.verticalF

private def poleF (horizontal : Bool) : PR 3 :=
  if horizontal then RetainedInteriorWeightedPole.horizontalF else RetainedInteriorWeightedPole.verticalF

private theorem regular_at (C S U a b : PTm n) (horizontal : Bool) :
    let x := if horizontal then a else b
    let j := if horizontal then b else a
    let step := if horizontal then horizontalStep S else contourStep S
    Γ ⊢[PRAAx] ap3 (regularF horizontal) a b (RetainedPolynomialContourCells.data C S U) ≐
      qmul step (evaluate C (point x S j U)) := by
  cases horizontal
  · exact RetainedPolynomialContourCells.vertical_at b a C S U
  · exact RetainedPolynomialContourCells.horizontal_at a b C S U

private theorem pole_at (J S U p c a b : PTm n) (horizontal : Bool) :
    let x := if horizontal then a else b
    let j := if horizontal then b else a
    let step := if horizontal then horizontalStep S else contourStep S
    Γ ⊢[PRAAx] ap3 (poleF horizontal) a b (RetainedInteriorWeightedPole.data J S U p c) ≐
      RetainedInteriorWeightedPole.weightedPole step c p (centered J x S j U) := by
  cases horizontal
  · exact RetainedInteriorWeightedPole.vertical_at b a J S U p c
  · exact RetainedInteriorWeightedPole.horizontal_at a b J S U p c

/-- The two affine pole margins over all of the cells in one segment. -/
def rowClearance (J S U p₀ p₁ V a b m : PTm n) (horizontal : Bool) : Fm PTm n :=
  let vary := Syn.shift a+var 0
  let x := if horizontal then vary else Syn.shift b
  let j := if horizontal then Syn.shift b else vary
  let w := centered (Syn.shift J) x (Syn.shift S) j (Syn.shift U)
  .all (lt (var 0) (Syn.shift m) ⟶
    lower (qsub w (Syn.shift p₀)) one (Syn.shift V) ⋏
    lower (qsub w (Syn.shift p₁)) one (Syn.shift V))

/-- Actual sampled signed sum of the physical rational kernel on the
dilated rational chart. No integral or limit enters this program. -/
def closureFold (C M S₀ U A : PTm n) (left : Bool) : PTm n :=
  let S := A*chartDenominator M S₀ left
  let L := A*chartLeft M S₀
  let H := A*U
  rectangle (rowF left true) (rowF left false) L zero (closureData C M S H) (rowCount S L) (two*H)

private theorem row_split (C d J M S₀ U A V a b m : PTm n) (left horizontal : Bool)
    (hd : Γ ⊢[PRAAx] le one d) (hC : Γ ⊢[PRAAx] length C ≐ succ (succ d))
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hV : Γ ⊢[PRAAx] le one V)
    (h : let S := A*chartDenominator M S₀ left
      Γ ⊢[PRAAx] rowClearance J S (A*U) (chartPole J M S₀ U left true)
        (chartPole J M S₀ U left false) V a b m horizontal) :
    let S := A*chartDenominator M S₀ left
    let H := A*U
    let R := chartRegularBuffer C d M left
    let c₀ := evaluate C qzero
    let c₁ := qnegative (evaluate C (qnegative qone))
    let p₀ := chartPole J M S₀ U left true
    let p₁ := chartPole J M S₀ U left false
    Γ ⊢[PRAAx] segment (rowF left horizontal) a b (closureData C M S H) m ≐
      qadd (segment (regularF horizontal) a b (RetainedPolynomialContourCells.data R S H) m)
        (qadd (segment (poleF horizontal) a b (RetainedInteriorWeightedPole.data J S H p₀ c₀) m)
          (segment (poleF horizontal) a b (RetainedInteriorWeightedPole.data J S H p₁ c₁) m)) := by
  let S := A*chartDenominator M S₀ left
  let H := A*U
  let R := chartRegularBuffer C d M left
  let c₀ := evaluate C qzero
  let c₁ := qnegative (evaluate C (qnegative qone))
  let p₀ := chartPole J M S₀ U left true
  let p₁ := chartPole J M S₀ U left false
  let f := rowF left horizontal
  let g := regularF horizontal
  let k := poleF horizontal
  let F := segmentBody f
  let G := segmentBody g
  let K := segmentBody k
  let df := closureData C M S H
  let dg := RetainedPolynomialContourCells.data R S H
  let d₀ := RetainedInteriorWeightedPole.data J S H p₀ c₀
  let d₁ := RetainedInteriorWeightedPole.data J S H p₁ c₁
  let e := segmentData a b df
  let eG := segmentData a b dg
  let e₀ := segmentData a b d₀
  let e₁ := segmentData a b d₁
  have sG := pair_sum_add (Γ := Γ) G (pairAddBody K K) m eG (pairT e₀ e₁)
  have sK := pair_sum_add (Γ := Γ) K K m e₀ e₁
  refine (GaussianRationalFiniteSum.sum_congr_bounded F (pairAddBody G (pairAddBody K K)) m e (pairT eG (pairT e₀ e₁))
    (.allI (.impI ?_))).eqTrans (sG.eqTrans (qadd_congr (.eqRefl _) sK))
  let s (x : PTm n) : PTm (n+1) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (s m) :: Γ.map Fm.shift
  let v := s a+i
  let w := s b
  let x := if horizontal then v else w
  let j := if horizontal then w else v
  let step := if horizontal then horizontalStep (s S) else contourStep (s S)
  have guards : Δ ⊢[PRAAx]
      lower (qsub (centered (s J) x (s S) j (s H)) (s p₀)) one (s V) ⋏
      lower (qsub (centered (s J) x (s S) j (s H)) (s p₁)) one (s V) :=
    .impE h.allOpen.wk Prf.hyp0
  have lift (t : Fm PTm n) (ht : Γ ⊢[PRAAx] t) : Δ ⊢[PRAAx] Fm.shift t := ht.shift.wk
  have shS : s S = s A*chartDenominator (s M) (s S₀) left := by
    cases left <;> simp only [s,S,chartDenominator,chartDilation,closingScale,Syn.shift,PTm.subst_mul,
      PTm.subst_add,PTm.subst_num,PTm.subst_succ,PTm.subst_zero,Bool.false_eq_true,if_false,if_true]
  have shH : s H = s A*s U := by simp only [s,H,Syn.shift,PTm.subst_mul]
  have shR : s R = chartRegularBuffer (s C) (s d) (s M) left := subst_chart_regular _ _ _ _ _
  have sh₀ : s p₀ = chartPole (s J) (s M) (s S₀) (s U) left true := subst_chart_pole _ _ _ _ _ _ _
  have sh₁ : s p₁ = chartPole (s J) (s M) (s S₀) (s U) left false := subst_chart_pole _ _ _ _ _ _ _
  have sc₀ : s c₀ = evaluate (s C) qzero := by simp only [s,c₀,Syn.shift,subst_evaluate,subst_qzero]
  have sc₁ : s c₁ = qnegative (evaluate (s C) (qnegative qone)) := by
    simp only [s,c₁,Syn.shift,subst_qnegative,subst_evaluate,subst_qone]
  have check :
      Δ ⊢[PRAAx] closureCell (s C) (s M) (point x (s S) j (s H)) step left ≐
        qadd (qmul step (evaluate (s R) (point x (s S) j (s H))))
          (qadd (RetainedInteriorWeightedPole.weightedPole step (s c₀) (s p₀) (centered (s J) x (s S) j (s H)))
            (RetainedInteriorWeightedPole.weightedPole step (s c₁) (s p₁) (centered (s J) x (s S) j (s H)))) := by
    simpa only [shS,shH,shR,sh₀,sh₁,sc₀,sc₁] using
      closure_cell_split (Γ := Δ) (s C) (s d) (s J) (s M) (s S₀) (s U) (s A) x j step (s V) left
        (by simpa only [s,Fm.shift,Syn.shift,subst_le,PTm.subst_num,PTm.subst_succ,PTm.subst_zero] using lift _ hd)
        (by simpa only [s,Fm.shift,Syn.shift,subst_length,PTm.subst_succ,Fm.subst_eq] using lift _ hC)
        (by simpa only [s,Fm.shift,Syn.shift,subst_le,PTm.subst_num,PTm.subst_succ,PTm.subst_zero] using lift _ hM)
        (by simpa only [s,Fm.shift,Syn.shift,subst_le,PTm.subst_num,PTm.subst_succ,PTm.subst_zero] using lift _ hS₀)
        (by simpa only [s,Fm.shift,Syn.shift,subst_le,PTm.subst_num,PTm.subst_succ,PTm.subst_zero] using lift _ hA)
        (by simpa only [s,Fm.shift,Syn.shift,subst_le,PTm.subst_num,PTm.subst_succ,PTm.subst_zero] using lift _ hV)
        (by simpa only [shS,shH,sh₀] using guards.andE₁)
        (by simpa only [shS,shH,sh₁] using guards.andE₂)
  have atF := segment_at (Γ := Δ) f (s a) (s b) (closureData (s C) (s M) (s S) (s H)) i
  have atG := segment_at (Γ := Δ) g (s a) (s b) (RetainedPolynomialContourCells.data (s R) (s S) (s H)) i
  have at₀ := segment_at (Γ := Δ) k (s a) (s b) (RetainedInteriorWeightedPole.data (s J) (s S) (s H) (s p₀) (s c₀)) i
  have at₁ := segment_at (Γ := Δ) k (s a) (s b) (RetainedInteriorWeightedPole.data (s J) (s S) (s H) (s p₁) (s c₁)) i
  have fval := atF.eqTrans (closure_row_at (Γ := Δ) (s C) (s M) (s S) (s H) v w left horizontal)
  have gval := atG.eqTrans (regular_at (Γ := Δ) (s R) (s S) (s H) v w horizontal)
  have pval₀ := at₀.eqTrans (pole_at (Γ := Δ) (s J) (s S) (s H) (s p₀) (s c₀) v w horizontal)
  have pval₁ := at₁.eqTrans (pole_at (Γ := Δ) (s J) (s S) (s H) (s p₁) (s c₁) v w horizontal)
  have pair := (pair_add_at (Γ := Δ) G (pairAddBody K K) i _ _).eqTrans
    (qadd_congr gval ((pair_add_at (Γ := Δ) K K i _ _).eqTrans (qadd_congr pval₀ pval₁)))
  have exactCell := fval.eqTrans (check.eqTrans pair.eqSymm)
  simpa only [e,eG,e₀,e₁,df,dg,d₀,d₁,s,i,Δ,Syn.shift,subst_segmentData,subst_pairT,subst_closureData,
    RetainedPolynomialContourCells.subst_data, RetainedInteriorWeightedPole.subst_data] using exactCell

/-- The exact finite closure: the regular chart fold plus the two
constant-residue pole folds on precisely the same mesh. -/
theorem closure_fold_split (C d J M S₀ U A V : PTm n) (left : Bool)
    (hd : Γ ⊢[PRAAx] le one d) (hC : Γ ⊢[PRAAx] length C ≐ succ (succ d))
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hV : Γ ⊢[PRAAx] le one V)
    (guards : let S := A*chartDenominator M S₀ left
      let L := A*chartLeft M S₀
      let H := A*U
      let W := rowCount S L
      let p₀ := chartPole J M S₀ U left true
      let p₁ := chartPole J M S₀ U left false
      Γ ⊢[PRAAx] rowClearance J S H p₀ p₁ V L zero W true ⋏
        rowClearance J S H p₀ p₁ V L (zero+two*H) W true ⋏
        rowClearance J S H p₀ p₁ V zero (L+W) (two*H) false ⋏
        rowClearance J S H p₀ p₁ V zero L (two*H) false) :
    let S := A*chartDenominator M S₀ left
    let L := A*chartLeft M S₀
    let H := A*U
    Γ ⊢[PRAAx] closureFold C M S₀ U A left ≐
      qadd (RetainedPolynomialContourFold.fold (chartRegularBuffer C d M left) S L H)
        (qadd (poleRectangle J S L H (chartPole J M S₀ U left true) (evaluate C qzero))
          (poleRectangle J S L H (chartPole J M S₀ U left false) (qnegative (evaluate C (qnegative qone))))) := by
  let S := A*chartDenominator M S₀ left
  let L := A*chartLeft M S₀
  let H := A*U
  let W := rowCount S L
  have bot := row_split C d J M S₀ U A V L zero W left true hd hC hM hS₀ hA hV guards.andE₁
  have top := row_split C d J M S₀ U A V L (zero+two*H) W left true hd hC hM hS₀ hA hV guards.andE₂.andE₁
  have rgt := row_split C d J M S₀ U A V zero (L+W) (two*H) left false hd hC hM hS₀ hA hV guards.andE₂.andE₂.andE₁
  have lft := row_split C d J M S₀ U A V zero L (two*H) left false hd hC hM hS₀ hA hV guards.andE₂.andE₂.andE₂
  unfold closureFold RetainedPolynomialContourFold.fold poleRectangle rectangle
  exact (qsub_congr (qadd_congr (qsub_congr bot top) rgt) lft).eqTrans
    ((RetainedRegularContourColumns.signed_add _ _ _ _ _ _ _ _).eqTrans
      (qadd_congr (.eqRefl _) (RetainedRegularContourColumns.signed_add _ _ _ _ _ _ _ _)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronClosureFold
