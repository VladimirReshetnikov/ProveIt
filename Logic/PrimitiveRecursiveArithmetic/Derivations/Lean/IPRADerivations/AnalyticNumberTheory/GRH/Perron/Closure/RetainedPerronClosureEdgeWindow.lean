import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronClosureEdge
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Kernel.RetainedPerronRightNumeratorWindow

/-! The original vertical numerator window and the common Perron
segment of the two rational closures are exactly the same finite sum
after the prescribed scalar division. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronClosureEdgeWindow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qsub qnegative)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalReciprocal (reciprocal subst_reciprocal)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum_multiply)
open RetainedRectangleSubdivision (segment segmentBody segmentData segment_at subst_segmentData rectangle)
open RetainedHorizontalContourGeometry (rowCount subst_rowCount)
open RetainedRectangleAntiderivative (signed)
open RetainedPerronRationalWinding (chartLeft chartDenominator chartDilation)
open RetainedPerronWindingGeometry (closingScale)
open RetainedPerronClosureFold (rowF closureData subst_closureData closureFold)
open RetainedPerronClosureEdge (perronEdgeVertex perron_edge_cell_readback)
open RetainedPerronRightNumeratorWindow (rightNumeratorWindow windowData windowBody window_body_at subst_windowData)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The shared edge increases in the physical ordinate on both charts. -/
def closureEdgeFold (C M S₀ U A : PTm n) (left : Bool) : PTm n :=
  let Q := A*chartDenominator M S₀ left
  let V := A*U
  segment (rowF left false) zero (perronEdgeVertex M S₀ A left) (closureData C M Q V) (two*V)

private theorem subst_perron_edge_vertex {m : ℕ} (σ : Fin n → PTm m) (M S₀ A : PTm n) (left : Bool) :
    Syn.subst σ (perronEdgeVertex M S₀ A left) =
      perronEdgeVertex (Syn.subst σ M) (Syn.subst σ S₀) (Syn.subst σ A) left := by
  cases left <;> simp only [perronEdgeVertex,chartLeft,chartDenominator,chartDilation,closingScale,
    Bool.false_eq_true,if_true,if_false,subst_rowCount,PTm.subst_add,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]

/-- All terms of the original selected numerator window, with their
unchanged left-endpoint rule and the exact original denominator h. -/
theorem perron_edge_window_readback (C h J M S₀ H U A : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (hA : Γ ⊢[PRAAx] le one A) (hh : Γ ⊢[PRAAx] le one h)
    (hU : Γ ⊢[PRAAx] le U (S₀*H)) :
    Γ ⊢[PRAAx] qmul (reciprocal (naturalPoint h)) (closureEdgeFold C M S₀ U A left) ≐
      rightNumeratorWindow C h (A*S₀) H (A*U) := by
  let Q := A*chartDenominator M S₀ left
  let P := A*S₀
  let V := A*U
  let r := reciprocal (naturalPoint h)
  let x := perronEdgeVertex M S₀ A left
  let d := closureData C M Q V
  let f := rowF left false
  let b := segmentBody f
  let o := segmentData zero x d
  let a := monus (P*H) V
  let w := windowData C h P H a
  refine (sum_multiply (Γ := Γ) b r (two*V) o).eqSymm.eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded (multiplyBody b) windowBody (two*V) (pairT r o) w (.allI (.impI ?_)))
  let s (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (s (two*V)) :: Γ.map Fm.shift
  have lift (t : Fm PTm n) (ht : Γ ⊢[PRAAx] t) : Δ ⊢[PRAAx] Fm.shift t := ht.shift.wk
  have raw := perron_edge_cell_readback (Γ := Δ) (s C) (s h) (s J) (s M) (s S₀) (s H) (s U) (s A) i left
    (by simpa only [s,Fm.shift,Syn.shift,subst_le,PTm.subst_succ,PTm.subst_zero] using lift _ hM)
    (by simpa only [s,Fm.shift,Syn.shift,subst_le,PTm.subst_succ,PTm.subst_zero] using lift _ hS₀)
    (by simpa only [s,Fm.shift,Syn.shift,subst_le,PTm.subst_succ,PTm.subst_zero] using lift _ hA)
    (by simpa only [s,Fm.shift,Syn.shift,subst_le,PTm.subst_succ,PTm.subst_zero] using lift _ hh)
    (by simpa only [s,Fm.shift,Syn.shift,subst_le,PTm.subst_mul] using lift _ hU)
  have sx : s x = perronEdgeVertex (s M) (s S₀) (s A) left := subst_perron_edge_vertex _ _ _ _ _
  have sQ : s Q = s A*chartDenominator (s M) (s S₀) left := by
    cases left <;> simp only [s,Q,chartDenominator,chartDilation,closingScale,Bool.false_eq_true,
      if_true,if_false,Syn.shift,PTm.subst_mul,PTm.subst_add,PTm.subst_succ,PTm.subst_zero]
  have sV : s V = s A*s U := by simp only [s,V,Syn.shift,PTm.subst_mul]
  have sP : s P = s A*s S₀ := by simp only [s,P,Syn.shift,PTm.subst_mul]
  have sa : s a = monus (s P*s H) (s V) := by simp only [s,a,Syn.shift,PTm.subst_mul,PTm.subst_monus]
  have sr : s r = reciprocal (naturalPoint (s h)) := by
    simp only [s,r,Syn.shift,subst_naturalPoint,subst_reciprocal]
  have cell := (segment_at (Γ := Δ) f zero (s x) (closureData (s C) (s M) (s Q) (s V)) i).eqTrans
    (congrAp3 f (zero_add i) (.eqRefl _) (.eqRefl _))
  have original := window_body_at (Γ := Δ) (s C) (s h) (s P) (s H) (s a) i
  have traced : Δ ⊢[PRAAx] qmul (s r)
      (ap3 f i (s x) (closureData (s C) (s M) (s Q) (s V))) ≐
        RetainedPerronRightNumeratorCells.rightNumeratorCell (s C) (s h) (s P) (s H) (s a+i) := by
    simpa only [f,sx,sQ,sV,sP,sa,sr] using raw
  have eq := (multiply_body_at (Γ := Δ) b (s r) i (segmentData zero (s x) (closureData (s C) (s M) (s Q) (s V)))).eqTrans
    ((qmul_congr (.eqRefl (s r)) cell).eqTrans (traced.eqTrans original.eqSymm))
  simpa only [o,d,w,s,i,Δ,Syn.shift,subst_segmentData,subst_closureData,subst_windowData,subst_pairT,
    PTm.subst_zero] using eq

/-- The other three signed sides, with the upward Perron side
removed before the winding estimate is transferred. -/
def closureOtherSides (C M S₀ U A : PTm n) (left : Bool) : PTm n :=
  let S := A*chartDenominator M S₀ left
  let L := A*chartLeft M S₀
  let V := A*U
  let d := closureData C M S V
  let W := rowCount S L
  let X := two*V
  let h := rowF left true
  let f := rowF left false
  let horizontal := qsub (segment h L zero d W) (segment h L (zero+X) d W)
  if left then qsub horizontal (segment f zero L d X)
  else qadd horizontal (segment f zero (L+W) d X)

/-- Exact orientation of the two closures on the shared Perron line. -/
theorem closure_edge_orientation (C M S₀ U A : PTm n) (left : Bool) :
    let side := closureEdgeFold C M S₀ U A left
    let other := closureOtherSides C M S₀ U A left
    Γ ⊢[PRAAx] closureFold C M S₀ U A left ≐
      if left then qadd other side else qsub other side := by
  cases left
  · exact .eqRefl _
  · let S := A*chartDenominator M S₀ true
    let L := A*chartLeft M S₀
    let V := A*U
    let d := closureData C M S V
    let W := rowCount S L
    let X := two*V
    let h := rowF true true
    let f := rowF true false
    let b := qsub (segment h L zero d W) (segment h L (zero+X) d W)
    let a := segment f zero (L+W) d X
    let c := qnegative (segment f zero L d X)
    change Γ ⊢[PRAAx] qadd (qadd b a) c ≐ qadd (qadd b c) a
    exact (qadd_associative b a c).eqTrans
      ((qadd_congr (.eqRefl b) (qadd_commutative a c)).eqTrans (qadd_associative b c a).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronClosureEdgeWindow
