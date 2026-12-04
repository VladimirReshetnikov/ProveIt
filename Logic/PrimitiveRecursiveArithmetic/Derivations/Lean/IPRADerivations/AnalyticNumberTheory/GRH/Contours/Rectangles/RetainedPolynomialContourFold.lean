import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedPolynomialContourCells

/-! # The finite polynomial contribution on the original signed rectangle -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPolynomialContourFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalSyntheticDivision (canonicalCoefficients subst_canonicalCoefficients)
open GaussianRationalRiemannRefinement (termsDistance)
open RetainedHorizontalContourGeometry (rowCount row_index_bounds subst_rowCount)
open RetainedRectangleSubdivision (rectangle segmentBody segmentData subst_segmentData segment_at)
open RetainedRectanglePrimitiveSubdivision (advance transpose rectangle_error)
open RetainedPolynomialPrimitive (primitive subst_primitive)
open RetainedPolynomialPrimitiveCell (errorConstant)
open RetainedPolynomialContourCells (horizontalF verticalF evaluatorF data subst_data horizontal_cell vertical_cell)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst errorConstant [GaussianRationalUniformFirstOrderPolynomial.subst_constant]

def fold (C S L U : PTm n) : PTm n :=
  rectangle horizontalF verticalF L zero (data C S U) (rowCount S L) (two*U)

private theorem horizontal_rows (C N S L a U H : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ N) (hc : Γ ⊢[PRAAx] canonicalCoefficients C)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hlo : Γ ⊢[PRAAx] le S (num 4*L)) (ha : Γ ⊢[PRAAx] le a (two*U))
    (hU : Γ ⊢[PRAAx] le U (S*H)) :
    Γ ⊢[PRAAx] termsDistance (segmentBody horizontalF) (segmentBody (advance evaluatorF)) (rowCount S L)
      (segmentData L a (data C S U)) (segmentData L a (data (primitive C N) S U))
      (errorConstant C N (H+two)) (S*S) := by
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (rowCount (s S) (s L)) :: Γ.map Fm.shift
  let x := s L+i
  let P := primitive (s C) (s N)
  have len : Δ ⊢[PRAAx] length (s C) ≐ succ (s N) := by simpa [Δ,s,Fm.shift,Syn.shift] using hC.shift.wk
  have can : Δ ⊢[PRAAx] canonicalCoefficients (s C) :=
    by simpa only [Δ,s,Fm.shift,Syn.shift,subst_canonicalCoefficients] using hc.shift.wk
  have hL' : Δ ⊢[PRAAx] le (s L) (two*s S) := by simpa [Δ,s,Fm.shift,Syn.shift] using hL.shift.wk
  have h₀ : Δ ⊢[PRAAx] le (s S) (num 4*s L) := by simpa [Δ,s,Fm.shift,Syn.shift] using hlo.shift.wk
  have ha' : Δ ⊢[PRAAx] le (s a) (two*s U) := by simpa [Δ,s,Fm.shift,Syn.shift] using ha.shift.wk
  have hU' : Δ ⊢[PRAAx] le (s U) (s S*s H) := by simpa [Δ,s,Fm.shift,Syn.shift] using hU.shift.wk
  have b := row_index_bounds (s S) (s L) i hL' Prf.hyp0
  have d := horizontal_cell (s C) (s N) x (s S) (s a) (s U) (s H) len can (Order.shift_one_le hS).wk
    (le_trans h₀ (mul_le_mul_left (num 4) b.andE₁)) b.andE₂ ha' hU'
  have left := segment_at (Γ := Δ) horizontalF (s L) (s a) (data (s C) (s S) (s U)) i
  have right := segment_at (Γ := Δ) (advance evaluatorF) (s L) (s a) (data P (s S) (s U)) i
  simpa [s,i,Δ,P,Syn.shift] using distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) d

private theorem vertical_rows (C N S L x U H : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ N) (hc : Γ ⊢[PRAAx] canonicalCoefficients C)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L x)
    (hlo : Γ ⊢[PRAAx] le S (num 4*L)) (hx : Γ ⊢[PRAAx] le x (two*S))
    (hU : Γ ⊢[PRAAx] le U (S*H)) :
    Γ ⊢[PRAAx] termsDistance (segmentBody verticalF) (segmentBody (advance (transpose evaluatorF))) (two*U)
      (segmentData zero x (data C S U)) (segmentData zero x (data (primitive C N) S U))
      (errorConstant C N (H+two)) (S*S) := by
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (two*s U) :: Γ.map Fm.shift
  let P := primitive (s C) (s N)
  have len : Δ ⊢[PRAAx] length (s C) ≐ succ (s N) := by simpa [Δ,s,Fm.shift,Syn.shift] using hC.shift.wk
  have can : Δ ⊢[PRAAx] canonicalCoefficients (s C) :=
    by simpa only [Δ,s,Fm.shift,Syn.shift,subst_canonicalCoefficients] using hc.shift.wk
  have hL' : Δ ⊢[PRAAx] le (s L) (s x) := by simpa [Δ,s,Fm.shift,Syn.shift] using hL.shift.wk
  have h₀ : Δ ⊢[PRAAx] le (s S) (num 4*s L) := by simpa [Δ,s,Fm.shift,Syn.shift] using hlo.shift.wk
  have hx' : Δ ⊢[PRAAx] le (s x) (two*s S) := by simpa [Δ,s,Fm.shift,Syn.shift] using hx.shift.wk
  have hU' : Δ ⊢[PRAAx] le (s U) (s S*s H) := by simpa [Δ,s,Fm.shift,Syn.shift] using hU.shift.wk
  have d := vertical_cell (s C) (s N) (s x) (s S) i (s U) (s H) len can (Order.shift_one_le hS).wk
    (le_trans h₀ (mul_le_mul_left (num 4) hL')) hx' Prf.hyp0 hU'
  have left := (segment_at (Γ := Δ) verticalF zero (s x) (data (s C) (s S) (s U)) i).eqTrans
    (congrAp3 verticalF (zero_add i) (.eqRefl _) (.eqRefl _))
  have right := (segment_at (Γ := Δ) (advance (transpose evaluatorF)) zero (s x) (data P (s S) (s U)) i).eqTrans
    (congrAp3 (advance (transpose evaluatorF)) (zero_add i) (.eqRefl _) (.eqRefl _))
  simpa [s,i,Δ,P,Syn.shift] using distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) d

/-- The original orientation and four mesh dimensions give an absolute
error after summing the same primitive's telescoping differences. -/
theorem signed_bound (C N S L U H : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ N) (hc : Γ ⊢[PRAAx] canonicalCoefficients C)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hlo : Γ ⊢[PRAAx] le S (num 4*L)) (hU : Γ ⊢[PRAAx] le U (S*H)) :
    Γ ⊢[PRAAx] distanceBounded (fold C S L U) qzero
      (two*(rowCount S L+two*U)*errorConstant C N (H+two)) (S*S) := by
  let P := primitive C N
  let W := rowCount S L
  let V := two*U
  let E := errorConstant C N (H+two)
  have raw := rectangle_error horizontalF verticalF evaluatorF L zero (data C S U) (data P S U) W V
    E E E E (S*S) (positive_product _ _ hS hS)
    (horizontal_rows C N S L zero U H hC hc hS hL hlo (zero_le _) hU)
    (horizontal_rows C N S L (zero+V) U H hC hc hS hL hlo
      (le_congr (zero_add _).eqSymm (.eqRefl _) (le_refl _)) hU)
    (vertical_rows C N S L (L+W) U H hC hc hS (le_add_right _ _) hlo
      (le_congr (eq_add_of_le hL) (.eqRefl _) (le_refl _)) hU)
    (vertical_rows C N S L L U H hC hc hS (le_refl _) hlo hL hU)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by dsimp [W,V,E]; ipra_ring) (.eqRefl _) raw

def meshFloor (C N H V : PTm n) : PTm n :=
  (num 4*(H+one))*errorConstant C N (H+two)*V

/-- The finite error of the full polynomial contour is at most 1/V on
the same original mesh once its explicit quadratic cost has been paid. -/
theorem signed_tolerance (C N S L U H V : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ N) (hc : Γ ⊢[PRAAx] canonicalCoefficients C)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hlo : Γ ⊢[PRAAx] le S (num 4*L)) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hV : Γ ⊢[PRAAx] le one V) (hm : Γ ⊢[PRAAx] le (meshFloor C N H V) S) :
    Γ ⊢[PRAAx] distanceBounded (fold C S L U) qzero one V := by
  let E := errorConstant C N (H+two)
  have count : Γ ⊢[PRAAx] le (two*(rowCount S L+two*U)) (num 4*(H+one)*S) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (mul_le_mul_left two (add_le_add₂ (Common.monus_le_self (two*S) L) (mul_le_mul_left two hU)))
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hS hS) hV
    (le_trans (mul_le_mul_right V (mul_le_mul_right E count))
      (le_congr (by dsimp [meshFloor]; ipra_ring) (one_mul _).eqSymm (mul_le_mul_right S hm)))
    (signed_bound C N S L U H hC hc hS hL hlo hU)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPolynomialContourFold
