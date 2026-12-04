import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedExteriorPoleRectangleGeometry
import IPRADerivations.Probability.MedianWeighted

/-! # Absolute finite contour bound for the exterior pole at zero -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorPoleRectangle

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianRationalHorner (qzero qadd qmul positive_product)
open GaussianRationalMetric (qsub distanceBounded)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianRationalParameterTelescope (forward forward_at)
open RetainedHorizontalContourGeometry (point subst_point centered rowCount subst_rowCount row_index_bounds top_span bottom_span)
open RetainedRightContourRootSum (contourStep subst_contourStep)
open RetainedExteriorPoleRectangleGeometry (physical_query horizontalStep subst_horizontalStep
  horizontal_displacement vertical_displacement horizontal_distance vertical_distance)
open RetainedExteriorPolePrimitiveStep (primitiveValue subst_primitiveValue cellErrorNumerator cellErrorDenominator
  primitive_cell_error)
open RetainedExteriorPoleDisk (scaleDenominator contractionNumerator scale_lower)
open RetainedRectangleAntiderivative (horizontalBody horizontalData subst_horizontalData horizontal_at
  verticalBody verticalData subst_verticalData vertical_at signed)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def primitiveData (H N J : PTm n) : PTm n := pairT (pairT H N) J

private def primitiveAt (H N J z : PTm n) : PTm n :=
  primitiveValue H N (qadd z (naturalPoint (anchor J)))

private def packed (p z : PTm n) : PTm n :=
  primitiveAt (fstT (fstT p)) (sndT (fstT p)) (sndT p) z

def primitiveF : PR 2 := PTm.toPR (packed (var 0) (var 1))

ipra_subst primitiveData
ipra_subst primitiveAt [subst_primitiveValue]
ipra_subst packed
ipra_subst cellErrorNumerator [contractionNumerator,scaleDenominator]
ipra_subst cellErrorDenominator [contractionNumerator,scaleDenominator]

private theorem primitive_at (H N J x S a b : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] ap2 primitiveF (primitiveData H N J) (centered J x S a b) ≐ primitiveValue H N (point x S a b) := by
  let p := primitiveData H N J
  let z := centered J x S a b
  have run : Γ ⊢[PRAAx] ap2 primitiveF p z ≐ packed p z := by
    simpa only [primitiveF,ap2,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      toPR_eq (Γ := Γ) (packed (var 0) (var 1) : PTm 2) ![p,z]
  have h := fst_pair (Γ := Γ) (pairT H N) J
  have j := snd_pair (Γ := Γ) (pairT H N) J
  have rd : Γ ⊢[PRAAx] packed (pairT (pairT H N) J) z ≐ primitiveAt H N J z := by
    unfold packed
    ipra_congr (primitiveAt (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [h.fstE,h.sndE,j,.eqRefl z] using [primitiveData]
  have phys : Γ ⊢[PRAAx] primitiveAt H N J z ≐ primitiveValue H N (point x S a b) := by
    unfold primitiveAt
    ipra_congr (primitiveValue (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl H,.eqRefl N,physical_query J x S a b hS]
  exact run.eqTrans (rd.eqTrans phys)

def horizontalPoleBody : PTm 2 :=
  let d := var 1
  let xs := fstT d
  let ab := sndT d
  qmul (horizontalStep (sndT xs)) (reciprocal (point (fstT xs+var 0) (sndT xs) (fstT ab) (sndT ab)))

def verticalPoleBody : PTm 2 :=
  let d := var 1
  let xs := fstT d
  qmul (contourStep (sndT xs)) (reciprocal (point (fstT xs) (sndT xs) (var 0) (sndT d)))

def horizontalPoleData (L S a b : PTm n) : PTm n := pairT (pairT L S) (pairT a b)
def verticalPoleData (x S U : PTm n) : PTm n := pairT (pairT x S) U

ipra_subst horizontalPoleData
ipra_subst verticalPoleData

theorem horizontal_pole_at (L S a b j : PTm n) :
    Γ ⊢[PRAAx] inst2 horizontalPoleBody j (horizontalPoleData L S a b) ≐
      qmul (horizontalStep S) (reciprocal (point (L+j) S a b)) := by
  simp only [horizontalPoleBody,inst2,GaussianRationalHorner.subst_qmul,GaussianRationalReciprocal.subst_reciprocal,
    subst_point,subst_horizontalStep,PTm.subst_add,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have l := fst_pair (Γ := Γ) (pairT L S) (pairT a b)
  have r := snd_pair (Γ := Γ) (pairT L S) (pairT a b)
  ipra_congr (qmul (horizontalStep (var 0)) (reciprocal (point (var 1+var 2) (var 0) (var 3) (var 4))) : PTm 5)
    with [l.sndE,l.fstE,.eqRefl j,r.fstE,r.sndE] using [horizontalPoleData]

theorem vertical_pole_at (x S U j : PTm n) :
    Γ ⊢[PRAAx] inst2 verticalPoleBody j (verticalPoleData x S U) ≐
      qmul (contourStep S) (reciprocal (point x S j U)) := by
  simp only [verticalPoleBody,inst2,GaussianRationalHorner.subst_qmul,GaussianRationalReciprocal.subst_reciprocal,
    subst_point,subst_contourStep,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have l := fst_pair (Γ := Γ) (pairT x S) U
  have r := snd_pair (Γ := Γ) (pairT x S) U
  ipra_congr (qmul (contourStep (var 0)) (reciprocal (point (var 1) (var 0) (var 2) (var 3))) : PTm 4)
    with [l.sndE,l.fstE,.eqRefl j,r] using [verticalPoleData]

theorem cell_error_denominator_positive (H N S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le one (cellErrorDenominator H N S) := by
  let C := scaleDenominator H
  let B := contractionNumerator H
  have hC : Γ ⊢[PRAAx] le one C := le_trans Common.one_le_two (scale_lower H)
  have hCS := positive_product _ _ hC hS
  have hB : Γ ⊢[PRAAx] le one B :=
    Common.one_le_monus_of_lt one (num 8*C)
      (le_trans (by ipra_le 14) (mul_le_mul_left (num 8) (scale_lower H)))
  exact positive_product _ _ (positive_product _ _ hCS hCS)
    (positive_product _ _ hS (le_trans hB (le_add_right B N)))

private theorem horizontal_local (H N J S L a b j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hl : Γ ⊢[PRAAx] le S (num 4*L)) (ht : Γ ⊢[PRAAx] le (ad b a) (H*S))
    (hj : Γ ⊢[PRAAx] lt j (rowCount S L)) :
    Γ ⊢[PRAAx] distanceBounded (inst2 horizontalPoleBody j (horizontalPoleData L S a b))
      (inst2 (forward (horizontalBody primitiveF)) j (horizontalData (primitiveData H N J) J L S a b))
      (cellErrorNumerator H N S) (cellErrorDenominator H N S) := by
  let x := L+j
  let p := primitiveData H N J
  let Q := primitiveValue H N (point (succ x) S a b)
  have hx := row_index_bounds S L j hL hj
  have low := le_trans hl (mul_le_mul_left (num 4) hx.andE₁)
  have lows := le_trans low (mul_le_mul_left (num 4) (le_succ_self x))
  have e₀ := (horizontal_at (Γ := Γ) primitiveF p J L S a b j).eqTrans (primitive_at H N J x S a b hS)
  have e₁ : Γ ⊢[PRAAx] inst2 (horizontalBody primitiveF) (succ j) (horizontalData p J L S a b) ≐ Q := by
    refine (horizontal_at _ _ _ _ _ _ _ _).eqTrans
      ((primitive_at H N J (L+succ j) S a b hS).eqTrans ?_)
    ipra_congr (primitiveValue (var 0) (var 1) (point (var 2) (var 3) (var 4) (var 5)) : PTm 6)
      with [.eqRefl H,.eqRefl N,add_succ L j,.eqRefl S,.eqRefl a,.eqRefl b]
  have h := primitive_cell_error H N x (succ x) S a b a b hS (le_of_lt hx.andE₂)
    hx.andE₂ low lows ht ht (horizontal_distance x S a b hS)
  have he := (qmul_congr (horizontal_displacement x S a b hS) (.eqRefl _)).eqTrans
    (horizontal_pole_at (Γ := Γ) L S a b j).eqSymm
  rw [forward_at]
  exact distance_symmetric _ _ _ _ (cell_error_denominator_positive H N S hS)
    (distance_congr (qsub_congr e₁ e₀).eqSymm he (.eqRefl _) (.eqRefl _) h)

private theorem vertical_local (H N J S x U j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le x (two*S))
    (hl : Γ ⊢[PRAAx] le S (num 4*x)) (hU : Γ ⊢[PRAAx] le U (H*S))
    (hj : Γ ⊢[PRAAx] lt j (two*U)) :
    Γ ⊢[PRAAx] distanceBounded (inst2 verticalPoleBody j (verticalPoleData x S U))
      (inst2 (forward (verticalBody primitiveF)) j (verticalData (primitiveData H N J) J x S U))
      (cellErrorNumerator H N S) (cellErrorDenominator H N S) := by
  let p := primitiveData H N J
  have hheight (i : PTm n) (hi : Γ ⊢[PRAAx] le i (two*U)) : Γ ⊢[PRAAx] le (ad U i) (H*S) :=
    le_trans (LeanProofs.IPRA.Probability.MedianWeighted.ad_le_of (le_add_left U i)
      (le_congr (.eqRefl _) (by ipra_ring) hi)) hU
  have h := primitive_cell_error H N x x S j U (succ j) U hS hx hx hl hl
    (hheight j (le_of_lt hj)) (hheight (succ j) hj) (vertical_distance x S j U hS)
  have e₀ := (vertical_at (Γ := Γ) primitiveF p J x S U j).eqTrans (primitive_at H N J x S j U hS)
  have e₁ := (vertical_at (Γ := Γ) primitiveF p J x S U (succ j)).eqTrans (primitive_at H N J x S (succ j) U hS)
  have he := (qmul_congr (vertical_displacement x S j U hS) (.eqRefl _)).eqTrans
    (vertical_pole_at (Γ := Γ) x S U j).eqSymm
  rw [forward_at]
  exact distance_symmetric _ _ _ _ (cell_error_denominator_positive H N S hS)
    (distance_congr (qsub_congr e₁ e₀).eqSymm he (.eqRefl _) (.eqRefl _) h)

ipra_subst ad [LeanProofs.IPRA.Probability.Variance.ad]

private theorem horizontal_rows (H N J S L a b : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hl : Γ ⊢[PRAAx] le S (num 4*L)) (ht : Γ ⊢[PRAAx] le (ad b a) (H*S)) :
    Γ ⊢[PRAAx] termsDistance horizontalPoleBody (forward (horizontalBody primitiveF))
      (rowCount S L) (horizontalPoleData L S a b) (horizontalData (primitiveData H N J) J L S a b)
      (cellErrorNumerator H N S) (cellErrorDenominator H N S) := by
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let j : PTm (n+1) := var 0
  let Δ := lt j (rowCount (s S) (s L)) :: Γ.map Fm.shift
  have h₀ : Δ ⊢[PRAAx] le one (s S) := (Order.shift_one_le hS).wk
  have h₁ : Δ ⊢[PRAAx] le (s L) (two*s S) := by simpa [s,Fm.shift,Syn.shift] using hL.shift.wk
  have h₂ : Δ ⊢[PRAAx] le (s S) (num 4*s L) := by simpa [s,Fm.shift,Syn.shift] using hl.shift.wk
  have h₃ : Δ ⊢[PRAAx] le (ad (s b) (s a)) (s H*s S) := by simpa [s,Fm.shift,Syn.shift] using ht.shift.wk
  have h₄ : Δ ⊢[PRAAx] lt j (rowCount (s S) (s L)) := Prf.hyp0
  simpa [Δ,j,s,Syn.shift] using horizontal_local (s H) (s N) (s J) (s S) (s L) (s a) (s b) j h₀ h₁ h₂ h₃ h₄

private theorem vertical_rows (H N J S x U : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le x (two*S))
    (hl : Γ ⊢[PRAAx] le S (num 4*x)) (hU : Γ ⊢[PRAAx] le U (H*S)) :
    Γ ⊢[PRAAx] termsDistance verticalPoleBody (forward (verticalBody primitiveF))
      (two*U) (verticalPoleData x S U) (verticalData (primitiveData H N J) J x S U)
      (cellErrorNumerator H N S) (cellErrorDenominator H N S) := by
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let j : PTm (n+1) := var 0
  let Δ := lt j (two*s U) :: Γ.map Fm.shift
  have h₀ : Δ ⊢[PRAAx] le one (s S) := (Order.shift_one_le hS).wk
  have h₁ : Δ ⊢[PRAAx] le (s x) (two*s S) := by simpa [s,Fm.shift,Syn.shift] using hx.shift.wk
  have h₂ : Δ ⊢[PRAAx] le (s S) (num 4*s x) := by simpa [s,Fm.shift,Syn.shift] using hl.shift.wk
  have h₃ : Δ ⊢[PRAAx] le (s U) (s H*s S) := by simpa [s,Fm.shift,Syn.shift] using hU.shift.wk
  have h₄ : Δ ⊢[PRAAx] lt j (two*s U) := Prf.hyp0
  simpa [Δ,j,s,Syn.shift] using vertical_local (s H) (s N) (s J) (s S) (s x) (s U) j h₀ h₁ h₂ h₃ h₄

def poleFold (S L U : PTm n) : PTm n := signed
  (sum horizontalPoleBody (rowCount S L) (horizontalPoleData L S zero U))
  (sum horizontalPoleBody (rowCount S L) (horizontalPoleData L S U zero))
  (sum verticalPoleBody (two*U) (verticalPoleData (two*S) S U))
  (sum verticalPoleBody (two*U) (verticalPoleData L S U))

/-- Absolute bound for the signed 1/z mesh sum on all four original
rectangle edges. The primitive depth is free and no root data are needed. -/
theorem pole_fold_bound (H N S L U : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hl : Γ ⊢[PRAAx] le S (num 4*L)) (hU : Γ ⊢[PRAAx] le U (H*S)) :
    Γ ⊢[PRAAx] distanceBounded (poleFold S L U) qzero
      (two*(rowCount S L+two*U)*cellErrorNumerator H N S) (cellErrorDenominator H N S) := by
  let J : PTm n := zero
  let p := primitiveData H N J
  have hb := horizontal_rows H N J S L zero U hS hL hl (le_congr (top_span U).eqSymm (.eqRefl _) hU)
  have ht := horizontal_rows H N J S L U zero hS hL hl (le_congr (bottom_span U).eqSymm (.eqRefl _) hU)
  have hr := vertical_rows H N J S (two*S) U hS (le_refl _)
    (le_trans hl (mul_le_mul_left (num 4) hL)) hU
  have hleft := vertical_rows H N J S L U hS hL hl hU
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (RetainedRectanglePrimitiveError.rectangle_error primitiveF horizontalPoleBody horizontalPoleBody
      verticalPoleBody verticalPoleBody p J S L U _ _ _ _ _ _ _ _ _ (cell_error_denominator_positive H N S hS)
      hS hL hb ht hr hleft)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorPoleRectangle
