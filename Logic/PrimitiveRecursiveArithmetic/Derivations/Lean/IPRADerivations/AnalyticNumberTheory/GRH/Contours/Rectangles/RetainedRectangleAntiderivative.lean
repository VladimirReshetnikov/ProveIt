import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourGeometry
import IPRADerivations.Analysis.Series.Telescoping.GaussianRationalParameterTelescope
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalInverseQuadraticAlgebra

/-! # Exact primitive differences on the four original rectangle paths -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRectangleAntiderivative

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values)
open GaussianRationalHorner (qadd qzero ofGaussian_represents ofGaussian_canonical canonical_unique represents_congr)
open GaussianRationalMetric (qsub qnegative)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalParameterTelescope (forward forward_sum)
open RetainedHorizontalContourGeometry (centered subst_centered rowCount)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Sample a single primitive at the endpoints of each original
horizontal cell, oriented left to right. -/
def horizontalBody (f : PR 2) : PTm 2 :=
  let d := var 1
  let pj := fstT d
  let lx := fstT (sndT d)
  let ab := sndT (sndT d)
  ap2 f (fstT pj) (centered (sndT pj) (fstT lx+var 0) (sndT lx) (fstT ab) (sndT ab))

/-- Sample the same primitive along an original upward vertical edge. -/
def verticalBody (f : PR 2) : PTm 2 :=
  let d := var 1
  let pj := fstT d
  let lx := fstT (sndT d)
  ap2 f (fstT pj) (centered (sndT pj) (fstT lx) (sndT lx) (var 0) (sndT (sndT d)))

def horizontalData (p J x S a b : PTm n) : PTm n := pairT (pairT p J) (pairT (pairT x S) (pairT a b))
def verticalData (p J x S U : PTm n) : PTm n := pairT (pairT p J) (pairT (pairT x S) U)

ipra_subst horizontalData
ipra_subst verticalData

theorem horizontal_at (f : PR 2) (p J x S a b j : PTm n) :
    Γ ⊢[PRAAx] inst2 (horizontalBody f) j (horizontalData p J x S a b) ≐
      ap2 f p (centered J (x+j) S a b) := by
  simp only [horizontalBody,inst2,subst_ap2,subst_centered,PTm.subst_add,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have pJ := fst_pair (Γ := Γ) (pairT p J) (pairT (pairT x S) (pairT a b))
  have d := snd_pair (Γ := Γ) (pairT p J) (pairT (pairT x S) (pairT a b))
  ipra_congr (ap2 f (var 0) (centered (var 1) (var 2+var 3) (var 4) (var 5) (var 6)) : PTm 7)
    with [pJ.fstE,pJ.sndE,d.fstE.fstE,.eqRefl j,d.fstE.sndE,d.sndE.fstE,d.sndE.sndE] using [horizontalData]

theorem vertical_at (f : PR 2) (p J x S U j : PTm n) :
    Γ ⊢[PRAAx] inst2 (verticalBody f) j (verticalData p J x S U) ≐
      ap2 f p (centered J x S j U) := by
  simp only [verticalBody,inst2,subst_ap2,subst_centered,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have pJ := fst_pair (Γ := Γ) (pairT p J) (pairT (pairT x S) U)
  have d := snd_pair (Γ := Γ) (pairT p J) (pairT (pairT x S) U)
  ipra_congr (ap2 f (var 0) (centered (var 1) (var 2) (var 3) (var 4) (var 5)) : PTm 6)
    with [pJ.fstE,pJ.sndE,d.fstE.fstE,d.fstE.sndE,.eqRefl j,d.sndE] using [verticalData]

/-- The upper vertical endpoint is literally the same Gaussian rational
as the upper horizontal coordinate. -/
theorem upper_corner (J x S U : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] centered J x S (two*U) U ≐ centered J x S U zero := by
  let A := code (⟨x,S*anchor J⟩ : ZT n) (⟨two*U,U⟩ : ZT n)
  let B := code (⟨x,S*anchor J⟩ : ZT n) (⟨U,zero⟩ : ZT n)
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal A B := by
    apply equal_of_values
    · dsimp only [A,B]
      rw [eval_re_code,eval_re_code]
    · dsimp only [A,B]
      rw [eval_im_code,eval_im_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
  exact canonical_unique _ _ B S (ofGaussian_canonical _ _ hS) (ofGaussian_canonical _ _ hS) hS
    (represents_congr (.eqRefl _) e (.eqRefl _) (ofGaussian_represents A S hS)) (ofGaussian_represents B S hS)

def horizontalDifference (f : PR 2) (p J S L a b : PTm n) : PTm n :=
  sum (forward (horizontalBody f)) (rowCount S L) (horizontalData p J L S a b)

def verticalDifference (f : PR 2) (p J x S U : PTm n) : PTm n :=
  sum (forward (verticalBody f)) (two*U) (verticalData p J x S U)

/-- Counterclockwise sign convention for original upward vertical
edges and original left-to-right horizontal ones. -/
def signed (bottom top right left : PTm n) : PTm n := qsub (qadd (qsub bottom top) right) left

theorem horizontal_endpoints (f : PR 2) (p J S L a b : PTm n)
    (hL : Γ ⊢[PRAAx] le L (two*S)) :
    Γ ⊢[PRAAx] horizontalDifference f p J S L a b ≐
      qsub (ap2 f p (centered J (two*S) S a b)) (ap2 f p (centered J L S a b)) := by
  have r : Γ ⊢[PRAAx] L+rowCount S L ≐ two*S := (eq_add_of_le hL).eqSymm
  have se (i x : PTm n) (e : Γ ⊢[PRAAx] L+i ≐ x) :
      Γ ⊢[PRAAx] inst2 (horizontalBody f) i (horizontalData p J L S a b) ≐
        ap2 f p (centered J x S a b) := by
    refine (horizontal_at f p J L S a b i).eqTrans ?_
    ipra_congr (ap2 f (var 0) (centered (var 1) (var 2) (var 3) (var 4) (var 5)) : PTm 6)
      with [.eqRefl p,.eqRefl J,e,.eqRefl S,.eqRefl a,.eqRefl b]
  exact (forward_sum _ _ _).eqTrans (qsub_congr (se _ _ r) (se _ _ (add_zero L)))

theorem vertical_endpoints (f : PR 2) (p J x S U : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] verticalDifference f p J x S U ≐
      qsub (ap2 f p (centered J x S U zero)) (ap2 f p (centered J x S zero U)) := by
  have e : Γ ⊢[PRAAx] ap2 f p (centered J x S (two*U) U) ≐ ap2 f p (centered J x S U zero) :=
    congrAp2 f (.eqRefl p) (upper_corner J x S U hS)
  exact (forward_sum _ _ _).eqTrans (qsub_congr
    ((vertical_at f p J x S U (two*U)).eqTrans e) (vertical_at f p J x S U zero))

theorem corner_cancel (a b c d : PTm n) :
    Γ ⊢[PRAAx] signed (qsub b a) (qsub c d) (qsub c b) (qsub d a) ≐ qzero := by
  let x := qsub b a
  let y := qsub c d
  let z := qsub c b
  let w := qsub d a
  have e : Γ ⊢[PRAAx] qadd (qsub x y) z ≐ qsub (qadd z x) y :=
    (GaussianReciprocalHorner.qadd_commutative _ _).eqTrans
      (GaussianRationalSumAlgebra.qadd_associative z x (qnegative y)).eqSymm
  exact (qsub_congr e (.eqRefl w)).eqTrans
    ((GaussianRationalInverseQuadraticAlgebra.subtract_sum (qadd z x) y w).eqTrans
      ((qsub_congr (GaussianReconstructionRoots.difference_chain c b a)
        (GaussianReconstructionRoots.difference_chain c d a)).eqTrans (GaussianCoefficientNormOrder.qsub_self _)))

/-- The finite sum of exact primitive differences vanishes on the
literal selected rectangle. No limiting contour law enters this result. -/
theorem rectangle_telescope (f : PR 2) (p J S L U : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) :
    Γ ⊢[PRAAx] signed (horizontalDifference f p J S L zero U) (horizontalDifference f p J S L U zero)
      (verticalDifference f p J (two*S) S U) (verticalDifference f p J L S U) ≐ qzero := by
  have a := horizontal_endpoints f p J S L zero U hL
  have b := horizontal_endpoints f p J S L U zero hL
  have c := vertical_endpoints f p J (two*S) S U hS
  have d := vertical_endpoints f p J L S U hS
  exact (qsub_congr (qadd_congr (qsub_congr a b) c) d).eqTrans (corner_cancel _ _ _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRectangleAntiderivative
