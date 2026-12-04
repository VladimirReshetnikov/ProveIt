import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedPolynomialPrimitiveCell
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectanglePhysicalBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectanglePrimitiveSubdivision
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedExteriorPoleRectangleGeometry

/-! # Actual mesh-cell programs for the finite contour polynomial -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPolynomialContourCells

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul evaluate subst_evaluate ofGaussian_canonical)
open GaussianRationalMetric (qsub distanceBounded)
open GaussianRationalSyntheticDivision (canonicalCoefficients qmul_congr qsub_congr)
open GaussianRationalDistanceOrder (distance_congr)
open RetainedRightContourRootSum (contourStep subst_contourStep)
open RetainedHorizontalContourGeometry (point subst_point)
open RetainedExteriorPoleRectangleGeometry (horizontalStep subst_horizontalStep
  horizontal_displacement vertical_displacement horizontal_distance vertical_distance)
open RetainedRealKernelPrecision (point_real_lower)
open RetainedRectanglePhysicalBounds (box_radius)
open RetainedPolynomialPrimitive (primitive)
open RetainedPolynomialPrimitiveCell (errorConstant cell_error)
open RetainedRectanglePrimitiveSubdivision (advance transpose advance_at transpose_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (C S U : PTm n) : PTm n := pairT C (pairT S U)

private def polynomialAt (x j u : PTm n) : PTm n :=
  evaluate (fstT u) (point x (fstT (sndT u)) j (sndT (sndT u)))

private def horizontalAt (x j u : PTm n) : PTm n :=
  qmul (horizontalStep (fstT (sndT u))) (polynomialAt x j u)

private def verticalAt (j x u : PTm n) : PTm n :=
  qmul (contourStep (fstT (sndT u))) (polynomialAt x j u)

def evaluatorF : PR 3 := PTm.toPR (polynomialAt (var 0) (var 1) (var 2) : PTm 3)
def horizontalF : PR 3 := PTm.toPR (horizontalAt (var 0) (var 1) (var 2) : PTm 3)
def verticalF : PR 3 := PTm.toPR (verticalAt (var 0) (var 1) (var 2) : PTm 3)

ipra_subst data
ipra_subst polynomialAt
ipra_subst horizontalAt
ipra_subst verticalAt

private theorem polynomial_at (x j C S U : PTm n) :
    Γ ⊢[PRAAx] polynomialAt x j (data C S U) ≐ evaluate C (point x S j U) := by
  have f := fst_pair (Γ := Γ) C (pairT S U)
  have g := snd_pair (Γ := Γ) C (pairT S U)
  unfold polynomialAt
  ipra_congr (evaluate (var 0) (point (var 1) (var 2) (var 3) (var 4)) : PTm 5)
    with [f,.eqRefl x,g.fstE,.eqRefl j,g.sndE] using [data]

private theorem evaluator_at (x j C S U : PTm n) :
    Γ ⊢[PRAAx] ap3 evaluatorF x j (data C S U) ≐ evaluate C (point x S j U) := by
  let u := data C S U
  have e : Γ ⊢[PRAAx] ap3 evaluatorF x j u ≐ polynomialAt x j u := by
    change Γ ⊢[PRAAx] LeanProofs.ConciseIPRA.PTm.app evaluatorF ![x,j,u] ≐ polynomialAt x j u
    simpa only [evaluatorF,subst_polynomialAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one] using
      toPR_eq (Γ := Γ) (polynomialAt (var 0) (var 1) (var 2) : PTm 3) ![x,j,u]
  exact e.eqTrans (polynomial_at x j C S U)

theorem horizontal_at (x j C S U : PTm n) :
    Γ ⊢[PRAAx] ap3 horizontalF x j (data C S U) ≐ qmul (horizontalStep S) (evaluate C (point x S j U)) := by
  let u := data C S U
  have e : Γ ⊢[PRAAx] ap3 horizontalF x j u ≐ horizontalAt x j u := by
    change Γ ⊢[PRAAx] LeanProofs.ConciseIPRA.PTm.app horizontalF ![x,j,u] ≐ horizontalAt x j u
    simpa only [horizontalF,subst_horizontalAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one] using
      toPR_eq (Γ := Γ) (horizontalAt (var 0) (var 1) (var 2) : PTm 3) ![x,j,u]
  refine e.eqTrans ?_
  unfold horizontalAt
  apply qmul_congr _ (polynomial_at x j C S U)
  ipra_congr (horizontalStep (var 0) : PTm 1) with [(snd_pair C (pairT S U)).fstE] using [u,data]

theorem vertical_at (x j C S U : PTm n) :
    Γ ⊢[PRAAx] ap3 verticalF j x (data C S U) ≐ qmul (contourStep S) (evaluate C (point x S j U)) := by
  let u := data C S U
  have e : Γ ⊢[PRAAx] ap3 verticalF j x u ≐ verticalAt j x u := by
    change Γ ⊢[PRAAx] LeanProofs.ConciseIPRA.PTm.app verticalF ![j,x,u] ≐ verticalAt j x u
    simpa only [verticalF,subst_verticalAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one] using
      toPR_eq (Γ := Γ) (verticalAt (var 0) (var 1) (var 2) : PTm 3) ![j,x,u]
  refine e.eqTrans ?_
  unfold verticalAt
  apply qmul_congr _ (polynomial_at x j C S U)
  ipra_congr (contourStep (var 0) : PTm 1) with [(snd_pair C (pairT S U)).fstE] using [u,data]

theorem horizontal_cell (C N x S j U H : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ N) (hc : Γ ⊢[PRAAx] canonicalCoefficients C)
    (hS : Γ ⊢[PRAAx] le one S) (hlo : Γ ⊢[PRAAx] le S (num 4*x))
    (hx : Γ ⊢[PRAAx] le (succ x) (two*S)) (hj : Γ ⊢[PRAAx] le j (two*U))
    (hU : Γ ⊢[PRAAx] le U (S*H)) :
    Γ ⊢[PRAAx] distanceBounded (ap3 horizontalF x j (data C S U))
      (ap3 (advance evaluatorF) x j (data (primitive C N) S U)) (errorConstant C N (H+two)) (S*S) := by
  let P := primitive C N
  let z := point x S j U
  let w := point (succ x) S j U
  have four : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ (num 3)
  have lower := point_real_lower x S j U one (num 4) hS four (le_congr (one_mul S).eqSymm (.eqRefl _) hlo)
  have cap : Γ ⊢[PRAAx] le one (H+two) := le_trans Common.one_le_two (le_add_left _ _)
  have err := cell_error C N z w (H+two) S one (num 4) hC hc cap hS (le_refl _) four lower
    (ofGaussian_canonical _ _ hS) (box_radius x S j U H hS (le_trans (le_succ_self x) hx) hj hU)
    (box_radius (succ x) S j U H hS hx hj hU) (horizontal_distance x S j U hS)
  have source := (horizontal_at (Γ := Γ) x j C S U).eqTrans
    (qmul_congr (horizontal_displacement x S j U hS).eqSymm (.eqRefl _))
  have target := (advance_at (Γ := Γ) evaluatorF x j (data P S U)).eqTrans
    (qsub_congr (evaluator_at (succ x) j P S U) (evaluator_at x j P S U))
  exact distance_congr source.eqSymm target.eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianRationalDistanceOrder.distance_symmetric _ _ _ _
      (GaussianRationalHorner.positive_product _ _ hS hS) err)

theorem vertical_cell (C N x S j U H : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ N) (hc : Γ ⊢[PRAAx] canonicalCoefficients C)
    (hS : Γ ⊢[PRAAx] le one S) (hlo : Γ ⊢[PRAAx] le S (num 4*x))
    (hx : Γ ⊢[PRAAx] le x (two*S)) (hj : Γ ⊢[PRAAx] le (succ j) (two*U))
    (hU : Γ ⊢[PRAAx] le U (S*H)) :
    Γ ⊢[PRAAx] distanceBounded (ap3 verticalF j x (data C S U))
      (ap3 (advance (transpose evaluatorF)) j x (data (primitive C N) S U))
      (errorConstant C N (H+two)) (S*S) := by
  let P := primitive C N
  let z := point x S j U
  let w := point x S (succ j) U
  have four : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ (num 3)
  have lower := point_real_lower x S j U one (num 4) hS four (le_congr (one_mul S).eqSymm (.eqRefl _) hlo)
  have cap : Γ ⊢[PRAAx] le one (H+two) := le_trans Common.one_le_two (le_add_left _ _)
  have err := cell_error C N z w (H+two) S one (num 4) hC hc cap hS (le_refl _) four lower
    (ofGaussian_canonical _ _ hS) (box_radius x S j U H hS hx (le_trans (le_succ_self j) hj) hU)
    (box_radius x S (succ j) U H hS hx hj hU) (vertical_distance x S j U hS)
  have source := (vertical_at (Γ := Γ) x j C S U).eqTrans
    (qmul_congr (vertical_displacement x S j U hS).eqSymm (.eqRefl _))
  have target := (advance_at (Γ := Γ) (transpose evaluatorF) j x (data P S U)).eqTrans
    (qsub_congr ((transpose_at evaluatorF (succ j) x (data P S U)).eqTrans (evaluator_at x (succ j) P S U))
      ((transpose_at evaluatorF j x (data P S U)).eqTrans (evaluator_at x j P S U)))
  exact distance_congr source.eqSymm target.eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianRationalDistanceOrder.distance_symmetric _ _ _ _
      (GaussianRationalHorner.positive_product _ _ hS hS) err)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPolynomialContourCells
