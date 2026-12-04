import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedKernelSyntheticRegular
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectanglePhysicalBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorRootSquare
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleResidueSampling

/-! # The original positive-real kernel coordinates of a selected root -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorKernelCoordinates

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Probability.MedianWeighted (ad_le_of)
open ComplexLogarithmRemainder (code eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values equal_symm)
open GaussianRationalHorner (canonical ofGaussian_canonical ofGaussian_represents canonical_unique represents_congr)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalMetric (bounded)
open RetainedHorizontalContourGeometry (point centered)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative imagPositive imagNegative)
open RetainedRectangleResidueSampling (rootKernel)
open RetainedRectanglePhysicalBounds (point_radius)
open RetainedKernelNumeratorPolynomial (requiredClock)
open RetainedKernelSyntheticRegular (sampleGuard)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rootAbscissa (J r : PTm n) : PTm n := monus (realPositive J r) (realNegative r)

theorem root_kernel_at (p y h J r : PTm n) :
    Γ ⊢[PRAAx] rootKernel p y h J r ≐
      RetainedHorizontalContourKernel.kernel p y h (rootAbscissa J r) (rawDen r) (imagPositive r) (imagNegative r) :=
  .eqRefl _

private theorem positive_order (J S L U r : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hi : Γ ⊢[PRAAx] strictInterior J S L U r) :
    Γ ⊢[PRAAx] le (realNegative r) (realPositive J r) :=
  mul_le_cancel_at (Common.pos_of_one_le hS)
    (le_trans (le_add_left _ _) (le_of_lt hi.andE₁))

/-- The kernel receives this same exact rational root coordinate.
Normalization commutes with the original Taylor anchor translation. -/
theorem centered_root_coordinates (J S L U r : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hi : Γ ⊢[PRAAx] strictInterior J S L U r)
    (hc : Γ ⊢[PRAAx] canonical r) :
    Γ ⊢[PRAAx] centered J (rootAbscissa J r) (rawDen r) (imagPositive r) (imagNegative r) ≐ r := by
  let d := rawDen r
  let x := rootAbscissa J r
  let A := code (⟨x,d*anchor J⟩ : ZT n) (⟨imagPositive r,imagNegative r⟩ : ZT n)
  let B := rawGaussian r
  have hd := raw_den_positive (Γ := Γ) r
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal A B := by
    apply equal_of_values
    · dsimp only [A,B,d]
      rw [eval_re_code]
      simp only [ZT.toZ]
      have ex := natEq (eq_add_of_le (positive_order J S L U r hS hi))
      change Groth.ι (Q.mk Γ (realPositive J r)) =
        Groth.ι (Q.mk Γ (realNegative r+x)) at ex
      simp only [realPositive,realNegative,Q.mk_add,Q.mk_mul,map_add,map_mul] at ex
      ipra_simps
      linear_combination -ex
    · dsimp only [A,B,imagPositive,imagNegative]
      rw [eval_im_code]
  exact canonical_unique _ _ A d (ofGaussian_canonical A d hd) hc hd (ofGaussian_represents A d hd)
    (represents_congr (.eqRefl _) (equal_symm e) (.eqRefl _) (raw_represents r))

/-- Coordinate inequalities on the actual selected occurrence, copied
from the cleared crossing inequalities without an analytic premise. -/
theorem coordinate_bounds (J S L U H r : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le S (num 4*L)) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hi : Γ ⊢[PRAAx] strictInterior J S L U r) :
    let d := rawDen r
    let x := rootAbscissa J r
    Γ ⊢[PRAAx] le d (num 4*x) ⋏
      (le x (two*d) ⋏ le (ad (imagNegative r) (imagPositive r)) (H*d)) := by
  let d := rawDen r
  let x := rootAbscissa J r
  let a := realPositive J r
  let b := realNegative r
  let A := imagPositive r
  let B := imagNegative r
  have hx : Γ ⊢[PRAAx] a ≐ b+x := eq_add_of_le (positive_order J S L U r hS hi)
  have low : Γ ⊢[PRAAx] le (L*d) (S*x) := by
    apply le_of_add_le_add_right (c:=S*b)
    exact le_congr (.eqRefl _) ((congrMul (.eqRefl S) hx).eqTrans (by ipra_ring)) (le_of_lt hi.andE₁)
  have lower : Γ ⊢[PRAAx] le d (num 4*x) := by
    have q : Γ ⊢[PRAAx] le (S*d) (num 4*(S*x)) :=
      le_trans (mul_le_mul_right d hL)
        (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 4) low))
    exact mul_le_cancel_at (Common.pos_of_one_le hS) (le_congr (.eqRefl _) (by ipra_ring) q)
  have upper : Γ ⊢[PRAAx] le x (two*d) := by
    apply le_of_add_le_add_right (c:=b)
    exact le_congr (hx.eqTrans (add_comm _ _)) (.eqRefl _) (le_of_lt hi.andE₂.andE₁)
  have scaleCap : Γ ⊢[PRAAx] le (U*d) (S*(H*d)) :=
    le_congr (.eqRefl _) (mul_assoc S H d) (mul_le_mul_right d hU)
  have ib : Γ ⊢[PRAAx] le B (A+H*d) := by
    apply mul_le_cancel_at (Common.pos_of_one_le hS)
    exact le_trans (le_of_lt hi.andE₂.andE₂.andE₁)
      (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right (S*A) scaleCap))
  have ia : Γ ⊢[PRAAx] le A (B+H*d) := by
    apply mul_le_cancel_at (Common.pos_of_one_le hS)
    exact le_trans (le_of_lt hi.andE₂.andE₂.andE₂)
      (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right (S*B) scaleCap))
  exact .andI lower (.andI upper (ad_le_of ib ia))

theorem sample_guard (p K B J S L U H r : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le S (num 4*L)) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hi : Γ ⊢[PRAAx] strictInterior J S L U r)
    (hp : Γ ⊢[PRAAx] le (requiredClock p B (H+two) (rawDen r)) K) :
    Γ ⊢[PRAAx] sampleGuard p K B (H+two) (H+num 3)
      (rootAbscissa J r) (rawDen r) (imagPositive r) (imagNegative r) := by
  let d := rawDen r
  let x := rootAbscissa J r
  let a := imagPositive r
  let b := imagNegative r
  have hd := raw_den_positive (Γ := Γ) r
  have bounds := coordinate_bounds J S L U H r hS hL hU hi
  have hr : Γ ⊢[PRAAx] bounded (point x d a b) (H+two) one :=
    point_radius x d a b (H+two) hd (le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add₂ bounds.andE₂.andE₁ bounds.andE₂.andE₂))
  have x₁ : Γ ⊢[PRAAx] le (x+d) ((H+num 3)*d) :=
    le_trans (add_le_add_right d bounds.andE₂.andE₁)
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right d (le_add_left (num 3) H)))
  have y₁ : Γ ⊢[PRAAx] le (ad b a) ((H+num 3)*d) :=
    le_trans bounds.andE₂.andE₂ (mul_le_mul_right d (le_add_right H (num 3)))
  exact .andI hd (.andI bounds.andE₁ (.andI bounds.andE₂.andE₁
    (.andI x₁ (.andI y₁ (.andI hr hp)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorKernelCoordinates
