import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedKernelPolynomialBuffer
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRotatedPolePrimitive

/-! # A fixed reciprocal coefficient buffer for an exterior returned root -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorReciprocalBuffer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qmul qadd qzero qmul_canonical qadd_canonical positive_product)
open GaussianRationalMetric (qsub qnegative qnegative_canonical qsub_canonical bounded distanceBounded)
open GaussianRationalReciprocal (qone reciprocal reciprocal_canonical bound_congr bounded_product_one_left)
open GaussianRationalSyntheticDivision
  (qmul_congr qadd_congr qsub_congr qzero_add reverse_difference qone_canonical)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalLowerBounds (lower lower_congr product_lower inverse_bound reciprocal_identity_of_lower)
open GaussianRationalCoefficientScaling (qmul_add scaled scaled_length evaluation_linearity)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalFiniteGeometric (geometricSum subst_geometricSum)
open GaussianNameArithmetic (sum_difference sum_difference_cancel_right)
open GaussianMomentReflection (negative_right_product)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalL1 (rawDen raw_den_positive)
open RetainedHorizontalContourGeometry (point centered)
open RetainedExteriorPoleRectangleGeometry (physical_query)
open RetainedHalfPlanePoleDisk (inverseScale contractionNumerator contraction_num_positive chart_value pole_error)
open RetainedKernelNumeratorBuffer (affine affine_length affine_at negative_move)
open RetainedPoleMeshTranslation (Rotation rotated_point rotatedX rotatedY multiplier multiplier_unit
  multiplier_lower multiplier_inverse inverseRotation positivePoint)
open RetainedRotatedPolePrimitive (imageGuard)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def physicalRoot (J r : PTm n) : PTm n := qadd r (naturalPoint (anchor J))

def factor (o : Rotation) (H Q : PTm n) : PTm n := qmul (inverseScale H Q) (multiplier o)

def affineChart (o : Rotation) (H Q J r : PTm n) : PTm n :=
  let F := factor o H Q
  affine (qnegative F) (qsub qone (qmul F (qnegative (physicalRoot J r))))

def buffer (o : Rotation) (H Q N J r : PTm n) : PTm n :=
  scaled (RetainedKernelGeometricBuffer.buffer (affineChart o H Q J r) N) (factor o H Q)

theorem buffer_length (o : Rotation) (H Q N J r : PTm n) :
    Γ ⊢[PRAAx] length (buffer o H Q N J r) ≐ succ N :=
  (scaled_length _ _).eqTrans (RetainedKernelGeometricBuffer.buffer_length _ _)

private theorem apply_negative {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] qnegative a ≐ qnegative b := by
  ipra_congr (qnegative (var 0) : PTm 1) with [h]

theorem chart_at (o : Rotation) (H Q J r x S a b : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    let d := qsub (centered J x S a b) r
    Γ ⊢[PRAAx] evaluate (affineChart o H Q J r) (point x S a b) ≐
      qsub qone (qmul (inverseScale H Q) (qmul (multiplier o) d)) := by
  let F := factor o H Q
  let z := point x S a b
  let w := physicalRoot J r
  let U := qmul F z
  let V := qmul F (qnegative w)
  let d := qsub (centered J x S a b) r
  have physical : Γ ⊢[PRAAx] qsub z w ≐ d :=
    (qsub_congr (physical_query J x S a b hS).eqSymm (.eqRefl _)).eqTrans
      (sum_difference_cancel_right _ _ _)
  have neg : Γ ⊢[PRAAx] qmul (qnegative F) z ≐ qsub qzero U :=
    (negative_move F z).eqTrans ((negative_right_product F z).eqTrans
      ((reverse_difference U qzero).eqTrans (apply_negative (qsub_zero_right U (qmul_canonical _ _)))).eqSymm)
  have inner : Γ ⊢[PRAAx] qadd U V ≐ qmul (inverseScale H Q) (qmul (multiplier o) d) :=
    (qmul_add F z (qnegative w)).eqSymm.eqTrans
      ((qmul_congr (.eqRefl _) physical).eqTrans (qmul_associative (inverseScale H Q) (multiplier o) d))
  exact (affine_at (qnegative F) (qsub qone V) z (qnegative_canonical F) (qsub_canonical _ _)).eqTrans
    ((qadd_congr neg (.eqRefl _)).eqTrans ((sum_difference qzero U qone V).eqSymm.eqTrans
      (qsub_congr (qzero_add qone qone_canonical) inner)))

/-- Turning a nonzero radial argument by a quarter turn and turning
its inverse back is exact on the stored Gaussian rational codes. -/
private theorem rotated_inverse (o : Rotation) (d w Q : PTm n)
    (hd : Γ ⊢[PRAAx] GaussianRationalHorner.canonical d)
    (e : Γ ⊢[PRAAx] qmul (multiplier o) d ≐ w)
    (hQ : Γ ⊢[PRAAx] le one Q) (hw : Γ ⊢[PRAAx] lower w one Q) :
    Γ ⊢[PRAAx] qmul (multiplier o) (reciprocal w) ≐ reciprocal d := by
  let u := multiplier (n := n) o
  let v := multiplier (n := n) (inverseRotation o)
  let b := reciprocal w
  let c := reciprocal d
  have back : Γ ⊢[PRAAx] qmul v w ≐ d :=
    (qmul_congr (.eqRefl _) e.eqSymm).eqTrans
      ((qmul_associative v u d).eqSymm.eqTrans
        ((qmul_congr (multiplier_inverse o) (.eqRefl d)).eqTrans
          ((qmul_commutative qone d).eqTrans (qmul_one_right d hd))))
  have hD : Γ ⊢[PRAAx] lower d one Q :=
    lower_congr back (one_mul one) (one_mul Q)
      (product_lower v w one one one Q (le_refl one) hQ (multiplier_lower (inverseRotation o)) hw)
  have ew := reciprocal_identity_of_lower w one Q (le_refl one) hQ hw
  have ed := reciprocal_identity_of_lower d one Q (le_refl one) hQ hD
  have k : Γ ⊢[PRAAx] qmul d (qmul u b) ≐ qone :=
    (qmul_associative d u b).eqSymm.eqTrans
      ((qmul_congr ((qmul_commutative d u).eqTrans e) (.eqRefl _)).eqTrans ew)
  exact ((qmul_associative c d (qmul u b)).eqSymm.eqTrans
    ((qmul_congr ((qmul_commutative c d).eqTrans ed) (.eqRefl _)).eqTrans
      ((qmul_commutative qone (qmul u b)).eqTrans (qmul_one_right _ (qmul_canonical _ _))))).eqSymm.eqTrans
    ((qmul_congr (.eqRefl c) k).eqTrans (qmul_one_right _ (reciprocal_canonical d)))

theorem original_pole_bounded (o : Rotation) (H Q J t U r x j : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ht : Γ ⊢[PRAAx] le one t)
    (g : Γ ⊢[PRAAx] imageGuard o H Q J t U r x j) :
    Γ ⊢[PRAAx] bounded (reciprocal (qsub (centered J x (t*rawDen r) j U) r)) Q one := by
  let S := t*rawDen r
  let d := qsub (centered J x S j U) r
  let w := positivePoint o J t U r x j
  let X := rotatedX o J t U r x j
  let Y := rotatedY o J t U r x j
  let a := monus X.pos X.neg
  have hS := positive_product _ _ ht (raw_den_positive r)
  have l : Γ ⊢[PRAAx] lower w one Q := RetainedRealKernelPrecision.point_real_lower a S Y.pos Y.neg
    one Q hS hQ (le_congr (one_mul _).eqSymm (.eqRefl _) g.andE₂.andE₂.andE₂)
  have e := rotated_point o J t U r x j ht g.andE₁
  exact bound_congr (rotated_inverse o d w Q (qsub_canonical _ _) e hQ l) (one_mul _) (.eqRefl _)
    (bounded_product_one_left (le_refl one) (multiplier_unit o) (inverse_bound w one Q (le_refl _) hQ l))

/-- Approximate the actual centered pole at any query on the aligned
mesh in the safe rotated half-plane. The coefficients are in the
physical variable and depend on the coarse caps H,Q only. -/
theorem original_pole_against_buffer (o : Rotation) (H Q N J t U r x j : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ht : Γ ⊢[PRAAx] le one t)
    (g : Γ ⊢[PRAAx] imageGuard o H Q J t U r x j) :
    let S := t*rawDen r
    let B := contractionNumerator H Q
    Γ ⊢[PRAAx] distanceBounded (reciprocal (qsub (centered J x S j U) r))
      (evaluate (buffer o H Q N J r) (point x S j U)) (Q*B) (B+N) := by
  let S := t*rawDen r
  let d := qsub (centered J x S j U) r
  let z := point x S j U
  let w := positivePoint o J t U r x j
  let X := rotatedX o J t U r x j
  let Y := rotatedY o J t U r x j
  let a := monus X.pos X.neg
  let L := inverseScale H Q
  let u := multiplier (n := n) o
  let D := contractionNumerator H Q
  let chart := RetainedHalfPlanePoleDisk.chart H Q a S Y.pos Y.neg
  let P := geometricSum chart N
  have hS := positive_product _ _ ht (raw_den_positive r)
  have e := rotated_point o J t U r x j ht g.andE₁
  have h := g.andE₂
  have l : Γ ⊢[PRAAx] lower w one Q := RetainedRealKernelPrecision.point_real_lower a S Y.pos Y.neg
    one Q hS hQ (le_congr (one_mul _).eqSymm (.eqRefl _) h.andE₂.andE₂)
  have inv := rotated_inverse o d w Q (qsub_canonical _ _) e hQ l
  have row := pole_error H Q a S Y.pos Y.neg N hQ hS h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂
  have c : Γ ⊢[PRAAx] evaluate (affineChart o H Q J r) z ≐ chart :=
    (chart_at o H Q J r x S j U hS).eqTrans
      ((qsub_congr (.eqRefl _) (qmul_congr (.eqRefl _) e)).eqTrans (chart_value H Q a S Y.pos Y.neg hQ hS h.andE₁))
  have G : Γ ⊢[PRAAx] geometricSum (evaluate (affineChart o H Q J r) z) N ≐ P := by
    ipra_congr (geometricSum (var 0) (var 1) : PTm 2) with [c,.eqRefl N]
  have value := (evaluation_linearity (RetainedKernelGeometricBuffer.buffer (affineChart o H Q J r) N)
    (factor o H Q) z).eqTrans (qmul_congr (.eqRefl _)
      ((RetainedKernelGeometricBuffer.buffer_at (affineChart o H Q J r) z N (affine_length _ _)).eqTrans G))
  have value' : Γ ⊢[PRAAx] evaluate (buffer o H Q N J r) z ≐ qmul u (qmul L P) :=
    value.eqTrans ((qmul_congr (qmul_commutative L u) (.eqRefl _)).eqTrans (qmul_associative u L P))
  exact distance_congr inv value'.eqSymm (.eqRefl _) (.eqRefl _)
    (multiply_distance_bound u _ _ (Q*D) (D+N)
      (le_trans (contraction_num_positive H Q hQ) (le_add_right _ _)) (multiplier_unit o) row)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorReciprocalBuffer
