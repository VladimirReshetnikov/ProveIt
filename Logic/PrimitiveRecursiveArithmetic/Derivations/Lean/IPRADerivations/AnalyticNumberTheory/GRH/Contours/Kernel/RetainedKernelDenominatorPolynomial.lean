import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedKernelRegularComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedHalfPlanePoleDisk

/-! # A common finite polynomial for the smoothing-kernel reciprocal -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedKernelDenominatorPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianRationalHorner (qmul canonical qmul_canonical)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (qone reciprocal reciprocal_canonical)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianReciprocalHorner (qmul_associative qmul_one_right qadd_commutative qsub_add_cancel)
open GaussianRationalLowerBounds (lower norm_positive inverse_bound reciprocal_identity_of_lower)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianNameReciprocal (inverse_difference)
open GaussianNamedDifference (difference_distance)
open RetainedHorizontalContourGeometry (point kernelDenominator)
open RetainedRealKernelPrecision (point_real_lower)
open RetainedKernelDividedDifference (denominator denominator_at point_plus_one)
open RetainedKernelRegularComparison (denominator_lower)
open RetainedHalfPlanePoleDisk (derivativeSample contractionNumerator contraction_num_positive pole_error)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem one_left (z : PTm n) (hc : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] qmul qone z ≐ z := (qmul_commutative _ _).eqTrans (qmul_one_right z hc)

private theorem inverse_unique (a u v : PTm n) (hu : Γ ⊢[PRAAx] canonical u) (hv : Γ ⊢[PRAAx] canonical v)
    (hU : Γ ⊢[PRAAx] qmul a u ≐ qone) (hV : Γ ⊢[PRAAx] qmul a v ≐ qone) :
    Γ ⊢[PRAAx] u ≐ v :=
  (qmul_one_right u hu).eqSymm.eqTrans ((qmul_congr (.eqRefl _) hV.eqSymm).eqTrans
    ((qmul_associative u a v).eqSymm.eqTrans
      ((qmul_congr ((qmul_commutative _ _).eqTrans hU) (.eqRefl _)).eqTrans (one_left v hv))))

private theorem lower_abscissa (x S a b : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le S (num 4*x)) :
    Γ ⊢[PRAAx] lower (point x S a b) one (num 4) :=
  point_real_lower x S a b one (num 4) hS (Common.one_le_succ (num 3))
    (le_congr (one_mul S).eqSymm (.eqRefl _) hx)

private theorem positive_h (h : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] lower (point h one zero zero) one one :=
  point_real_lower h one zero zero one one (le_refl one) (le_refl one)
    (le_congr (one_mul _).eqSymm (one_mul _).eqSymm hh)

/-- Factor the actual inverse denominator into the inverses of its three
positive-norm factors at the original query. -/
theorem reciprocal_kernel_product (h x S a b : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] le S (num 4*x)) :
    Γ ⊢[PRAAx] reciprocal (kernelDenominator h x S a b) ≐
      qmul (reciprocal (point h one zero zero))
        (qmul (reciprocal (point x S a b)) (reciprocal (point (x+S) S a b))) := by
  let z := point x S a b
  let w := point (x+S) S a b
  let u := point h one zero zero
  let H := reciprocal u
  let R := reciprocal z
  let T := reciprocal w
  let D := kernelDenominator h x S a b
  let I := qmul H (qmul R T)
  have four : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ (num 3)
  have hz := lower_abscissa x S a b hS hx
  have hw := lower_abscissa (x+S) S a b hS (le_trans hx (mul_le_mul_left (num 4) (le_add_right x S)))
  have hu := positive_h h hh
  have zu := reciprocal_identity_of_lower z one (num 4) (le_refl _) four hz
  have wu := reciprocal_identity_of_lower w one (num 4) (le_refl _) four hw
  have uu := reciprocal_identity_of_lower u one one (le_refl _) (le_refl _) hu
  have exactInv : Γ ⊢[PRAAx] qmul D I ≐ qone := by
    have e : Γ ⊢[PRAAx] D ≐ qmul u (qmul z w) := qmul_associative u z w
    exact (qmul_congr e (.eqRefl _)).eqTrans ((qmul_shuffle u (qmul z w) H (qmul R T)).eqTrans
      ((qmul_congr uu ((qmul_shuffle z w R T).eqTrans (qmul_congr zu wu))).eqTrans
        ((qmul_congr (.eqRefl _) (qmul_one_right qone qone_canonical)).eqTrans (qmul_one_right qone qone_canonical))))
  have lowerD := RetainedRealKernelPrecision.kernel_denominator_real_lower h x S a b hh hS hx
  have native := reciprocal_identity_of_lower D one (num 4) (le_refl _) four lowerD
  exact inverse_unique D (reciprocal D) I (reciprocal_canonical D) (qmul_canonical _ _) native exactInv

/-- Exact partial fractions at the original physical kernel coordinate. -/
theorem reciprocal_partial_fractions (h x S a b : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] le S (num 4*x)) :
    Γ ⊢[PRAAx] reciprocal (kernelDenominator h x S a b) ≐
      qmul (reciprocal (point h one zero zero))
        (qsub (reciprocal (point x S a b)) (reciprocal (point (x+S) S a b))) := by
  let z := point x S a b
  let w := point (x+S) S a b
  let R := reciprocal z
  let T := reciprocal w
  have f := point_plus_one x S a b hS
  have gap : Γ ⊢[PRAAx] qsub w z ≐ qone :=
    (qsub_congr (f.eqTrans (qadd_commutative z qone)) (.eqRefl _)).eqTrans
      (qsub_add_cancel qone z qone_canonical)
  have four : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ (num 3)
  have hz := lower_abscissa x S a b hS hx
  have hw := lower_abscissa (x+S) S a b hS (le_trans hx (mul_le_mul_left (num 4) (le_add_right x S)))
  have decomposed : Γ ⊢[PRAAx] qsub R T ≐ qmul R T :=
    (inverse_difference z w (norm_positive z one (num 4) (le_refl _) four hz)
      (norm_positive w one (num 4) (le_refl _) four hw)).eqTrans
        (qmul_congr ((qmul_congr (.eqRefl R) gap).eqTrans (qmul_one_right R (reciprocal_canonical z))) (.eqRefl _))
  exact (reciprocal_kernel_product h x S a b hh hS hx).eqTrans (qmul_congr (.eqRefl _) decomposed.eqSymm)

def polynomialInverse (H N h x S a b : PTm n) : PTm n :=
  qmul (reciprocal (point h one zero zero))
    (qsub (derivativeSample H (num 4) x S a b N) (derivativeSample H (num 4) (x+S) S a b N))

/-- The same geometric length is usable for both affine factors on the
whole selected strip. The error bound is independent of the mesh and
the individual query denominator. -/
theorem inverse_against_polynomial (H N h x S a b : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] le S (num 4*x))
    (hcap : Γ ⊢[PRAAx] le (x+S) (H*S))
    (him : Γ ⊢[PRAAx] le (ad b a) (H*S)) :
    let B := contractionNumerator H (num 4)
    Γ ⊢[PRAAx] distanceBounded (reciprocal (kernelDenominator h x S a b))
      (polynomialInverse H N h x S a b) (num 8*B) (B+N) := by
  let Q : PTm n := num 4
  let B := contractionNumerator H Q
  let I := reciprocal (point h one zero zero)
  have hQ : Γ ⊢[PRAAx] le one Q := Common.one_le_succ (num 3)
  have den : Γ ⊢[PRAAx] le one (B+N) := le_trans (contraction_num_positive H Q hQ) (le_add_right _ _)
  have a₀ := pole_error H Q x S a b N hQ hS (le_trans (le_add_right x S) hcap) him hx
  have a₁ := pole_error H Q (x+S) S a b N hQ hS hcap him
    (le_trans hx (mul_le_mul_left Q (le_add_right x S)))
  have diff := difference_distance _ _ _ _ _ _ _ den a₀ a₁
  have cap : Γ ⊢[PRAAx] bounded I one one :=
    inverse_bound _ one one (le_refl _) (le_refl _) (positive_h h hh)
  exact distance_congr (reciprocal_partial_fractions h x S a b hh hS hx).eqSymm (.eqRefl _)
    (by dsimp [Q]; ipra_ring) (.eqRefl _)
    (distance_mul_left_one den cap diff)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedKernelDenominatorPolynomial
