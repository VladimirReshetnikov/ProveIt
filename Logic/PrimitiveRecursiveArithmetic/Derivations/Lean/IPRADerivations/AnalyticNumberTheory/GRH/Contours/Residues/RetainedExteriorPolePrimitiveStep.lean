import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedExteriorPoleDisk
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedGeometricPrimitive
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference
import IPRADerivations.Analysis.Polynomials.Translation.GaussianInverseBinomialRows

/-! # One finite primitive step for the exterior pole at zero -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorPolePrimitiveStep

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open ComplexLogarithmRemainder (oneCode normSq_one)
open GaussianRationalHorner (qmul ofGaussian ofGaussian_canonical ofGaussian_represents positive_product)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded bounded_of_same_denominator)
open GaussianRationalReciprocal (qone reciprocal bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qone_canonical)
open GaussianRationalDistanceOrder (reversed_difference distance_symmetric distance_congr)
open GaussianRationalRoundedPower (multiplication_difference distance_mul_left)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qsub_add_cancel qmul_associative)
open GaussianRationalFiniteGeometric (geometricSum)
open GaussianReconstructionRoots (distance_triangle)
open RetainedHorizontalContourGeometry (point)
open RetainedExteriorPoleDisk (scaleDenominator contractionNumerator chart chart_contracts scale_lower
  complement derivativeSample exterior_pole_error)
open RetainedGeometricPrimitive (primitive primitive_increment)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverseScale (H : PTm n) : PTm n :=
  ofGaussian oneCode (scaleDenominator H)

def primitiveValue (H N z : PTm n) : PTm n :=
  qnegative (primitive (qsub qone (qmul (inverseScale H) z)) N)

ipra_subst primitiveValue [RetainedGeometricPrimitive.subst_primitive, inverseScale, scaleDenominator]

private theorem chart_value (H x S a b : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le x (two*S)) :
    Γ ⊢[PRAAx] qsub qone (qmul (inverseScale H) (point x S a b)) ≐ chart H x S a b := by
  let w := chart H x S a b
  have hC := le_trans Common.one_le_two (scale_lower (Γ := Γ) H)
  exact (qsub_congr (.eqRefl _) (complement H x S a b hS hx).eqSymm).eqTrans
    ((qsub_congr (GaussianRationalLinearProduct.add_sub_right w qone qone_canonical).eqSymm
      (.eqRefl _)).eqTrans
      (qsub_add_cancel w _ (by unfold w chart; exact ofGaussian_canonical _ _ (positive_product _ _ hC hS))))

private theorem inverse_scale_bound (H : PTm n) :
    Γ ⊢[PRAAx] bounded (inverseScale H) one (scaleDenominator H) := by
  have hC : Γ ⊢[PRAAx] le one (scaleDenominator H) :=
    le_trans Common.one_le_two (scale_lower H)
  exact bounded_of_same_denominator hC (ofGaussian_represents oneCode _ hC)
    (le_congr normSq_one.eqSymm (one_mul one).eqSymm (le_refl one))

private theorem chart_unit (H x S a b : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le x (two*S))
    (hl : Γ ⊢[PRAAx] le S (num 4*x)) (ht : Γ ⊢[PRAAx] le (ad b a) (H*S)) :
    Γ ⊢[PRAAx] bounded (chart H x S a b) one one := by
  let D := num 8*scaleDenominator H
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ (Common.one_le_succ (num 7)) (le_trans Common.one_le_two (scale_lower H))
  exact GaussianCoefficientNameBounds.bounded_radius_mono (chart H x S a b)
    (contractionNumerator H) D one one hD (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm (Common.monus_le_self D one))
    (chart_contracts H x S a b hS hx hl ht)

private theorem chart_delta (H x X S a b A B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] le x (two*S)) (hX : Γ ⊢[PRAAx] le X (two*S)) :
    Γ ⊢[PRAAx] qsub (chart H x S a b) (chart H X S A B) ≐
      qmul (inverseScale H) (qsub (point X S A B) (point x S a b)) := by
  let l := inverseScale H
  let z := point x S a b
  let Z := point X S A B
  let a₁ := qmul l z
  let b₁ := qmul l Z
  exact (qsub_congr (chart_value H x S a b hS hx).eqSymm (chart_value H X S A B hS hX).eqSymm).eqTrans
    ((GaussianNameArithmetic.sum_difference_cancel_left qone (qnegative a₁) (qnegative b₁)).eqTrans
      ((GaussianCharacteristicEntryNorm.negative_difference a₁ b₁).eqTrans
        ((reversed_difference a₁ b₁).eqTrans (multiplication_difference l Z z))))

def cellErrorNumerator (H N S : PTm n) : PTm n :=
  N*(N*N)*(S*(contractionNumerator H+N))+
    num 4*contractionNumerator H*((scaleDenominator H*S)*(scaleDenominator H*S))

def cellErrorDenominator (H N S : PTm n) : PTm n :=
  ((scaleDenominator H*S)*(scaleDenominator H*S))*(S*(contractionNumerator H+N))

/-- The exact one-step primitive difference estimates the original
left-endpoint reciprocal multiplied by the actual cell displacement. -/
theorem primitive_cell_error (H N x X S a b A B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] le x (two*S)) (hX : Γ ⊢[PRAAx] le X (two*S))
    (hl : Γ ⊢[PRAAx] le S (num 4*x)) (hL : Γ ⊢[PRAAx] le S (num 4*X))
    (ht : Γ ⊢[PRAAx] le (ad b a) (H*S)) (hT : Γ ⊢[PRAAx] le (ad B A) (H*S))
    (hd : Γ ⊢[PRAAx] distanceBounded (point X S A B) (point x S a b) one S) :
    Γ ⊢[PRAAx] distanceBounded
      (qsub (primitiveValue H N (point X S A B)) (primitiveValue H N (point x S a b)))
      (qmul (qsub (point X S A B) (point x S a b)) (reciprocal (point x S a b)))
      (cellErrorNumerator H N S) (cellErrorDenominator H N S) := by
  let z := point x S a b
  let Z := point X S A B
  let δ := qsub Z z
  let u := chart H x S a b
  let v := chart H X S A B
  let l := inverseScale H
  let T := geometricSum u N
  let C := scaleDenominator H
  let m := contractionNumerator H
  have hC : Γ ⊢[PRAAx] le one C := le_trans Common.one_le_two (scale_lower H)
  have hCS := positive_product _ _ hC hS
  have hmesh := positive_product _ _ hCS hCS
  have hm : Γ ⊢[PRAAx] le one m :=
    Common.one_le_monus_of_lt one (num 8*C)
      (le_trans (by ipra_le 14) (mul_le_mul_left (num 8) (scale_lower H)))
  have hmN : Γ ⊢[PRAAx] le one (m+N) := le_trans hm (le_add_right m N)
  have hdv : Γ ⊢[PRAAx] distanceBounded v u one (C*S) := by
    apply distance_symmetric u v one (C*S) hCS
    exact bound_congr (chart_delta H x X S a b A B hS hx hX).eqSymm (one_mul _) (.eqRefl _)
      (GaussianRationalReciprocal.bounded_product l δ one C one S hC hS (inverse_scale_bound H) hd)
  have hp : Γ ⊢[PRAAx] distanceBounded (qsub (primitive v N) (primitive u N))
      (qmul (qsub v u) T) (N*(N*N)) ((C*S)*(C*S)) := by
    have law := primitive_increment u v N one (C*S) hCS
      (by unfold u chart; exact ofGaussian_canonical _ _ hCS)
      (by unfold v chart; exact ofGaussian_canonical _ _ hCS)
      (chart_unit H x S a b hS hx hl ht) (chart_unit H X S A B hS hX hL hT) hdv
    exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) law
  have lift (w z' : PTm n) (e : Γ ⊢[PRAAx] w ≐ qsub qone (qmul l z')) :
      Γ ⊢[PRAAx] qnegative (primitive w N) ≐ primitiveValue H N z' := by
    unfold primitiveValue
    ipra_congr (qnegative (primitive (var 0) (var 1)) : PTm 2)
      with [e,.eqRefl N] using [RetainedGeometricPrimitive.subst_primitive]
  have hleft : Γ ⊢[PRAAx] qnegative (qsub (primitive v N) (primitive u N)) ≐
      qsub (primitiveValue H N Z) (primitiveValue H N z) :=
    (GaussianCharacteristicEntryNorm.negative_difference (primitive v N) (primitive u N)).eqSymm.eqTrans
      (qsub_congr (lift _ _ (chart_value H X S A B hS hX).eqSymm)
        (lift _ _ (chart_value H x S a b hS hx).eqSymm))
  have hright : Γ ⊢[PRAAx] qnegative (qmul (qsub v u) T) ≐
      qmul δ (derivativeSample H x S a b N) :=
    (GaussianInverseBinomialRows.negative_product (qsub v u) T).eqTrans
      ((qmul_congr ((reversed_difference v u).eqTrans (chart_delta H x X S a b A B hS hx hX)) (.eqRefl _)).eqTrans
        ((qmul_congr (qmul_commutative l δ) (.eqRefl _)).eqTrans (qmul_associative δ l T)))
  have first := distance_congr hleft hright (.eqRefl _) (.eqRefl _)
    (GaussianNamedDifference.negative_distance _ _ _ _ hmesh hp)
  have er := exterior_pole_error H x S a b N hS hx hl ht
  have second := distance_mul_left hS hmN (ht := hd)
    (distance_symmetric _ _ _ _ hmN er)
  have second' : Γ ⊢[PRAAx] distanceBounded (qmul δ (derivativeSample H x S a b N))
      (qmul δ (reciprocal z)) (num 4*m) (S*(m+N)) :=
    distance_congr (.eqRefl _) (.eqRefl _) (one_mul _) (.eqRefl _) second
  exact distance_triangle _ _ _ _ _ _ _ hmesh (positive_product _ _ hS hmN) first second'

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorPolePrimitiveStep
