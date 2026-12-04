import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedGeometricPrimitive
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference
import IPRADerivations.Analysis.Polynomials.Translation.GaussianInverseBinomialRows

/-! # The finite primitive for reciprocal samples in any contracting chart -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRationalPolePrimitive

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (oneCode normSq_one)
open GaussianRationalHorner (qmul ofGaussian ofGaussian_represents positive_product)
open GaussianRationalMetric (qsub qnegative qsub_canonical bounded distanceBounded bounded_of_same_denominator)
open GaussianRationalReciprocal (qone reciprocal bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalDistanceOrder (reversed_difference distance_symmetric distance_congr)
open GaussianRationalRoundedPower (multiplication_difference distance_mul_left)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalFiniteGeometric (geometricSum)
open GaussianReconstructionRoots (distance_triangle)
open RetainedGeometricPrimitive (primitive primitive_increment subst_primitive)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverseScale (C : PTm n) : PTm n := ofGaussian oneCode C
def chart (C z : PTm n) : PTm n := qsub qone (qmul (inverseScale C) z)
def primitiveValue (C N z : PTm n) : PTm n := qnegative (primitive (chart C z) N)
def derivativeSample (C N z : PTm n) : PTm n := qmul (inverseScale C) (geometricSum (chart C z) N)

ipra_subst inverseScale
ipra_subst chart
ipra_subst primitiveValue
ipra_subst derivativeSample [GaussianRationalFiniteGeometric.subst_geometricSum]

private theorem scale_bound (C : PTm n) (hC : Γ ⊢[PRAAx] le one C) :
    Γ ⊢[PRAAx] bounded (inverseScale C) one C :=
  bounded_of_same_denominator hC (ofGaussian_represents oneCode _ hC)
    (le_congr normSq_one.eqSymm (one_mul one).eqSymm (le_refl one))

private theorem reverse_chart_delta (C z Z : PTm n) :
    Γ ⊢[PRAAx] qsub (chart C z) (chart C Z) ≐ qmul (inverseScale C) (qsub Z z) := by
  let l := inverseScale C
  let a := qmul l z
  let b := qmul l Z
  exact (GaussianNameArithmetic.sum_difference_cancel_left qone (qnegative a) (qnegative b)).eqTrans
    ((GaussianCharacteristicEntryNorm.negative_difference a b).eqTrans
      ((reversed_difference a b).eqTrans (multiplication_difference l Z z)))

def cellErrorNumerator (C N S A D : PTm n) : PTm n :=
  N*(N*N)*(S*D)+A*((C*S)*(C*S))

def cellErrorDenominator (C S D : PTm n) : PTm n :=
  ((C*S)*(C*S))*(S*D)

ipra_subst cellErrorNumerator
ipra_subst cellErrorDenominator

theorem cell_error_denominator_positive (C S D : PTm n)
    (hC : Γ ⊢[PRAAx] le one C) (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (cellErrorDenominator C S D) := by
  have hCS := positive_product _ _ hC hS
  exact positive_product _ _ (positive_product _ _ hCS hCS) (positive_product _ _ hS hD)

/-- The actual Gaussian-rational primitive increments approximate
the left-endpoint pole with squared mesh error and the given inverse error. -/
theorem primitive_cell_error (C N z Z S A D : PTm n)
    (hC : Γ ⊢[PRAAx] le one C) (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] bounded (chart C z) one one) (hv : Γ ⊢[PRAAx] bounded (chart C Z) one one)
    (hd : Γ ⊢[PRAAx] distanceBounded Z z one S)
    (he : Γ ⊢[PRAAx] distanceBounded (reciprocal z) (derivativeSample C N z) A D) :
    Γ ⊢[PRAAx] distanceBounded
      (qsub (primitiveValue C N Z) (primitiveValue C N z)) (qmul (qsub Z z) (reciprocal z))
      (cellErrorNumerator C N S A D) (cellErrorDenominator C S D) := by
  let δ := qsub Z z
  let u := chart C z
  let v := chart C Z
  let l := inverseScale C
  let T := geometricSum u N
  have hCS := positive_product _ _ hC hS
  have hmesh := positive_product _ _ hCS hCS
  have e := reverse_chart_delta (Γ := Γ) C z Z
  have hdv : Γ ⊢[PRAAx] distanceBounded v u one (C*S) := by
    apply distance_symmetric u v one (C*S) hCS
    exact bound_congr e.eqSymm (one_mul _) (.eqRefl _)
      (GaussianRationalReciprocal.bounded_product l δ one C one S hC hS (scale_bound C hC) hd)
  have hp : Γ ⊢[PRAAx] distanceBounded (qsub (primitive v N) (primitive u N))
      (qmul (qsub v u) T) (N*(N*N)) ((C*S)*(C*S)) :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (primitive_increment u v N one (C*S) hCS (qsub_canonical _ _) (qsub_canonical _ _) hu hv hdv)
  have left := (GaussianCharacteristicEntryNorm.negative_difference (Γ := Γ) (primitive v N) (primitive u N)).eqSymm
  have right : Γ ⊢[PRAAx] qnegative (qmul (qsub v u) T) ≐ qmul δ (derivativeSample C N z) :=
    (GaussianInverseBinomialRows.negative_product (qsub v u) T).eqTrans
      ((qmul_congr ((reversed_difference v u).eqTrans e) (.eqRefl _)).eqTrans
        ((qmul_congr (qmul_commutative l δ) (.eqRefl _)).eqTrans (qmul_associative δ l T)))
  have first := distance_congr left right (.eqRefl _) (.eqRefl _)
    (GaussianNamedDifference.negative_distance _ _ _ _ hmesh hp)
  have second := distance_mul_left hS hD (ht := hd) (distance_symmetric _ _ _ _ hD he)
  have second' : Γ ⊢[PRAAx] distanceBounded (qmul δ (derivativeSample C N z)) (qmul δ (reciprocal z)) A (S*D) :=
    distance_congr (.eqRefl _) (.eqRefl _) (one_mul _) (.eqRefl _) second
  exact distance_triangle _ _ _ _ _ _ _ hmesh (positive_product _ _ hS hD) first second'

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRationalPolePrimitive
