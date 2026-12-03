import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianCharacteristicDeterminantProduct
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantMultiplication
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarTriangularDeterminant

/-!
# Approximate determinant comparison by a change of basis

A bound on the entries of the two original products (EA) and (DE)
gives a bound on their determinant difference. A lower bound on the
determinant of (E) transfers that comparison to (A) and (D).
For a triangular (D), the comparison reads the actual product of
its diagonal entries.
-/

namespace LeanProofs.IPRA.Analysis.GaussianApproximateDeterminantConjugation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalReciprocal (normNumerator reciprocal reciprocal_identity bound_congr bounded_product_one_right)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianCharacteristicSensitivity (sensitivity returned_coefficient_error)
open GaussianCharacteristicDeterminantProduct (entryF characteristic_constant)
open GaussianScalarTriangularDeterminant (triangular triangular_det diagonalProduct)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- This asks for entry bounds and distances on the actual products
sampled by the characteristic program. -/
def input (A D E m B P Q : PTm n) : Fm PTm n :=
  GaussianCharacteristicFactorBounds.input
    (GaussianMatrixNames.sample entryF m zero (matrixProduct E A m))
    (GaussianMatrixNames.sample entryF m zero (matrixProduct D E m)) m B P Q

/-- A positive numerator ensures that the reciprocal is an inverse.
The radius bounds this actual reciprocal. -/
def reciprocalBound (E m L : PTm n) : Fm PTm n :=
  le one (normNumerator (scalarDet E m)) ⋏ bounded (reciprocal (scalarDet E m)) L one

private theorem cancel_factor (e a d K Q L : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hne : Γ ⊢[PRAAx] le one (normNumerator e)) (hinv : Γ ⊢[PRAAx] bounded (reciprocal e) L one)
    (h : Γ ⊢[PRAAx] distanceBounded (qmul e a) (qmul e d) K Q) :
    Γ ⊢[PRAAx] distanceBounded a d (K*L) Q := by
  let u := reciprocal e
  let v := qsub a d
  let delta := qsub (qmul e a) (qmul e d)
  have inv : Γ ⊢[PRAAx] qmul u e ≐ qone := (qmul_commutative u e).eqTrans (reciprocal_identity e hne)
  have scaled : Γ ⊢[PRAAx] bounded (qmul delta u) (K*L) Q :=
    bounded_product_one_right (q := delta) (r := u) (A := K) (B := Q) (C := L) hQ h hinv
  have factor : Γ ⊢[PRAAx] delta ≐ qmul e v :=
    GaussianRationalRoundedPower.multiplication_difference e a d
  have reorder : Γ ⊢[PRAAx] qmul delta u ≐ qmul u (qmul e v) :=
    (qmul_commutative delta u).eqTrans (qmul_congr (.eqRefl u) factor)
  have reduce : Γ ⊢[PRAAx] qmul u (qmul e v) ≐ qmul qone v :=
    (qmul_associative u e v).eqSymm.eqTrans (qmul_congr inv (.eqRefl v))
  have unit : Γ ⊢[PRAAx] qmul qone v ≐ v :=
    (qmul_commutative qone v).eqTrans (qmul_one_right v (qsub_canonical a d))
  exact bound_congr (reorder.eqTrans (reduce.eqTrans unit)) (.eqRefl _) (.eqRefl _) scaled

theorem determinant_error (A D E m B P Q L : PTm n) (hE : Γ ⊢[PRAAx] reciprocalBound E m L)
    (h : Γ ⊢[PRAAx] input A D E m B P Q) : Γ ⊢[PRAAx]
    distanceBounded (scalarDet A m) (scalarDet D m) ((sensitivity m B*P)*L) Q := by
  let X := matrixProduct E A m
  let Y := matrixProduct D E m
  have hQ : Γ ⊢[PRAAx] le one Q := h.andE₂.andE₂.andE₂.andE₂.andE₁
  have error := returned_coefficient_error (GaussianMatrixNames.sample entryF m zero X)
    (GaussianMatrixNames.sample entryF m zero Y) m B P Q m h (le_refl m)
  have left : Γ ⊢[PRAAx] entry (GaussianRationalCharacteristicPolynomial.run (GaussianMatrixNames.sample entryF m zero X) m) m ≐
      qmul (scalarDet E m) (scalarDet A m) :=
    (characteristic_constant X m zero).eqTrans (scalar_det_multiply E A m)
  have right : Γ ⊢[PRAAx] entry (GaussianRationalCharacteristicPolynomial.run (GaussianMatrixNames.sample entryF m zero Y) m) m ≐
      qmul (scalarDet E m) (scalarDet D m) :=
    (characteristic_constant Y m zero).eqTrans
      ((scalar_det_multiply D E m).eqTrans (qmul_commutative (scalarDet D m) (scalarDet E m)))
  exact cancel_factor (scalarDet E m) (scalarDet A m) (scalarDet D m) (sensitivity m B*P) Q L
    hQ hE.andE₁ hE.andE₂ (distance_congr left right (.eqRefl _) (.eqRefl _) error)

theorem triangular_product_error (A D E m B P Q L : PTm n) (hE : Γ ⊢[PRAAx] reciprocalBound E m L)
    (hD : Γ ⊢[PRAAx] triangular D m) (h : Γ ⊢[PRAAx] input A D E m B P Q) : Γ ⊢[PRAAx]
    distanceBounded (scalarDet A m) (diagonalProduct D m) ((sensitivity m B*P)*L) Q :=
  distance_congr (.eqRefl _) (triangular_det D m hD) (.eqRefl _) (.eqRefl _)
    (determinant_error A D E m B P Q L hE h)

theorem actual_triangular_product_error_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (reciprocalBound (var 2) (var 3) (var 7) ⟶
      triangular (var 1) (var 3) ⟶ input (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) ⟶
      distanceBounded (scalarDet (var 0) (var 3)) (diagonalProduct (var 1) (var 3))
        ((sensitivity (var 3) (var 4)*var 5)*var 7) (var 6)) :=
  closeUniv 8 (.impI (.impI (.impI
    (triangular_product_error _ _ _ _ _ _ _ _ hyp2 Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.Analysis.GaussianApproximateDeterminantConjugation
