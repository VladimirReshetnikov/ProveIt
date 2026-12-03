import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianScalarPolynomialMatrixProduct
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantColumnScaling
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantTranspose
import IPRADerivations.Analysis.RationalArithmetic.Norms.PolynomialNorms.GaussianNormFiberDivisibility

/-!
# Norm along a complete split root list

Every supplied root gives the checked evaluation row of the actual monic
multiplication table. A complete list of distinct roots makes those rows
the invertible Vandermonde, so the norm evaluates to the product of the
values of the original polynomial at those roots.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.GaussianMonicSplitNorm

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (rowShape values monicValues)
open GaussianPolynomialMonicNorm (matrix norm width)
open GaussianRationalHorner (evaluate qmul qzero subst_qmul subst_qzero)
open GaussianScalarDeterminant (scalarDet evaluatedTable subst_evaluatedTable determinant_evaluation_specialization)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open GaussianScalarDeterminantColumnScaling (weightedColumns determinant_scale_columns)
open GaussianScalarDeterminantTranspose (scalar_det_transpose)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalMatrixFiniteSums (matrixProduct subst_matrixProduct)
open GaussianRationalFiberVandermonde (W subst_W)
open GaussianRationalFiniteProduct (qprod)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def roots (F m x R : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶
    evaluate (monicValues (Syn.shift F) (Syn.shift m) (Syn.shift x)) (entry (Syn.shift R) (var 0)) ≐ qzero)
ipra_subst roots [Syn.subst_shift, Syn.shift_subst]

theorem root_at (F m x R i : PTm n) (hR : Γ ⊢[PRAAx] roots F m x R) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] evaluate (monicValues F m x) (entry R i) ≐ qzero := by
  have h : Γ ⊢[PRAAx] lt i m ⟶ evaluate (monicValues F m x) (entry R i) ≐ qzero := by
    simpa [roots] using hR.allE i
  exact .impE h hi

def split (F m x R : PTm n) : Fm PTm n :=
  (length R ≐ m) ⋏ (GaussianRationalFiniteRoots.distinct R ⋏ roots F m x R)
ipra_subst split [GaussianRationalFiniteRoots.subst_distinct]

def valuesData (G m x R : PTm n) : PTm n := pairT (values G m x) R
def valuesBody : PTm 2 := evaluate (fstT (var 1)) (entry (sndT (var 1)) (var 0))
def valueProduct (G m x R : PTm n) : PTm n := qprod valuesBody m (valuesData G m x R)
ipra_subst valuesData
ipra_subst valueProduct

theorem value_body_at (G m x R i : PTm n) : Γ ⊢[PRAAx]
    inst2 valuesBody i (valuesData G m x R) ≐ evaluate (values G m x) (entry R i) := by
  ipra_congr (evaluate (var 0) (entry (var 1) (var 2)) : PTm 3) with
    [fst_pair (values G m x) R, snd_pair (values G m x) R, Prf.eqRefl i] using [valuesBody,valuesData,inst2]

private theorem weighted_row_entry (F G m a c x R r j : PTm n)
    (h : Γ ⊢[PRAAx] GaussianPolynomialMonicNorm.input F G m a c)
    (hR : Γ ⊢[PRAAx] roots F m x R) (size : Γ ⊢[PRAAx] length R ≐ m)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrixProduct (W R m) (evaluatedTable (matrix F G m a c) m x) m) r j ≐
      qmul (inst2 valuesBody r (valuesData G m x R)) (cell (W R m) r j) := by
  let M := matrix F G m a c
  have rootBound := lt_congr (.eqRefl _) size.eqSymm hr
  have left := (GaussianRationalMatrixFiniteSums.product_lookup (Γ := Γ) (W R m)
      (evaluatedTable M m x) m r j hr hj).eqTrans
    ((GaussianScalarPolynomialMatrixProduct.value_sum_as_dot (W R m) M m r j x hj).eqSymm.eqTrans
      (GaussianRationalFiberVandermonde.value_sum_pairing R M m r j x hr rootBound))
  have eig := GaussianPolynomialMultiplicationMatrix.evaluation_row F G m a c j x (entry R r)
    h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂ hj (root_at _ _ _ _ _ hR hr)
  have read := (GaussianRationalFiberVandermonde.W_lookup R m r j hr hj).eqTrans
    (GaussianRationalFiberVandermonde.weight_upper R r j rootBound)
  exact left.eqTrans (eig.eqTrans
    (qmul_congr (value_body_at G m x R r).eqSymm read.eqSymm))

private theorem weighted_columns (F G m a c x R : PTm n)
    (h : Γ ⊢[PRAAx] GaussianPolynomialMonicNorm.input F G m a c)
    (hR : Γ ⊢[PRAAx] roots F m x R) (size : Γ ⊢[PRAAx] length R ≐ m) : Γ ⊢[PRAAx]
    weightedColumns valuesBody (transpose (W R m) m m)
      (transpose (matrixProduct (W R m) (evaluatedTable (matrix F G m a c) m x) m) m m)
      m (valuesData G m x R) := by
  refine .allI (.impI (.allI (.impI ?_)))
  let F' := Syn.shift (Syn.shift F)
  let G' := Syn.shift (Syn.shift G)
  let m' := Syn.shift (Syn.shift m)
  let a' := Syn.shift (Syn.shift a)
  let c' := Syn.shift (Syn.shift c)
  let x' := Syn.shift (Syn.shift x)
  let R' := Syn.shift (Syn.shift R)
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  let Δ := lt j m' :: lt i m' :: (Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i m' := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j m' := Prf.hyp0
  have hs : Δ ⊢[PRAAx] GaussianPolynomialMonicNorm.input F' G' m' a' c' := by
    simpa [Δ,F',G',m',a',c',i,j,Fm.shift,Syn.shift,one] using h.shift.shift.wk.wk
  have rs : Δ ⊢[PRAAx] roots F' m' x' R' := by
    simpa only [Δ,F',m',x',R',i,j,Fm.shift,Syn.shift,subst_roots] using hR.shift.shift.wk.wk
  have ss : Δ ⊢[PRAAx] length R' ≐ m' := by
    simpa only [Δ,R',m',i,j,Fm.shift,Fm.subst_eq,Syn.shift,Foundations.SequenceComposition.subst_length] using size.shift.shift.wk.wk
  let P := matrixProduct (W R' m') (evaluatedTable (matrix F' G' m' a' c') m' x') m'
  have e := (transpose_lookup P m' m' i j hi hj).eqTrans
    ((weighted_row_entry F' G' m' a' c' x' R' j i hs rs ss hj hi).eqTrans
      (qmul_congr (.eqRefl _) (transpose_lookup (W R' m') m' m' i j hi hj).eqSymm))
  simpa only [Δ,F',G',m',a',c',x',R',i,j,P,List.map_cons,Fm.shift,subst_lt,Syn.shift,Syn.subst_var,
    Fin.succ_zero_eq_one,subst_transpose,subst_W,subst_evaluatedTable,subst_matrixProduct,
    GaussianPolynomialMonicNorm.subst_matrix,subst_valuesData] using e

/-- On an actual complete root list the multiplication norm is a product
of the values at those roots, including zero factors. -/
theorem norm_evaluation_product (F G m a c x R : PTm n)
    (h : Γ ⊢[PRAAx] GaussianPolynomialMonicNorm.input F G m a c)
    (hR : Γ ⊢[PRAAx] split F m x R) : Γ ⊢[PRAAx]
    evaluate (norm F G m a c) x ≐ valueProduct G m x R := by
  let M := evaluatedTable (matrix F G m a c) m x
  let B := matrixProduct (W R m) M m
  let w := scalarDet (W R m) m
  let b := scalarDet M m
  let v := valueProduct G m x R
  let z := GaussianNormFiberDivisibility.inverseScalar R m
  have sz : Γ ⊢[PRAAx] le (length R) m := le_congr hR.andE₁.eqSymm (.eqRefl _) (le_refl _)
  have inverse : Γ ⊢[PRAAx] qmul w z ≐ GaussianRationalSyntheticDivision.qone :=
    GaussianFiberDeterminantNonzero.determinant_inverse R m hR.andE₂.andE₁ sz
  have fact : Γ ⊢[PRAAx] qmul w b ≐ qmul v w :=
    (scalar_det_multiply (W R m) M m).eqSymm.eqTrans
      ((scalar_det_transpose B m).eqSymm.eqTrans
        ((determinant_scale_columns valuesBody _ _ m (valuesData G m x R)
          (weighted_columns F G m a c x R h hR.andE₂.andE₂ hR.andE₁)).eqTrans
          (qmul_congr (.eqRefl v) (scalar_det_transpose (W R m) m))))
  have hb := GaussianScalarDeterminant.scalar_det_canonical (Γ := Γ) M m
  have hv := GaussianRationalFiniteProduct.product_canonical (Γ := Γ) valuesBody m (valuesData G m x R)
  have cancel := GaussianNormFiberDivisibility.multiply_inverse_cancel w z b inverse hb
  have cancelV := GaussianNormFiberDivisibility.multiply_inverse_cancel w z v inverse hv
  exact (determinant_evaluation_specialization _ _ _ _
    (GaussianPolynomialMonicNorm.multiplication_table_shape _ _ _ _ _ h.andE₁ h.andE₂.andE₂)).eqTrans
      (cancel.eqSymm.eqTrans ((qmul_congr (.eqRefl z) (fact.eqTrans (GaussianRationalPowerAlgebra.qmul_commutative _ _))).eqTrans cancelV))

def productValues (G H C m x R : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift m) ⟶
    evaluate (values (Syn.shift C) (Syn.shift m) (Syn.shift x)) (entry (Syn.shift R) (var 0)) ≐
      qmul (evaluate (values (Syn.shift G) (Syn.shift m) (Syn.shift x)) (entry (Syn.shift R) (var 0)))
        (evaluate (values (Syn.shift H) (Syn.shift m) (Syn.shift x)) (entry (Syn.shift R) (var 0))))
ipra_subst productValues [Syn.subst_shift, Syn.shift_subst]

private def leftValuesBody : PTm 2 := inst2 valuesBody (var 0) (fstT (var 1))
private def rightValuesBody : PTm 2 := inst2 valuesBody (var 0) (sndT (var 1))

private theorem left_values_at (i x y : PTm n) : Γ ⊢[PRAAx]
    inst2 leftValuesBody i (pairT x y) ≐ inst2 valuesBody i x := by
  have read : inst2 leftValuesBody i (pairT x y) = inst2 valuesBody i (fstT (pairT x y)) := by
    simp only [leftValuesBody,inst2,Syn.subst_subst]
    congr 1
    funext k
    fin_cases k <;> simp
  rw [read]
  exact congrInst2 valuesBody (.eqRefl _) (fst_pair x y)

private theorem right_values_at (i x y : PTm n) : Γ ⊢[PRAAx]
    inst2 rightValuesBody i (pairT x y) ≐ inst2 valuesBody i y := by
  have read : inst2 rightValuesBody i (pairT x y) = inst2 valuesBody i (sndT (pairT x y)) := by
    simp only [rightValuesBody,inst2,Syn.subst_subst]
    congr 1
    funext k
    fin_cases k <;> simp
  rw [read]
  exact congrInst2 valuesBody (.eqRefl _) (snd_pair x y)

theorem value_product_multiply (G H C m x R : PTm n) (h : Γ ⊢[PRAAx] productValues G H C m x R) :
    Γ ⊢[PRAAx] valueProduct C m x R ≐ qmul (valueProduct G m x R) (valueProduct H m x R) := by
  let prodBody := GaussianRationalProductAlgebra.multiplyBody leftValuesBody rightValuesBody
  let D := pairT (valuesData G m x R) (valuesData H m x R)
  have split : Γ ⊢[PRAAx] qprod valuesBody m (valuesData C m x R) ≐ qprod prodBody m D := by
    refine GaussianRationalFiniteProduct.product_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let G' := Syn.shift G
    let H' := Syn.shift H
    let C' := Syn.shift C
    let m' := Syn.shift m
    let x' := Syn.shift x
    let R' := Syn.shift R
    let i : PTm (n+1) := var 0
    let Δ := lt i m' :: Γ.map Fm.shift
    have he : Δ ⊢[PRAAx] evaluate (values C' m' x') (entry R' i) ≐
        qmul (evaluate (values G' m' x') (entry R' i)) (evaluate (values H' m' x') (entry R' i)) :=
      .impE h.allOpen.wk Prf.hyp0
    have left := (left_values_at (Γ := Δ) i (valuesData G' m' x' R') (valuesData H' m' x' R')).eqTrans
      (value_body_at G' m' x' R' i)
    have right := (right_values_at (Γ := Δ) i (valuesData G' m' x' R') (valuesData H' m' x' R')).eqTrans
      (value_body_at H' m' x' R' i)
    simpa only [Δ,G',H',C',m',x',R',i,D,prodBody,Syn.shift,subst_pairT,subst_valuesData,
      GaussianRationalProductAlgebra.multiply_body_at] using
        (value_body_at C' m' x' R' i).eqTrans (he.eqTrans (qmul_congr left right).eqSymm)
  have first : Γ ⊢[PRAAx] qprod leftValuesBody m D ≐ valueProduct G m x R := by
    refine GaussianRationalFiniteProduct.product_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simpa only [D,Syn.shift,subst_pairT,subst_valuesData] using
      (left_values_at (var 0) (valuesData (Syn.shift G) (Syn.shift m) (Syn.shift x) (Syn.shift R))
        (valuesData (Syn.shift H) (Syn.shift m) (Syn.shift x) (Syn.shift R)))
  have second : Γ ⊢[PRAAx] qprod rightValuesBody m D ≐ valueProduct H m x R := by
    refine GaussianRationalFiniteProduct.product_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simpa only [D,Syn.shift,subst_pairT,subst_valuesData] using
      (right_values_at (var 0) (valuesData (Syn.shift G) (Syn.shift m) (Syn.shift x) (Syn.shift R))
        (valuesData (Syn.shift H) (Syn.shift m) (Syn.shift x) (Syn.shift R)))
  exact split.eqTrans ((GaussianRationalProductAlgebra.product_multiply _ _ _ _).eqTrans (qmul_congr first second))

def valuesNonzero (G m x R : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶
    neg (evaluate (values (Syn.shift G) (Syn.shift m) (Syn.shift x)) (entry (Syn.shift R) (var 0)) ≐ qzero))

private def inverseValuesBody : PTm 2 := GaussianRationalReciprocal.reciprocal valuesBody

theorem value_product_nonzero (G m x R : PTm n) (h : Γ ⊢[PRAAx] valuesNonzero G m x R) :
    Γ ⊢[PRAAx] neg (valueProduct G m x R ≐ qzero) := by
  let t := GaussianRationalProductAlgebra.multiplyBody valuesBody inverseValuesBody
  let D := valuesData G m x R
  have oneTerms : Γ ⊢[PRAAx] GaussianRationalProductAlgebra.oneTerms t m D := by
    refine .allI (.impI ?_)
    let G' := Syn.shift G
    let m' := Syn.shift m
    let x' := Syn.shift x
    let R' := Syn.shift R
    let i : PTm (n+1) := var 0
    let Δ := lt i m' :: Γ.map Fm.shift
    let v := evaluate (values G' m' x') (entry R' i)
    have nv : Δ ⊢[PRAAx] neg (v ≐ qzero) := .impE h.allOpen.wk Prf.hyp0
    have cv := GaussianRationalHorner.horner_canonical (Γ := Δ) (values G' m' x') (entry R' i) (length (values G' m' x'))
    have e := GaussianRationalReciprocal.reciprocal_identity v
      (GaussianRationalFiniteRoots.norm_positive_of_nonzero v cv nv)
    have read := value_body_at (Γ := Δ) G' m' x' R' i
    have inv : Δ ⊢[PRAAx] inst2 inverseValuesBody i (valuesData G' m' x' R') ≐ GaussianRationalReciprocal.reciprocal v := by
      simpa only [v,inverseValuesBody,inst2,GaussianRationalReciprocal.subst_reciprocal] using
        (show Δ ⊢[PRAAx] GaussianRationalReciprocal.reciprocal (inst2 valuesBody i (valuesData G' m' x' R')) ≐
            GaussianRationalReciprocal.reciprocal v from by
          ipra_congr (GaussianRationalReciprocal.reciprocal (var 0) : PTm 1) with [read])
    simpa only [Δ,G',m',x',R',i,D,t,Syn.shift,subst_valuesData,GaussianRationalProductAlgebra.multiply_body_at,
      GaussianRationalReciprocal.qone,GaussianRationalSyntheticDivision.qone] using
      (qmul_congr read inv).eqTrans e
  have eq := (GaussianRationalProductAlgebra.product_multiply (Γ := Γ) valuesBody inverseValuesBody m D).eqSymm.eqTrans
    (GaussianRationalProductAlgebra.product_one_of_terms t m D oneTerms)
  refine .impI ?_
  have zeroProduct : (valueProduct G m x R ≐ qzero) :: Γ ⊢[PRAAx]
      qmul (valueProduct G m x R) (qprod inverseValuesBody m D) ≐ qzero :=
    (qmul_congr Prf.hyp0 (.eqRefl _)).eqTrans (GaussianRationalSyntheticDivision.qmul_zero_left _)
  exact .impE GaussianRationalCurveFibers.gaussian_one_nonzero (eq.wk.eqSymm.eqTrans zeroProduct)

end LeanProofs.IPRA.Analysis.GaussianMonicSplitNorm
