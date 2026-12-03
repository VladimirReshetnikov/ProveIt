import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalScalarDeterminantGaussianEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantMultiplication

/-!
# Rational matrix multiplication and its actual determinant

Use the established rational row-combination program on each row of the
left matrix. The entrywise Gaussian embedding carries this producer to
the existing Gaussian matrix product and transfers multiplicativity.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.RationalMatrixProductDeterminant

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMatrixFiniteSums (matrixProduct product_lookup scalarDot scalarBody scalarData scalar_body_at)
open GaussianRationalRowSpan (combinationAt columnData columnBody column_body_at)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalPolynomialGaussianEmbedding (coefficients coefficient_lookup subst_coefficients)
open RationalGaussianEmbedding (embed embed_eq_iff embed_multiply embed_congr)
open GaussianScalarDeterminant (scalarCellsEqual scalarRowEqual scalar_det_congr)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def productBody : PTm 3 :=
  RationalRowSpanGaussianEmbedding.combinationAt (fstT (sndT (var 2))) (sndT (sndT (var 2)))
    (entry (fstT (var 2)) (var 0)) (var 1)

def product (A B m : PTm n) : PTm n := table productBody m m (pairT A (pairT B m))
ipra_subst product

theorem product_cell (A B m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (product A B m) i j ≐ RationalRowSpanGaussianEmbedding.combinationAt B m (entry A i) j := by
  refine (table_lookup productBody m m (pairT A (pairT B m)) i j hi hj).eqTrans ?_
  simp only [productBody, inst3, RationalRowSpanGaussianEmbedding.subst_combinationAt,
    subst_entry, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact RationalRowSpanGaussianEmbedding.combination_congr (snd_pair _ _).fstE (snd_pair _ _).sndE
    (Foundations.SequenceComposition.entry_congr (fst_pair _ _) (.eqRefl _)) (.eqRefl _)

theorem product_cell_embedding (A B m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] embed (cell (product A B m) i j) ≐
      cell (matrixProduct (matrix A m m) (matrix B m m) m) i j := by
  refine (embed_congr (product_cell A B m i j hi hj)).eqTrans
    ((RationalRowSpanGaussianEmbedding.combination_embedding B m m (entry A i) j hj).eqTrans
      (Prf.eqTrans ?_ (product_lookup _ _ _ _ _ hi hj).eqSymm))
  apply GaussianRationalFiniteSum.sum_congr_bounded columnBody scalarBody m
    (columnData (matrix B m m) (coefficients (entry A i) m) j)
    (scalarData (matrix A m m) (matrix B m m) i j)
  refine .allI (.impI ?_)
  let A' := Syn.shift A
  let B' := Syn.shift B
  let m' := Syn.shift m
  let i' := Syn.shift i
  let j' := Syn.shift j
  let k : PTm (n+1) := var 0
  let Δ := lt k m' :: Γ.map Fm.shift
  have hk : Δ ⊢[PRAAx] lt k m' := Prf.hyp0
  have hi' : Δ ⊢[PRAAx] lt i' m' := (Order.shift_lt hi).wk
  have es := (coefficient_lookup (Γ := Δ) (entry A' i') m' k hk).eqTrans
    (matrix_lookup A' m' m' i' k hi' hk).eqSymm
  have left := (column_body_at (matrix B' m' m') (coefficients (entry A' i') m') j' k).eqTrans
    (qmul_congr es (.eqRefl _))
  have right := scalar_body_at (Γ := Δ) (matrix A' m' m') (matrix B' m' m') i' j' k
  simpa only [Δ,A',B',m',i',j',k,Syn.shift,GaussianRationalRowSpan.subst_columnData,
    GaussianRationalMatrixFiniteSums.subst_scalarData,subst_matrix,subst_coefficients,subst_entry,subst_inst2] using
    left.eqTrans right.eqSymm

theorem determinant_product (A B m : PTm n) :
    Γ ⊢[PRAAx] RationalArgmin.rationalEq (determinant (product A B m) m)
      (RationalArithmetic.multiply (determinant A m) (determinant B m)) := by
  let X := matrix (product A B m) m m
  let Y := matrixProduct (matrix A m m) (matrix B m m) m
  have h : Γ ⊢[PRAAx] scalarCellsEqual X Y m := by
    refine .allI (.impI (.allI (.impI ?_)))
    let A₂ := Syn.shift (Syn.shift A)
    let B₂ := Syn.shift (Syn.shift B)
    let m₂ := Syn.shift (Syn.shift m)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let E := lt (var 0) m₂ :: Δ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
    have hi' : E ⊢[PRAAx] lt (var 1) m₂ := by
      simpa only [E,m₂,Syn.shift,subst_lt,Syn.subst_var,Fin.succ_zero_eq_one] using (Order.shift_lt hi).wk
    have hj : E ⊢[PRAAx] lt (var 0) m₂ := Prf.hyp0
    have e := (matrix_lookup (product A₂ B₂ m₂) m₂ m₂ (var 1) (var 0) hi' hj).eqTrans
      (product_cell_embedding A₂ B₂ m₂ (var 1) (var 0) hi' hj)
    simpa only [X,Y,E,Δ,A₂,B₂,m₂,Syn.shift,subst_product,subst_matrix,
      GaussianRationalMatrixFiniteSums.subst_matrixProduct,subst_cell,Fin.succ_zero_eq_one,Syn.subst_var] using
      GaussianRationalValueEquality.equal_values_of_recode_equal _ _ (GaussianTranslatedNonconstant.recode_congr e)
  have hprod := (scalar_det_congr X Y m h).eqTrans
    (GaussianScalarDeterminantMultiplication.scalar_det_multiply (matrix A m m) (matrix B m m) m)
  have eq := (determinant_embedding (product A B m) m).eqTrans (hprod.eqTrans
    ((qmul_congr (determinant_embedding A m).eqSymm (determinant_embedding B m).eqSymm).eqTrans
      (embed_multiply (determinant A m) (determinant B m)).eqSymm))
  exact (embed_eq_iff _ _).iffMp eq

end LeanProofs.IPRA.Analysis.RationalMatrixProductDeterminant
