import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalPolynomialMonicNorm
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantMultiplication
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantFullRank
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarIdentityDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeProduct
import IPRADerivations.Foundations.BoundedSyntax

/-!
# Scalar norms from actual rational monic multiplication tables

Specialize the stored polynomial cells to read the rational multiplication
table. Its scalar determinant agrees with the existing polynomial norm.
An exact cell check verifies a supplied product table or identity product
with an inverse table. The latter implies a nonzero norm and licenses the
rational prime product formula at its computed cutoff.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.RationalMonicScalarNorm

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell tableShape rowCells)
open GaussianScalarDeterminant
  (scalarDet scalarCellsEqual evaluatedTable subst_evaluatedTable scalar_det_congr)
open GaussianScalarIdentityDeterminant (identityTable identity_det_of_values)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_left)
open RationalGaussianEmbedding (embed scalarZero embed_eq_iff embed_congr)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding)
open RationalArgmin (rationalEq)
open RationalPolynomialGaussianEmbedding (evaluate subst_evaluate)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def evaluationBody : PTm 3 := evaluate (cell (fstT (var 2)) (var 0) (var 1)) (sndT (var 2))
def scalarTable (M m z : PTm n) : PTm n := table evaluationBody m m (pairT M z)
ipra_subst scalarTable

theorem scalar_table_lookup (M m z r j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx]
    cell (scalarTable M m z) r j ≐ evaluate (cell M r j) z := by
  refine (table_lookup evaluationBody m m (pairT M z) r j hr hj).eqTrans ?_
  ipra_congr (evaluate (cell (var 0) (var 1) (var 2)) (var 3) : PTm 4) with
    [fst_pair M z, Prf.eqRefl r, Prf.eqRefl j, snd_pair M z] using [evaluationBody,inst3]

private theorem polynomial_cell_length (A m L r j : PTm n) (h : Γ ⊢[PRAAx] tableShape A m L)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] length (cell A r j) ≐ succ L := by
  have row : Γ ⊢[PRAAx] lt r m ⟶ rowCells A m L r := by
    simpa [tableShape] using h.andE₂.andE₂.allE r
  have column : Γ ⊢[PRAAx] lt j m ⟶ length (cell A r j) ≐ succ L := by
    simpa [rowCells] using (.impE row hr : Γ ⊢[PRAAx] rowCells A m L r).allE j
  exact .impE column hj

private theorem scalar_table_embedding (M P m L z : PTm n)
    (hM : Γ ⊢[PRAAx] tableShape M m L) (hP : Γ ⊢[PRAAx] tableShape P m L)
    (h : Γ ⊢[PRAAx] RationalPolynomialDeterminantTransport.matrixEmbedded M P m L) : Γ ⊢[PRAAx]
    scalarCellsEqual (RationalRowSpanGaussianEmbedding.matrix (scalarTable M m z) m m)
      (evaluatedTable P m (embed z)) m := by
  refine .allI (.impI (.allI (.impI ?_)))
  let M' := Syn.shift (Syn.shift M)
  let P' := Syn.shift (Syn.shift P)
  let m' := Syn.shift (Syn.shift m)
  let L' := Syn.shift (Syn.shift L)
  let z' := Syn.shift (Syn.shift z)
  let r : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  let Δ := lt j m' :: lt r m' :: (Γ.map Fm.shift).map Fm.shift
  have hr : Δ ⊢[PRAAx] lt r m' := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j m' := Prf.hyp0
  have hs : Δ ⊢[PRAAx] RationalPolynomialDeterminantTransport.matrixEmbedded M' P' m' L' := by
    simpa only [Δ,M',P',m',L',Fm.shift,RationalPolynomialDeterminantTransport.subst_matrixEmbedded,Syn.shift] using h.shift.shift.wk.wk
  have hMs : Δ ⊢[PRAAx] tableShape M' m' L' := by
    simpa only [Δ,M',m',L',Fm.shift,GaussianPolynomialDeterminantTerms.subst_tableShape,Syn.shift] using hM.shift.shift.wk.wk
  have hPs : Δ ⊢[PRAAx] tableShape P' m' L' := by
    simpa only [Δ,P',m',L',Fm.shift,GaussianPolynomialDeterminantTerms.subst_tableShape,Syn.shift] using hP.shift.shift.wk.wk
  have hcell := RationalPolynomialDeterminantTransport.cell_embedded M' P' m' L' r j hs hr hj
  have transport := RationalPolynomialBuffersGaussianEmbedding.evaluation_transport _ _ _ z'
    (polynomial_cell_length M' m' L' r j hMs hr hj) (polynomial_cell_length P' m' L' r j hPs hr hj) hcell
  have e := (matrix_lookup (scalarTable M' m' z') m' m' r j hr hj).eqTrans
    ((embed_congr (scalar_table_lookup M' m' z' r j hr hj)).eqTrans
      (transport.eqTrans (GaussianScalarDeterminant.evaluated_lookup P' m' (embed z') r j hr hj).eqSymm))
  simpa only [Δ,M',P',m',L',z',r,j,List.map_cons,Fm.shift,subst_lt,Syn.shift,Syn.subst_var,
    Fin.succ_zero_eq_one,subst_scalarTable,RationalRowSpanGaussianEmbedding.subst_matrix,
    subst_evaluatedTable,RationalGaussianEmbedding.subst_embed] using GaussianRationalValueEquality.value_equal_of_code e

/-- The degree-zero coefficient-field specialization of the stored matrix. -/
def multiplicationMatrix (F G m : PTm n) : PTm n :=
  scalarTable (RationalPolynomialMultiplicationMatrixGaussianEmbedding.matrix F G m zero zero) m scalarZero
def embeddedMatrix (F G m : PTm n) : PTm n :=
  RationalRowSpanGaussianEmbedding.matrix (multiplicationMatrix F G m) m m
def norm (F G m : PTm n) : PTm n := determinant (multiplicationMatrix F G m) m
ipra_subst multiplicationMatrix
ipra_subst embeddedMatrix
ipra_subst norm

/-- Each entry is read from the corresponding computed companion stage. -/
theorem multiplication_matrix_entry (F G m r j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (multiplicationMatrix F G m) r j ≐
      evaluate (Foundations.MasterCertificate.entry
        (RationalPolynomialMultiplicationMatrixGaussianEmbedding.stage F G m zero zero j)
        (GaussianPolynomialMultiplicationMatrix.slot m r)) scalarZero := by
  let M := RationalPolynomialMultiplicationMatrixGaussianEmbedding.matrix F G m zero zero
  let source := RationalPolynomialMultiplicationMatrixGaussianEmbedding.stage F G m zero zero j
  have matrixCell := RationalPolynomialMultiplicationMatrixGaussianEmbedding.matrix_cell (Γ := Γ) F G m zero zero r j hr hj
  have value : Γ ⊢[PRAAx] evaluate (cell M r j) scalarZero ≐
      evaluate (RationalPolynomialMultiplicationMatrixGaussianEmbedding.matrixEntry F G m zero zero r j) scalarZero := by
    ipra_congr (evaluate (var 0) (var 1) : PTm 2) with [matrixCell, Prf.eqRefl (scalarZero : PTm n)] using [M]
  exact (scalar_table_lookup M m scalarZero r j hr hj).eqTrans
    (value.eqTrans (RationalPolynomialBuffersGaussianEmbedding.pad_evaluation
      (Foundations.MasterCertificate.entry source (GaussianPolynomialMultiplicationMatrix.slot m r))
      (GaussianPolynomialMultiplicationMatrix.padding m zero zero j) scalarZero))

theorem norm_embedding (F G m : PTm n) : Γ ⊢[PRAAx] embed (norm F G m) ≐ scalarDet (embeddedMatrix F G m) m :=
  determinant_embedding (multiplicationMatrix F G m) m

theorem norm_matches_polynomial (F G m : PTm n)
    (h : Γ ⊢[PRAAx] GaussianPolynomialMonicNorm.input F G m zero zero) : Γ ⊢[PRAAx]
    rationalEq (norm F G m) (evaluate (RationalPolynomialMonicNorm.norm F G m zero zero) scalarZero) := by
  let M := RationalPolynomialMultiplicationMatrixGaussianEmbedding.matrix F G m zero zero
  let F' := RationalRowSpanGaussianEmbedding.matrix F m one
  let G' := RationalRowSpanGaussianEmbedding.matrix G m one
  let P := GaussianPolynomialMonicNorm.matrix F' G' m zero zero
  let L := GaussianPolynomialMonicNorm.width m zero zero
  have hE : Γ ⊢[PRAAx] RationalPolynomialDeterminantTransport.matrixEmbedded M P m L :=
    RationalPolynomialMonicNorm.matrix_embedded F G m zero zero h
  have hM : Γ ⊢[PRAAx] tableShape M m L :=
    RationalPolynomialMultiplicationMatrixGaussianEmbedding.matrix_shape F G m zero zero h
  have hP : Γ ⊢[PRAAx] tableShape P m L :=
    GaussianPolynomialMonicNorm.multiplication_table_shape _ _ _ _ _ h.andE₁
      (RationalPolynomialMonicNorm.gaussian_input F G m zero zero h).andE₂.andE₂
  have special := GaussianScalarDeterminant.determinant_evaluation_specialization P m L (embed scalarZero) hP
  exact (embed_eq_iff _ _).iffMp ((norm_embedding F G m).eqTrans
    ((scalar_det_congr _ _ _ (scalar_table_embedding M P m L scalarZero hM hP hE)).eqTrans
      (special.eqSymm.eqTrans (RationalPolynomialDeterminantTransport.evaluation_transport M P m L scalarZero hE).eqSymm)))

/-- A finite test of all entries after canonical scalar recoding. -/
def agreementSyntax (A B m : PTm n) : BFm n :=
  .all m (.all (Syn.shift m)
    (.eq (GaussianTranslatedNonconstant.recode (cell (Syn.shift (Syn.shift A)) (var 1) (var 0)))
      (GaussianTranslatedNonconstant.recode (cell (Syn.shift (Syn.shift B)) (var 1) (var 0)))))
def agreementBit (A B m : PTm n) : PTm n :=
  Foundations.BoundedSyntax.bit (agreementSyntax (var 0) (var 1) (var 2)) ![A,B,m]

theorem agreement_sound (A B m : PTm n) (h : Γ ⊢[PRAAx] agreementBit A B m ≐ one) :
    Γ ⊢[PRAAx] scalarCellsEqual A B m := by
  have checked := (Foundations.BoundedSyntax.bounded_reflection
    (agreementSyntax (var 0) (var 1) (var 2)) ![A,B,m]).iffMp h
  have allCells : Γ ⊢[PRAAx] Foundations.BoundedSyntax.formula (agreementSyntax A B m) := by
    simpa only [agreementSyntax,Foundations.BoundedSyntax.formula,Fm.subst_all,Fm.subst_imp,Fm.subst_eq,
      subst_lt,GaussianTranslatedNonconstant.subst_recode,subst_cell,Syn.subst_var,
      Syn.up_zero,Syn.up_succ,Syn.up_one,Syn.shift_var,Fin.succ_zero_eq_one,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using checked
  have allRows : Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift m) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
        GaussianTranslatedNonconstant.recode (cell (Syn.shift (Syn.shift A)) (var 1) (var 0)) ≐
          GaussianTranslatedNonconstant.recode (cell (Syn.shift (Syn.shift B)) (var 1) (var 0))) :=
    allCells.allOpen
  refine .allI (.impI (.allI (.impI ?_)))
  have term := Prf.impE allRows.wk Prf.hyp0
  exact (GaussianRationalValueEquality.recode_equal_iff _ _).iffMp (.impE term.allOpen.wk Prf.hyp0)

def productCheck (F G H C m : PTm n) : PTm n := agreementBit (embeddedMatrix F C m)
  (matrixProduct (embeddedMatrix F G m) (embeddedMatrix F H m) m) m
def inverseCheck (F G H m : PTm n) : PTm n := agreementBit
  (matrixProduct (embeddedMatrix F G m) (embeddedMatrix F H m) m) (identityTable m) m

theorem norm_multiply (F G H C m : PTm n) (h : Γ ⊢[PRAAx] productCheck F G H C m ≐ one) :
    Γ ⊢[PRAAx] rationalEq (norm F C m) (RationalArithmetic.multiply (norm F G m) (norm F H m)) := by
  exact (embed_eq_iff _ _).iffMp ((norm_embedding F C m).eqTrans
    ((scalar_det_congr _ _ _ (agreement_sound _ _ _ h)).eqTrans
      ((GaussianScalarDeterminantMultiplication.scalar_det_multiply _ _ m).eqTrans
        ((qmul_congr (norm_embedding F G m).eqSymm (norm_embedding F H m).eqSymm).eqTrans
          (RationalGaussianEmbedding.embed_multiply _ _).eqSymm))))

theorem inverse_norm_product (F G H m : PTm n) (h : Γ ⊢[PRAAx] inverseCheck F G H m ≐ one) :
    Γ ⊢[PRAAx] qmul (scalarDet (embeddedMatrix F G m) m) (scalarDet (embeddedMatrix F H m) m) ≐ qone :=
  (GaussianScalarDeterminantMultiplication.scalar_det_multiply _ _ _).eqSymm.eqTrans
    (identity_det_of_values _ _ (agreement_sound _ _ _ h))

theorem norm_nonzero (F G H m : PTm n) (h : Γ ⊢[PRAAx] inverseCheck F G H m ≐ one) :
    Γ ⊢[PRAAx] neg (scalarDet (embeddedMatrix F G m) m ≐ qzero) := by
  refine .impI ?_
  have z : (scalarDet (embeddedMatrix F G m) m ≐ qzero) :: Γ ⊢[PRAAx]
      qmul (scalarDet (embeddedMatrix F G m) m) (scalarDet (embeddedMatrix F H m) m) ≐ qzero :=
    (qmul_congr Prf.hyp0 (.eqRefl _)).eqTrans (qmul_zero_left _)
  exact .impE GaussianRationalCurveFibers.gaussian_one_nonzero
    ((inverse_norm_product F G H m h).wk.eqSymm.eqTrans z)

theorem norm_nonzero_of_full_rank (F G m : PTm n)
    (h : Γ ⊢[PRAAx] GaussianRationalRankNullityCriterion.rank (embeddedMatrix F G m) m m ≐ m) :
    Γ ⊢[PRAAx] neg (scalarDet (embeddedMatrix F G m) m ≐ qzero) :=
  GaussianScalarDeterminantFullRank.scalar_det_nonzero_of_rank _ _
    (RationalRowSpanGaussianEmbedding.matrix_shape (multiplicationMatrix F G m) m m) h

open RationalSupMetric (numeratorOf denominatorOf)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductFormula (placeProduct)

def normPrimeBalance (F G m : PTm n) : Fm PTm n :=
  let N := RationalDeterminantPrimeProduct.cutoff (multiplicationMatrix F G m) m
  let a := zabs (numeratorOf (norm F G m))
  let d := denominatorOf (norm F G m)
  a * placeProduct N d a ≐ d * placeProduct N a d

theorem norm_prime_product_formula (F G H m : PTm n) (h : Γ ⊢[PRAAx] inverseCheck F G H m ≐ one) :
    Γ ⊢[PRAAx] normPrimeBalance F G m :=
  RationalDeterminantPrimeProduct.determinant_prime_product_formula _ _ (norm_nonzero F G H m h)

theorem norm_prime_product_of_full_rank (F G m : PTm n)
    (h : Γ ⊢[PRAAx] GaussianRationalRankNullityCriterion.rank (embeddedMatrix F G m) m m ≐ m) :
    Γ ⊢[PRAAx] normPrimeBalance F G m :=
  RationalDeterminantPrimeProduct.determinant_prime_product_formula _ _ (norm_nonzero_of_full_rank F G m h)

theorem norm_multiply_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (productCheck (var 0) (var 1) (var 2) (var 3) (var 4) ≐ one ⟶
      rationalEq (norm (var 0) (var 3) (var 4))
        (RationalArithmetic.multiply (norm (var 0) (var 1) (var 4)) (norm (var 0) (var 2) (var 4)))) :=
  closeUniv 5 (.impI (norm_multiply _ _ _ _ _ Prf.hyp0))

theorem norm_prime_product_formula_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (inverseCheck (var 0) (var 1) (var 2) (var 3) ≐ one ⟶ normPrimeBalance (var 0) (var 1) (var 3)) :=
  closeUniv 4 (.impI (norm_prime_product_formula _ _ _ _ Prf.hyp0))

theorem norm_prime_product_of_full_rank_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (GaussianRationalRankNullityCriterion.rank (embeddedMatrix (var 0) (var 1) (var 2)) (var 2) (var 2) ≐ var 2 ⟶
      normPrimeBalance (var 0) (var 1) (var 2)) :=
  closeUniv 3 (.impI (norm_prime_product_of_full_rank _ _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.RationalMonicScalarNorm
