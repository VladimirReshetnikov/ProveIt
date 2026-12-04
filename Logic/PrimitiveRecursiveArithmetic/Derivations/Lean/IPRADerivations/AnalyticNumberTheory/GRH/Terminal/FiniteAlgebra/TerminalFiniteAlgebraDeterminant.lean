import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteAlgebraProducts
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteAlgebraSums
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.RuntimeDeterminantSignReading

/-!
# A determinant over the same literal finite algebra

Use the retained permutation enumeration for the Leibniz formula. Each
factor is an actual coded matrix entry, each product uses the same algebra
tensor, and the final sum uses the signs of those exact permutations.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteAlgebraDeterminant

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell signPoint subst_signPoint)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count digit subst_digit)
open RuntimeDeterminantPermutationReading (eval_entry retainedEquiv retainedPermutation_digit)
open RuntimeDeterminantSignReading (read_signPoint_eq_sign)
open StandardGaussian (readGaussian readGaussian_congr)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFiniteAlgebraEmbedding (basisProductEntry readBasisVector)
open TerminalFiniteAlgebraProducts (basisProductFold subst_basisProductFold basis_product_fold_reads_prod
  read_basis_vector_of_value_eq)
open TerminalFiniteAlgebraSums (weightedBasisSum weighted_basis_sum_reads_sum)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def factorData (A m w : PTm k) : PTm k := pairT A (pairT m w)

ipra_subst factorData [subst_pairT]

private def factorTerm (A m w i : PTm k) : PTm k := cell A (digit m w i) i

ipra_subst factorTerm [subst_cell, subst_digit]

private def factorBody : PTm 2 :=
  factorTerm (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

private theorem factor_body_at (A m w i : PTm k) :
    Γ ⊢[PRAAx] inst2 factorBody i (factorData A m w) ≐ factorTerm A m w i := by
  simp only [factorBody, factorData, inst2, subst_factorTerm, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) A (pairT m w)
  ipra_congr (factorTerm (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair A (pairT m w), (congrFst tail).eqTrans (fst_pair m w),
      (congrSnd tail).eqTrans (snd_pair m w), .eqRefl i]

private def termsData (T D U A m : PTm k) : PTm k := pairT (pairT T D) (pairT U (pairT A m))

private def productTerm (T D U A m s : PTm k) : PTm k :=
  basisProductFold factorBody T D U m (factorData A m (wordCode m s))

ipra_subst productTerm [subst_basisProductFold, subst_wordCode, subst_factorData]

private def productBody : PTm 2 :=
  productTerm (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (sndT (var 1)))
    (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

private def signTerm (m s : PTm k) : PTm k := signPoint m (wordCode m s)

ipra_subst signTerm [subst_signPoint, subst_wordCode]

private def signBody : PTm 2 := signTerm (sndT (sndT (sndT (var 1)))) (var 0)

private theorem product_body_at (T D U A m s : PTm k) :
    Γ ⊢[PRAAx] inst2 productBody s (termsData T D U A m) ≐ productTerm T D U A m s := by
  simp only [productBody, termsData, inst2, subst_productTerm, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have td := fst_pair (Γ := Γ) (pairT T D) (pairT U (pairT A m))
  have uam := snd_pair (Γ := Γ) (pairT T D) (pairT U (pairT A m))
  have am := (congrSnd uam).eqTrans (snd_pair U (pairT A m))
  ipra_congr (productTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [(congrFst td).eqTrans (fst_pair T D), (congrSnd td).eqTrans (snd_pair T D),
      (congrFst uam).eqTrans (fst_pair U (pairT A m)), (congrFst am).eqTrans (fst_pair A m),
      (congrSnd am).eqTrans (snd_pair A m), .eqRefl s]

private theorem sign_body_at (T D U A m s : PTm k) :
    Γ ⊢[PRAAx] inst2 signBody s (termsData T D U A m) ≐ signTerm m s := by
  simp only [signBody, termsData, inst2, subst_signTerm, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have uam := snd_pair (Γ := Γ) (pairT T D) (pairT U (pairT A m))
  have am := (congrSnd uam).eqTrans (snd_pair U (pairT A m))
  ipra_congr (signTerm (var 0) (var 1) : PTm 2)
    with [(congrSnd am).eqTrans (snd_pair A m), .eqRefl s]

/-- Determinant code of the given square matrix of finite-algebra vectors. -/
def basisDeterminant (T D U A m : PTm k) : PTm k :=
  weightedBasisSum signBody productBody D (count m) (termsData T D U A m)

/-- The matrix read using the supplied common embedding. -/
noncomputable def embeddedMatrix {K : Type*} [CommRing K] (φ : ℂ →+* K)
    (A m D : PTm k) (e : Fin k → ℕ) (basis : Fin (termValue D e) → K) :
    Matrix (Fin (termValue m e)) (Fin (termValue m e)) K :=
  fun j i => readBasisVector φ (cell A (num j.val) (num i.val)) D e basis

/-- The actual determinant code reads as the determinant of the same matrix
under every embedding of the finite algebra. -/
theorem basis_determinant_reads_det {K : Type*} [CommRing K] (φ : ℂ →+* K)
    (T D U A m : PTm k) (e : Fin k → ℕ) (basis : Fin (termValue D e) → K)
    (h : ∀ i j, basis i * basis j = ∑ l : Fin (termValue D e),
      φ (readGaussian (basisProductEntry T (num i.val) (num j.val) (num l.val)) e) * basis l)
    (hU : readBasisVector φ U D e basis = 1) :
    readBasisVector φ (basisDeterminant T D U A m) D e basis = (embeddedMatrix φ A m D e basis).det := by
  classical
  unfold basisDeterminant
  rw [weighted_basis_sum_reads_sum, Matrix.det_apply]
  let E := retainedEquiv m e
  let X := termsData T D U A m
  calc
    _ = ∑ s : Fin (termValue (count m) e),
        φ (readGaussian (inst2 signBody (num s.val) X) e) *
          readBasisVector φ (inst2 productBody (num s.val) X) D e basis :=
      (Fin.sum_univ_eq_sum_range (fun s : ℕ =>
        φ (readGaussian (inst2 signBody (num s) X) e) * readBasisVector φ (inst2 productBody (num s) X) D e basis) _).symm
    _ = ∑ s : Fin (termValue (count m) e),
        ((Equiv.Perm.sign (E s) : ℤ) : K) * ∏ i : Fin (termValue m e), embeddedMatrix φ A m D e basis (E s i) i := by
      apply Finset.sum_congr rfl
      intro s _
      let w := wordCode m (num s.val)
      have digits (i : Fin (termValue m e)) : termValue (digit m w (num i.val)) e = (E s i).val :=
        (retainedPermutation_digit m e s i).symm
      have sign := read_signPoint_eq_sign m w e (E s) digits
      rw [readGaussian_congr e (sign_body_at T D U A m (num s.val)), signTerm, sign, map_intCast,
        read_basis_vector_of_value_eq φ D e basis (StandardArithmetic.eval_eq e (product_body_at T D U A m (num s.val))),
        productTerm, basis_product_fold_reads_prod φ _ _ _ _ _ _ e basis h hU]
      congr 1
      refine (Fin.prod_univ_eq_prod_range (fun i : ℕ =>
        readBasisVector φ (inst2 factorBody (num i) (factorData A m w)) D e basis) _).symm.trans ?_
      apply Finset.prod_congr rfl
      intro i _
      rw [read_basis_vector_of_value_eq φ D e basis (StandardArithmetic.eval_eq e (factor_body_at A m w (num i.val)))]
      apply read_basis_vector_of_value_eq φ D e basis
      simp only [factorTerm, cell, eval_entry, eval_numeral, digits i]
    _ = _ := by
      simp only [Units.smul_def, zsmul_eq_mul]
      exact E.sum_comp (fun σ : Equiv.Perm (Fin (termValue m e)) =>
        ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, embeddedMatrix φ A m D e basis (σ i) i)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteAlgebraDeterminant
