import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteAlgebraEmbedding
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.RuntimeDeterminantPermutationReading

/-!
# Products in the common finite algebra

A primitive recursion multiplies vectors using the same finite multiplication
table. This supplies the product part of the source minor determinant
expansion and the separate product of determinant twists.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteAlgebraProducts

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RuntimeDeterminantPermutationReading (eval_entry)
open StandardArithmetic (eval_ap2)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral read_eq_of_value_eq)
open TerminalFiniteAlgebraEmbedding (basisProductVector subst_basisProductVector basisProductEntry readBasisVector basis_product_reads_mul)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def productData (T D U x : PTm k) : PTm k := pairT (pairT T D) (pairT U x)

ipra_subst productData [subst_pairT]

private def baseBody : PTm 1 := fstT (sndT (var 0))

private def stepBody (t : PTm 2) : PTm 3 :=
  basisProductVector (fstT (fstT (var 2))) (sndT (fstT (var 2))) (var 1)
    (inst2 t (var 0) (sndT (sndT (var 2))))

private def productF (t : PTm 2) : PR 2 := rec2 baseBody (stepBody t)

/-- Compute the product of the coded factors supplied by the body. `U` is the chosen
code for one, and each intermediate vector uses the same multiplication table. -/
def basisProductFold (t : PTm 2) (T D U N x : PTm k) : PTm k :=
  ap2 (productF t) N (productData T D U x)

ipra_subst basisProductFold [subst_ap2, subst_productData]

theorem basis_product_fold_zero (t : PTm 2) (T D U x : PTm k) :
    Γ ⊢[PRAAx] basisProductFold t T D U zero x ≐ U := by
  unfold basisProductFold productF
  refine (rec2_zero baseBody (stepBody t) (productData T D U x)).eqTrans ?_
  simp only [baseBody, productData, Syn.subst_var, subst_fstT, subst_sndT]
  exact (congrFst (snd_pair (pairT T D) (pairT U x))).eqTrans (fst_pair U x)

theorem basis_product_fold_succ (t : PTm 2) (T D U N x : PTm k) :
    Γ ⊢[PRAAx] basisProductFold t T D U (succ N) x ≐
      basisProductVector T D (basisProductFold t T D U N x) (inst2 t N x) := by
  refine (rec2_succ baseBody (stepBody t) N (productData T D U x)).eqTrans ?_
  simp only [stepBody, subst_basisProductVector, subst_fstT, subst_sndT, subst_inst2,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  simp only [basisProductFold, productF, productData, stepBody]
  have td := fst_pair (Γ := Γ) (pairT T D) (pairT U x)
  have ux := snd_pair (Γ := Γ) (pairT T D) (pairT U x)
  ipra_congr (basisProductVector (var 0) (var 1) (var 2) (inst2 t (var 3) (var 4)) : PTm 5)
    with [(congrFst td).eqTrans (fst_pair T D), (congrSnd td).eqTrans (snd_pair T D),
      .eqRefl _, .eqRefl N, (congrSnd ux).eqTrans (snd_pair U x)]

theorem read_basis_vector_of_value_eq {K : Type*} [CommRing K] (φ : ℂ →+* K)
    {A B : PTm k} (D : PTm k) (e : Fin k → ℕ) (basis : Fin (termValue D e) → K)
    (h : termValue A e = termValue B e) :
    readBasisVector φ A D e basis = readBasisVector φ B D e basis := by
  unfold readBasisVector
  apply Finset.sum_congr rfl
  intro i _
  have atEntry : termValue (entry A (num i.val)) e = termValue (entry B (num i.val)) e := by
    rw [eval_entry, eval_entry, h]
  rw [read_eq_of_value_eq e atEntry]

/-- The actual fold evaluates to the finite product of the same coded factors
under every embedding satisfying the basis multiplication law. -/
theorem basis_product_fold_reads_prod {K : Type*} [CommRing K] (φ : ℂ →+* K)
    (t : PTm 2) (T D U N x : PTm k) (e : Fin k → ℕ) (basis : Fin (termValue D e) → K)
    (h : ∀ i j, basis i * basis j = ∑ l : Fin (termValue D e),
      φ (readGaussian (basisProductEntry T (num i.val) (num j.val) (num l.val)) e) * basis l)
    (hU : readBasisVector φ U D e basis = 1) :
    readBasisVector φ (basisProductFold t T D U N x) D e basis =
      ∏ j ∈ Finset.range (termValue N e), readBasisVector φ (inst2 t (num j) x) D e basis := by
  have numeral (s : ℕ) : readBasisVector φ (basisProductFold t T D U (num s) x) D e basis =
      ∏ j ∈ Finset.range s, readBasisVector φ (inst2 t (num j) x) D e basis := by
    induction s with
    | zero =>
      have h0 := StandardArithmetic.eval_eq e (basis_product_fold_zero (Γ := []) t T D U x)
      rw [num, read_basis_vector_of_value_eq φ D e basis h0, hU, Finset.prod_range_zero]
    | succ s ih =>
      have hs := StandardArithmetic.eval_eq e (basis_product_fold_succ (Γ := []) t T D U (num s) x)
      rw [num, read_basis_vector_of_value_eq φ D e basis hs, basis_product_reads_mul φ _ _ _ _ _ basis h,
        ih, Finset.prod_range_succ]
  have codeEq : termValue (basisProductFold t T D U N x) e =
      termValue (basisProductFold t T D U (num (termValue N e)) x) e := by
    unfold basisProductFold
    rw [eval_ap2, eval_ap2, eval_numeral]
  exact (read_basis_vector_of_value_eq φ D e basis codeEq).trans (numeral (termValue N e))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteAlgebraProducts
