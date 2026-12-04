import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteRationalAlgebra
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteAlgebraDeterminant

/-!
# Determinants and determinant products of original source field matrices

The determinant and the outer product both use the same finite rational
basis, including a code for its unit. This is the determinant part of the
original short-column construction, with distinct matrix arguments at the
different source weight places.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRationalAlgebraDeterminant

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFiniteAlgebraDeterminant (basisDeterminant embeddedMatrix basis_determinant_reads_det)
open TerminalFiniteAlgebraEmbedding (readBasisVector)
open TerminalFiniteAlgebraProducts (basisProductFold basis_product_fold_reads_prod read_basis_vector_of_value_eq)
open TerminalFiniteRationalAlgebra (rationalBasisVector rationalBasisTable rationalBasisImages
  rational_basis_embedding_law read_rational_basis_vector)
open TerminalSignedTableReading (vectorCode vector_entry)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k d m t : ℕ} {E K : Type*} [CommRing E] [Algebra ℚ E] [Field K] [CharZero K]

/-- Encode an actual square matrix over the selected rational field. -/
noncomputable def rationalBasisMatrix (B : Module.Basis (Fin d) ℚ E) (A : Matrix (Fin m) (Fin m) E) : PTm k :=
  vectorCode fun i => vectorCode fun j => rationalBasisVector B (A i j)

private theorem rational_basis_matrix_at (B : Module.Basis (Fin d) ℚ E) (A : Matrix (Fin m) (Fin m) E)
    (i j : Fin m) :
    ([] : List (Fm PTm k)) ⊢[PRAAx] cell (rationalBasisMatrix B A) (num i.val) (num j.val) ≐
      rationalBasisVector B (A i j) := by
  unfold rationalBasisMatrix
  exact (entry_congr (vector_entry (fun i => vectorCode fun j => rationalBasisVector B (A i j)) i)
    (.eqRefl (num j.val))).eqTrans (vector_entry (fun j => rationalBasisVector B (A i j)) j)

/-- The literal determinant of the finite field matrix. -/
noncomputable def rationalBasisDeterminant (B : Module.Basis (Fin d) ℚ E)
    (A : Matrix (Fin m) (Fin m) E) : PTm k :=
  basisDeterminant (rationalBasisTable B) (num d) (rationalBasisVector B 1) (rationalBasisMatrix B A) (num m)

/-- A supplied source matrix is read with its exact determinant under every embedding. -/
theorem read_rational_basis_determinant (φ : ℂ →+* K) (B : Module.Basis (Fin d) ℚ E)
    (σ : E →ₐ[ℚ] K) (e : Fin k → ℕ) (A : Matrix (Fin m) (Fin m) E) :
    readBasisVector φ (rationalBasisDeterminant B A) (num d) e (rationalBasisImages B σ e) = σ A.det := by
  unfold rationalBasisDeterminant
  have hU : readBasisVector φ (rationalBasisVector B 1) (num d) e (rationalBasisImages B σ e) = 1 := by
    rw [read_rational_basis_vector, map_one]
  rw [basis_determinant_reads_det φ _ _ _ _ _ e _ (rational_basis_embedding_law φ B σ e) hU]
  let iCast : Fin (termValue (num m : PTm k) e) ≃ Fin m := finCongr (eval_numeral _ _)
  have matrix_eq : embeddedMatrix φ (rationalBasisMatrix B A) (num m) (num d) e (rationalBasisImages B σ e) =
      (A.map σ).submatrix iCast iCast := by
    ext i j
    let I := iCast i
    let J := iCast j
    have iEq : I.val = i.val := rfl
    have jEq : J.val = j.val := rfl
    change readBasisVector φ (cell (rationalBasisMatrix B A) (num i.val) (num j.val)) (num d) e
          (rationalBasisImages B σ e) = σ (A I J)
    rw [← iEq, ← jEq, read_basis_vector_of_value_eq φ (num d) e _ (StandardArithmetic.eval_eq e
      (rational_basis_matrix_at B A I J)), read_rational_basis_vector]
  rw [matrix_eq, Matrix.det_submatrix_equiv_self]
  exact (RingHom.map_det σ.toRingHom A).symm

private def detFactor : PTm 2 := entry (var 1) (var 0)

private noncomputable def determinantList {m : Fin t → ℕ} (B : Module.Basis (Fin d) ℚ E)
    (A : (i : Fin t) → Matrix (Fin (m i)) (Fin (m i)) E) : PTm k :=
  vectorCode fun i => rationalBasisDeterminant B (A i)

/-- Compute the product of local matrix determinants in the common source field. -/
noncomputable def rationalDeterminantProduct {m : Fin t → ℕ} (B : Module.Basis (Fin d) ℚ E)
    (A : (i : Fin t) → Matrix (Fin (m i)) (Fin (m i)) E) : PTm k :=
  basisProductFold detFactor (rationalBasisTable B) (num d) (rationalBasisVector B 1) (num t) (determinantList B A)

/-- The computed product uses exactly the independently supplied source
matrix at each place, with no change to its determinant normalization. -/
theorem read_rational_determinant_product {m : Fin t → ℕ} (φ : ℂ →+* K) (B : Module.Basis (Fin d) ℚ E)
    (σ : E →ₐ[ℚ] K) (e : Fin k → ℕ)
    (A : (i : Fin t) → Matrix (Fin (m i)) (Fin (m i)) E) :
    readBasisVector φ (rationalDeterminantProduct B A) (num d) e (rationalBasisImages B σ e) =
      ∏ i : Fin t, σ (A i).det := by
  unfold rationalDeterminantProduct
  have hU : readBasisVector φ (rationalBasisVector B 1) (num d) e (rationalBasisImages B σ e) = 1 := by
    rw [read_rational_basis_vector, map_one]
  rw [basis_product_fold_reads_prod φ _ _ _ _ _ _ e _ (rational_basis_embedding_law φ B σ e) hU,
    eval_numeral, ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  have atTerm : ([] : List (Fm PTm k)) ⊢[PRAAx] inst2 detFactor (num i.val) (determinantList B A) ≐
      rationalBasisDeterminant B (A i) := by
    unfold determinantList
    simpa only [detFactor, inst2, subst_entry, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero] using
      vector_entry (fun i => rationalBasisDeterminant B (A i)) i
  rw [read_basis_vector_of_value_eq φ _ e _ (StandardArithmetic.eval_eq e atTerm), read_rational_basis_determinant]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRationalAlgebraDeterminant
