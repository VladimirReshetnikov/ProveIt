import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalThetaCoordinateSum
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteRationalAlgebra

/-!
# A common rational-coordinate realization of the finite lift operator

Compile the specified chain weights, projection weights and generator
responses in one chosen rational basis. The same code reads the original
finite sums after every specified embedding of that field.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaRationalCoordinate

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFiniteAlgebraEmbedding (readBasisVector)
open TerminalFiniteAlgebraProducts (read_basis_vector_of_value_eq)
open TerminalFiniteRationalAlgebra (rationalBasisImages rationalBasisTable rationalBasisVector
  rational_basis_embedding_law read_rational_basis_vector)
open TerminalSignedTableReading (vectorCode vector_entry)
open TerminalThetaCoordinateSum (thetaCoordinate read_theta_coordinate)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k d g x : ℕ} {E K : Type*} [CommRing E] [Algebra ℚ E] [Field K] [CharZero K]

private noncomputable def fieldList {s : ℕ} (B : Module.Basis (Fin d) ℚ E) (F : Fin s → E) : PTm k :=
  vectorCode fun i => rationalBasisVector B (F i)

private noncomputable def fieldTable (B : Module.Basis (Fin d) ℚ E) (P : Fin g → Fin x → E) : PTm k :=
  vectorCode fun i => fieldList B (P i)

/-- The rational-basis realization of the source finite lift coordinate. -/
noncomputable def rationalThetaCoordinate (B : Module.Basis (Fin d) ℚ E)
    (C : Fin g → E) (Ψ : Fin x → E) (P : Fin g → Fin x → E) : PTm k :=
  thetaCoordinate (rationalBasisTable B) (num d) (num g) (num x)
    (fieldList B C) (fieldList B Ψ) (fieldTable B P)

private theorem field_list_entry {s : ℕ} (B : Module.Basis (Fin d) ℚ E) (F : Fin s → E) (j : Fin s) :
    ([] : List (Fm PTm k)) ⊢[PRAAx] entry (fieldList B F) (num j.val) ≐ rationalBasisVector B (F j) :=
  vector_entry _ j

private theorem field_table_entry (B : Module.Basis (Fin d) ℚ E) (P : Fin g → Fin x → E)
    (i : Fin g) (j : Fin x) :
    ([] : List (Fm PTm k)) ⊢[PRAAx] entry (entry (fieldTable B P) (num i.val)) (num j.val) ≐
      rationalBasisVector B (P i j) := by
  unfold fieldTable
  exact (entry_congr (vector_entry (fun t => fieldList B (P t)) i) (.eqRefl (num j.val))).eqTrans
    (field_list_entry B (P i) j)

private theorem read_field_code_eq (f : ℂ →+* K) (B : Module.Basis (Fin d) ℚ E)
    (σ : E →ₐ[ℚ] K) (e : Fin k → ℕ) (v : E) (A : PTm k)
    (code : ([] : List (Fm PTm k)) ⊢[PRAAx] A ≐ rationalBasisVector B v) :
    readBasisVector f A (num d) e (rationalBasisImages B σ e) = σ v :=
  (read_basis_vector_of_value_eq f (num d) e (rationalBasisImages B σ e)
    (StandardArithmetic.eval_eq e code)).trans (read_rational_basis_vector f B σ v e)

/-- The exact chosen rational coordinates read the original two weighted sums.
All source weights and responses in this statement are explicit inputs. -/
theorem read_rational_theta_coordinate (f : ℂ →+* K) (B : Module.Basis (Fin d) ℚ E)
    (σ : E →ₐ[ℚ] K) (e : Fin k → ℕ) (C : Fin g → E) (Ψ : Fin x → E) (P : Fin g → Fin x → E) :
    readBasisVector f (rationalThetaCoordinate B C Ψ P) (num d) e (rationalBasisImages B σ e) =
      ∑ t : Fin g, σ (C t) * ∑ j : Fin x, σ (Ψ j) * σ (P t j) := by
  unfold rationalThetaCoordinate
  rw [read_theta_coordinate f _ _ _ _ _ _ _ e _ (rational_basis_embedding_law f B σ e)]
  let gCast : Fin (termValue (num g : PTm k) e) ≃ Fin g := finCongr (eval_numeral _ _)
  let xCast : Fin (termValue (num x : PTm k) e) ≃ Fin x := finCongr (eval_numeral _ _)
  rw [← gCast.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro t _
  have ht : (gCast.symm t).val = t.val := rfl
  rw [ht, read_field_code_eq f B σ e (C t) _ (field_list_entry B C t)]
  congr 1
  rw [← xCast.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  have hj : (xCast.symm j).val = j.val := rfl
  rw [hj, read_field_code_eq f B σ e (Ψ j) _ (field_list_entry B Ψ j),
    read_field_code_eq f B σ e (P t j) _ (field_table_entry B P t j)]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaRationalCoordinate
