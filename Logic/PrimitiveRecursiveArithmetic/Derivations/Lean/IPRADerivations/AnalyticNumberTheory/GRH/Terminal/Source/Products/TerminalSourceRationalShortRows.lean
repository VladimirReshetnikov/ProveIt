import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.RuntimeDeterminantPermutationReading
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteRationalAlgebra
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceFibreRowAction

/-!
# The short-basis row action with actual finite field coordinates

Compile the short-basis matrix entries and shared root-of-unity input in one
chosen rational field basis. The diagram's exact paired labels select the
sample entries. Any embedding of the common field reads the result as the
original within-fibre multiplication. Determinant twists and the lift into
the target volume coordinates come after this row action.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRationalShortRows

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open StandardGaussian (readGaussian_congr)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalDiagramRadix (diagramLabelCount)
open TerminalFiniteAlgebraEmbedding (readBasisVector)
open TerminalFiniteRationalAlgebra (rationalBasisTable rationalBasisVector rationalBasisImages
  rational_basis_embedding_law read_rational_basis_vector)
open TerminalSignedTableReading (vectorCode vector_entry)
open TerminalSourceDiagram (PrefixDiagram Assignment pairLabel labelTerm sourceDiagramCode source_pair_lt_cap)
open TerminalSourceFibreRowAction (sourceRowAction read_source_row_action)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {Row Colour : Type} {n m d : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}
variable {E : Type*} [CommRing E] [Algebra ℚ E]
variable {K : Type*} [Field K] [CharZero K]

/-- Each block contains the entries of the short basis at one source fibre. -/
noncomputable def shortBasisRows (A : PrefixDiagram Row Colour n m colour colourAt)
    (B : Module.Basis (Fin d) ℚ E)
    (Y : (j : Fin m) → Fin (A.dimensions j) → Fin (A.dimensions j) → E) : PTm 0 :=
  vectorCode fun j => vectorCode fun r => vectorCode fun a => rationalBasisVector B (Y j r a)

/-- The sample array in the same finite field, indexed by the identical paired labels. -/
noncomputable def shortUnitArray (A : PrefixDiagram Row Colour n m colour colourAt)
    (B : Module.Basis (Fin d) ℚ E) (ζ : E) (b z : ℕ) : PTm 0 :=
  vectorCode fun l : Fin (termValue (diagramLabelCount (sourceDiagramCode A)) Assignment) =>
    rationalBasisVector B ((ζ ^ z) ^ b ^ l.val)

private theorem short_basis_row_at (A : PrefixDiagram Row Colour n m colour colourAt)
    (B : Module.Basis (Fin d) ℚ E)
    (Y : (j : Fin m) → Fin (A.dimensions j) → Fin (A.dimensions j) → E)
    (j : Fin m) (r a : Fin (A.dimensions j)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] entry (entry (entry (shortBasisRows A B Y)
      (num j.val)) (num r.val)) (num a.val) ≐ rationalBasisVector B (Y j r a) := by
  have hj := vector_entry (Γ := []) (fun j => vectorCode fun r => vectorCode fun a => rationalBasisVector (k := 0) B (Y j r a)) j
  have hr := vector_entry (Γ := []) (fun r => vectorCode fun a => rationalBasisVector (k := 0) B (Y j r a)) r
  have ha := vector_entry (Γ := []) (fun a => rationalBasisVector (k := 0) B (Y j r a)) a
  unfold shortBasisRows
  exact (entry_congr ((entry_congr hj (.eqRefl (num r.val))).eqTrans hr) (.eqRefl (num a.val))).eqTrans ha

omit [CharZero K] in
private theorem read_basis_vector_eq {A B D : PTm 0} (φ : ℂ →+* K)
    (basis : Fin (termValue D Assignment) → K) (h : ([] : List (Fm PTm 0)) ⊢[PRAAx] A ≐ B) :
    readBasisVector φ A D Assignment basis = readBasisVector φ B D Assignment basis := by
  unfold readBasisVector
  apply Finset.sum_congr rfl
  intro i _
  rw [readGaussian_congr Assignment (entry_congr h (.eqRefl (num i.val)))]

/-- Interpret a variable read through the exact shared table at its paired
label. Numeralizing the label preserves the entry code in the standard model. -/
private theorem read_short_unit_at (φ : ℂ →+* K)
    (A : PrefixDiagram Row Colour n m colour colourAt) (B : Module.Basis (Fin d) ℚ E)
    (σ : E →ₐ[ℚ] K) (ζ : E) (b z : ℕ) (j : Fin m) (a c : Fin (A.dimensions j)) :
    let row := (A.enumeration (A.fibre j a).val).val
    readBasisVector φ (entry (shortUnitArray A B ζ b z) (labelTerm row c.val)) (num d) Assignment
      (rationalBasisImages B σ Assignment) = σ ((ζ ^ z) ^ b ^ pairLabel row c.val) := by
  intro row
  let l : Fin (termValue (diagramLabelCount (sourceDiagramCode A)) Assignment) :=
    ⟨pairLabel row c.val, source_pair_lt_cap A j a c⟩
  have atNum : ([] : List (Fm PTm 0)) ⊢[PRAAx] entry (shortUnitArray A B ζ b z) (num l.val) ≐
      rationalBasisVector B ((ζ ^ z) ^ b ^ l.val) :=
    vector_entry (fun t => rationalBasisVector (k := 0) B ((ζ ^ z) ^ b ^ t.val)) l
  have h : readBasisVector φ (entry (shortUnitArray A B ζ b z) (labelTerm row c.val)) (num d) Assignment
        (rationalBasisImages B σ Assignment) =
      readBasisVector φ (entry (shortUnitArray A B ζ b z) (num l.val)) (num d) Assignment
        (rationalBasisImages B σ Assignment) := by
    unfold readBasisVector
    apply Finset.sum_congr rfl
    intro i _
    have value : termValue (labelTerm row c.val) Assignment = termValue (num l.val) Assignment :=
      (eval_numeral _ _).symm
    have code : termValue (entry (entry (shortUnitArray A B ζ b z) (labelTerm row c.val)) (num i.val)) Assignment =
        termValue (entry (entry (shortUnitArray A B ζ b z) (num l.val)) (num i.val)) Assignment := by
      simp only [RuntimeDeterminantPermutationReading.eval_entry, value]
    rw [StandardGaussianFiniteFolds.read_eq_of_value_eq Assignment code]
  rw [h, read_basis_vector_eq φ _ atNum, read_rational_basis_vector]

/-- On the original source input, the coded finite-field row action evaluates
exactly the product array before the determinant exponent factors. -/
theorem read_rational_source_short_row (φ : ℂ →+* K)
    (A : PrefixDiagram Row Colour n m colour colourAt) (B : Module.Basis (Fin d) ℚ E)
    (σ : E →ₐ[ℚ] K)
    (Y : (j : Fin m) → Fin (A.dimensions j) → Fin (A.dimensions j) → E)
    (ζ : E) (b z : ℕ) (j : Fin m) (r c : Fin (A.dimensions j)) :
    readBasisVector φ
      (sourceRowAction A (rationalBasisTable B) (num d) (shortBasisRows A B Y) (shortUnitArray A B ζ b z) j r c)
      (num d) Assignment (rationalBasisImages B σ Assignment) =
        ∑ a : Fin (A.dimensions j),
          σ (Y j r a) * (σ ζ ^ z) ^ b ^ pairLabel (A.enumeration (A.fibre j a).val).val c.val := by
  rw [read_source_row_action φ _ _ _ _ _ _ _ _ _ (rational_basis_embedding_law φ B σ Assignment)]
  apply Finset.sum_congr rfl
  intro a _
  rw [read_basis_vector_eq φ _ (short_basis_row_at A B Y j r a), read_rational_basis_vector,
    read_short_unit_at φ A B σ ζ b z j a c]
  simp only [map_pow]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRationalShortRows
