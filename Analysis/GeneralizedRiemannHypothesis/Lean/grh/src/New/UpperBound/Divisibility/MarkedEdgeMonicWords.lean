import New.UpperBound.Divisibility.MarkedSourceIntegralMap
import New.UpperBound.Divisibility.PadicResidueMonicWords
import New.UpperBound.Divisibility.EdgeRawIntegralContraction

/-!
# Raw marked edge coefficients in the prescribed power basis

Build each integral input by applying the marked coefficient ring
map to the actual Frobenius letter or Schur transition. The same
construction evaluates the original colength matrix.
-/

noncomputable section

namespace New

open Padic NumberField Module IntermediateField
open scoped BigOperators Polynomial

set_option autoImplicit false
set_option maxHeartbeats 630000

variable {p : ℕ} [Fact p.Prime]

namespace Data

variable {P : Parameters} {D : Data P} [PadicPlace p]
  {N k r m : ℕ} {W X H : Type} [CommRing W] [IsLocalRing W] [Fintype H] [DecidableEq H]

/-- The literal raw source input belongs to the coefficient subring,
including the inverse-transposed entries at odd letters. -/
theorem edgeRawInput_mem_integralSourceCoefficients
    (T : FrobeniusCycle N W embValRing)
    (𝓔 : EdgeCoordinates W embValRing k r X H)
    (hLetter : ∀ s x, T.embedding s x ∈ D.integralSourceCoefficients (p := p))
    (hTransition : ∀ e i j, 𝓔.transition e i j ∈ D.integralSourceCoefficients (p := p))
    (u : RawEdgeInput X (ParahoricCosets W k r) H N k) :
    T.edgeRawInput 𝓔 u ∈ D.integralSourceCoefficients (p := p) := by
  rcases u with ⟨⟨e,s⟩,i,j⟩ | ⟨⟨b,s⟩,i,j⟩ | ⟨e,i,j⟩
  · change T.letterMatrix s (𝓔.originBasisChange e) i j ∈ _
    rw [T.letterMatrix_apply_eq_embedding]
    exact hLetter _ _
  · change T.letterMatrix s (𝓔.terminusBasisChange b) i j ∈ _
    rw [T.letterMatrix_apply_eq_embedding]
    exact hLetter _ _
  · exact hTransition _ _ _

/-- The integral raw inputs are the images of the actual edge
coefficients in the fixed marked local field. -/
def markedEdgeRawIntegrals (τ : D.Φ) (σ : D.E →+* PadicAlgCl p)
    (hσ : ∀ x : D.E, (σ x : ℂ_[p]) = ιₚ ((Φ τ) x))
    (T : FrobeniusCycle N W embValRing)
    (𝓔 : EdgeCoordinates W embValRing k r X H)
    (hLetter : ∀ s x, T.embedding s x ∈ D.integralSourceCoefficients (p := p))
    (hTransition : ∀ e i j, 𝓔.transition e i j ∈ D.integralSourceCoefficients (p := p))
    (u : RawEdgeInput X (ParahoricCosets W k r) H N k) :
    integralClosure ℤ_[p] (adjoin ℚ_[p] (Set.range σ)) :=
  (D.markedSourceIntegralMap τ σ hσ).val
    ⟨T.edgeRawInput 𝓔 u, edgeRawInput_mem_integralSourceCoefficients T 𝓔 hLetter hTransition u⟩

theorem markedEdgeRawIntegrals_apply (τ : D.Φ) (σ : D.E →+* PadicAlgCl p)
    (hσ : ∀ x : D.E, (σ x : ℂ_[p]) = ιₚ ((Φ τ) x))
    (T : FrobeniusCycle N W embValRing)
    (𝓔 : EdgeCoordinates W embValRing k r X H)
    (hLetter : ∀ s x, T.embedding s x ∈ D.integralSourceCoefficients (p := p))
    (hTransition : ∀ e i j, 𝓔.transition e i j ∈ D.integralSourceCoefficients (p := p))
    (u : RawEdgeInput X (ParahoricCosets W k r) H N k) :
    padicIntegralClosureMap (adjoin ℚ_[p] (Set.range σ))
      (markedEdgeRawIntegrals τ σ hσ T 𝓔 hLetter hTransition u) = ιₚ (T.edgeRawInput 𝓔 u : ℂ) :=
  (D.markedSourceIntegralMap τ σ hσ).prop _

/-- Pack the literal raw inputs in the original ordinal order and
read them back in the same marked power basis. -/
theorem marked_edge_raw_monic_word_reads (τ : D.Φ) (σ : D.E →+* PadicAlgCl p)
    (hσ : ∀ x : D.E, (σ x : ℂ_[p]) = ιₚ ((Φ τ) x)) {F : ℤ_[p][X]}
    (basis : IsAdjoinRootMonic (integralClosure ℤ_[p] (adjoin ℚ_[p] (Set.range σ))) F)
    (T : FrobeniusCycle N W embValRing)
    (𝓔 : EdgeCoordinates W embValRing k r X H)
    (hLetter : ∀ s x, T.embedding s x ∈ D.integralSourceCoefficients (p := p))
    (hTransition : ∀ e i j, 𝓔.transition e i j ∈ D.integralSourceCoefficients (p := p))
    (ordinal : RawEdgeInput X (ParahoricCosets W k r) H N k ≃ Fin m)
    (h : ℕ) (hh : 0 < h) :
    let L := adjoin ℚ_[p] (Set.range σ)
    let a := markedEdgeRawIntegrals τ σ hσ T 𝓔 hLetter hTransition
    let word := padicMonicRawWord L basis h (a ∘ ordinal.symm)
    word < (p^h)^(m*F.natDegree) ∧ ∀ u,
      readPadicMonicWordRow L basis h word (F.natDegree*(ordinal u).val) =
        Ideal.Quotient.mk (padicResidueIdeal L h) (a u) := by
  dsimp only
  constructor
  · exact padic_monic_raw_word_lt _ basis h hh _
  · intro u
    simpa only [Function.comp_apply, ordinal.symm_apply_apply] using
      read_padic_monic_raw_word_row _ basis h
        (markedEdgeRawIntegrals τ σ hσ T 𝓔 hLetter hTransition ∘ ordinal.symm) (ordinal u)

open ComplexConjugate in
/-- The original even and odd embeddings used to form the edge
letters take their values in the marked source coefficient ring. -/
theorem original_frobenius_letter_mem_integralSourceCoefficients
    (V : ValuationSubring D.E) (T : FrobeniusCycle N V embValRing)
    (t : ZMod N → D.Φ)
    (hι : ∀ (s : ZMod N) (x : V),
      (T.embedding s x : ℂ) = (if T.isEven s then Φ (t s) else (Φ (t s)).comp conj) x)
    (s : ZMod N) (x : V) :
    T.embedding s x ∈ D.integralSourceCoefficients (p := p) := by
  let f := if T.isEven s then Φ (t s) else (Φ (t s)).comp conj
  change (T.embedding s x : ℂ) ∈ IntermediateField.normalClosure ℚ D.E ℂ
  rw [hι]
  exact (RingHom.equivRatAlgHom D.E ℂ f).fieldRange_le_normalClosure ⟨x, rfl⟩

open ComplexConjugate Matrix in
/-- The actual rational Schur entries outside the Frobenius orbit
belong to the same coefficient ring. -/
theorem original_schur_transition_mem_integralSourceCoefficients
    {Q : D.Φ → Prop} [DecidablePred Q]
    (z : Matrix (D.X 0) (D.X 0) D.E)
    (G : GL (WeylIndex (D.X 0) (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)) embValRing)
    (hG : schur (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)
      (fun τ ↦ z.map ((Φ τ.val).comp conj)) = G.val.map embValRing.subtype)
    (i j : WeylIndex (D.X 0) (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)) :
    G.val i j ∈ D.integralSourceCoefficients (p := p) := by
  change (G.val i j : ℂ) ∈ IntermediateField.normalClosure ℚ D.E ℂ
  have mem := schur_entries_mem_normalClosure
    (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)
    (fun τ ↦ (Φ τ.val).comp conj) (fun _ ↦ z) i j
  rw [hG] at mem
  exact mem

end Data

end New

end
