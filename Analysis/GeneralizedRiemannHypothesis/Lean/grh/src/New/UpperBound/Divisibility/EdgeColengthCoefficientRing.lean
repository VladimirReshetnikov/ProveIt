import New.UpperBound.Divisibility.EdgeColengthSelectedMinor
import New.UpperBound.Divisibility.MarkOperator
import New.UpperBound.Divisibility.HeckeCharacterPowerBounds

/-!
# Coefficient rings for the exact edge matrix

The entries use the letter embeddings, the off-orbit transitions, and
integer prime powers. A coefficient field containing these inputs
contains the actual edge matrix and its selected minors.
-/

namespace New

open Matrix Finset NumberField

section Edge

variable {N k r : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
  {X I H : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype H] [DecidableEq H] [Fintype (ParahoricCosets W k r)]

private theorem FrobeniusCycle.letterRep_mem_coeffRing (T : FrobeniusCycle N W O)
    (S : Subring O) (hEmb : ∀ s w, T.embedding s w ∈ S) (n : ℕ) (g : GL (Fin k) W)
    (i j : Exponents N k n) : T.letterRep n g i j ∈ S := by
  let a (s : ZMod N) : Matrix (Fin k) (Fin k) S :=
    fun b c ↦ ⟨T.letterMatrix s g b c, hEmb s _⟩
  have ha (s : ZMod N) : (a s).map S.subtype = T.letterMatrix s g := rfl
  have hs :
      (fun s : ZMod N ↦ symPowMatrix n (T.letterMatrix s g)) =
        (fun s : ZMod N ↦ (symPowMatrix n (a s)).map S.subtype) := by
    funext s
    rw [← ha s, symPowMatrix_map]
  change kroneckerPi (fun s : ZMod N ↦ symPowMatrix n (T.letterMatrix s g)) i j ∈ S
  rw [hs, kroneckerPi_map]
  exact (kroneckerPi (fun s : ZMod N ↦ symPowMatrix n (a s)) i j).2

/-- The original edge coefficients stay in any coefficient ring
containing the literal letter maps and transition entries. -/
theorem FrobeniusCycle.edgeHeckeMatrix_mem_coeffRing (T : FrobeniusCycle N W O)
    (S : Subring O) (hEmb : ∀ s w, T.embedding s w ∈ S) (n : ℕ)
    (J : I ≃ Exponents N k n × H) (𝓔 : EdgeCoordinates W O k r X H)
    (hTrans : ∀ e i j, 𝓔.transition e i j ∈ S) (x y : X × I) :
    T.edgeHeckeMatrix n J 𝓔 x y ∈ S := by
  classical
  have hDepth (i j : Exponents N k n) : T.depthPower k n r i j ∈ S := by
    by_cases h : i = j
    · subst j
      simpa only [FrobeniusCycle.depthPower, Matrix.diagonal_apply_eq] using
        S.pow_mem (natCast_mem S T.p) (T.depth k n r i)
    · simpa only [FrobeniusCycle.depthPower, Matrix.diagonal_apply_ne _ h] using S.zero_mem
  have hMul {A B : Matrix (Exponents N k n) (Exponents N k n) O}
      (hA : ∀ i j, A i j ∈ S) (hB : ∀ i j, B i j ∈ S) (i j : Exponents N k n) :
      (A * B) i j ∈ S := by
    rw [Matrix.mul_apply]
    exact S.sum_mem fun b _ ↦ S.mul_mem (hA i b) (hB b j)
  obtain ⟨x,i⟩ := x
  obtain ⟨y,j⟩ := y
  rw [T.edgeHeckeMatrix_apply]
  refine S.sum_mem fun b _ ↦ ?_
  split_ifs
  · exact S.mul_mem (hTrans (x,b) (J i).2 (J j).2)
      (hMul (hMul (T.letterRep_mem_coeffRing S hEmb _ _) hDepth)
        (T.letterRep_mem_coeffRing S hEmb _ _) _ _)
  · exact S.zero_mem

end Edge

section SourceField

private theorem embedding_apply_mem_normalClosure {E : Type} [Field E] [NumberField E]
    (σ : E →+* ℂ) (x : E) : σ x ∈ IntermediateField.normalClosure ℚ E ℂ :=
  (RingHom.equivRatAlgHom E ℂ σ).fieldRange_le_normalClosure ⟨x, rfl⟩

/-- Evaluating the original rational Schur input through the source
embeddings keeps every transition coefficient in the embedding field. -/
theorem schur_entries_mem_normalClosure {E Φ I : Type} [Field E] [NumberField E]
    [Fintype Φ] [DecidableEq Φ] [Fintype I] [DecidableEq I] (κ : Φ → ℕ → ℕ)
    (σ : Φ → E →+* ℂ) (z : Φ → Matrix I I E) (i j : WeylIndex I κ) :
    schur κ (fun τ ↦ (z τ).map (σ τ)) i j ∈ IntermediateField.normalClosure ℚ E ℂ := by
  classical
  let L := IntermediateField.normalClosure ℚ E ℂ
  let Z (τ : Φ) : Matrix I I L := fun b c ↦
    ⟨σ τ (z τ b c), embedding_apply_mem_normalClosure (σ τ) _⟩
  have hZ : (fun τ ↦ (z τ).map (σ τ)) = fun τ ↦ (Z τ).map L.val.toRingHom := rfl
  rw [hZ, schur_map .refl]
  exact (schur κ Z i j).2

end SourceField

namespace Data

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {l : FinPlace D.E}

/-- The literal Frobenius letter is a value of one of the source
embeddings, so it lies in their common finite field. -/
theorem coe_letterEmbedding_mem_sourceEmbeddingField (σ : D.Φ)
    (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l) (w : l.valuationSubringAtPrime D.E) :
    (letterEmbedding σ hσ w : ℂ) ∈ IntermediateField.normalClosure ℚ D.E ℂ := by
  rw [coe_letterEmbedding]
  exact embedding_apply_mem_normalClosure (embeddingToward l σ) w

open ComplexConjugate in
/-- The literal letters and the rational Schur transitions of the
source proof place every entry of the edge matrix in its original
embedding field. -/
theorem edgeHeckeMatrix_mem_sourceEmbeddingField {N k r n : ℕ} [NeZero N]
    {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    {Q : D.Φ → Prop} [DecidablePred Q]
    [Fintype (ParahoricCosets (l.valuationSubringAtPrime D.E) k r)]
    (T : FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing)
    (t : ZMod N → D.Φ) (ht : ∀ i, inducedPlace (t i) = l ∨ inducedPlace (t i) = star l)
    (hLetters : ∀ i, T.embedding i = letterEmbedding (t i) (ht i))
    (J : I ≃ Exponents N k n × WeylIndex (D.X 0) (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ))
    (𝓔 : EdgeCoordinates (l.valuationSubringAtPrime D.E) embValRing k r X
      (WeylIndex (D.X 0) (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)))
    (hTransitions : ∀ e, ∃ z : Matrix (D.X 0) (D.X 0) D.E,
      schur (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)
        (fun τ ↦ z.map ((Φ τ.val).comp conj)) =
        (𝓔.transition e).val.map embValRing.subtype) (x y : X × I) :
    (T.edgeHeckeMatrix n J 𝓔 x y : ℂ) ∈ IntermediateField.normalClosure ℚ D.E ℂ := by
  let L := IntermediateField.normalClosure ℚ D.E ℂ
  let S := L.toSubfield.toSubring.comap embValRing.subtype
  have hEmb (i : ZMod N) (w : l.valuationSubringAtPrime D.E) : T.embedding i w ∈ S := by
    change (T.embedding i w : ℂ) ∈ L
    rw [hLetters i]
    exact coe_letterEmbedding_mem_sourceEmbeddingField (t i) (ht i) w
  have hTrans (e : X × ParahoricCosets (l.valuationSubringAtPrime D.E) k r) (i j : _) :
      𝓔.transition e i j ∈ S := by
    obtain ⟨z, hz⟩ := hTransitions e
    have h := schur_entries_mem_normalClosure
      (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)
      (fun τ ↦ (Φ τ.val).comp conj) (fun _ ↦ z) i j
    rw [hz] at h
    exact h
  exact T.edgeHeckeMatrix_mem_coeffRing S hEmb n J 𝓔 hTrans x y

end Data
end New
