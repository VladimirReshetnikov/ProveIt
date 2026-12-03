import New.UpperBound.Divisibility.EdgeRawInputOrdinals
import New.UpperBound.Divisibility.EdgeColengthQuotientReadback
import New.Derivatives.FormalGroup.FiniteJetValuationComparison

/-!
# The original raw edge inputs in one finite local residue basis

Use the coefficients of the actual even/odd substituted letter
matrices and the actual transition matrices before taking symmetric
powers or edge sums. Their native word uses one common local basis.
-/

noncomputable section

namespace New

open NumberField Module Padic Matrix

set_option autoImplicit false

namespace FrobeniusCycle

variable {N k r : ℕ} {W R : Type} [CommRing W] [IsLocalRing W] [CommRing R]
  {X H : Type} [Fintype H] [DecidableEq H]

/-- The scalar used in the raw letter matrix is the original matrix
entry at even parity and the inverse-transposed entry at odd parity. -/
theorem letterMatrix_apply_eq_embedding (T : FrobeniusCycle N W R) (s : ZMod N)
    (g : GL (Fin k) W) (i j : Fin k) :
    T.letterMatrix s g i j =
      T.embedding s (if T.isEven s then g.val i j else g⁻¹.val j i) := by
  change ((if T.isEven s then g.val else g⁻¹.valᵀ).map (T.embedding s)) i j = _
  cases T.isEven s <;> rfl

/-- The literal algebraic coefficient indexed by a raw edge input. -/
def edgeRawInput (T : FrobeniusCycle N W R) (𝓔 : EdgeCoordinates W R k r X H) :
    RawEdgeInput X (ParahoricCosets W k r) H N k → R
  | .inl ((e,s),i,j) => T.letterMatrix s (𝓔.originBasisChange e) i j
  | .inr (.inl ((b,s),i,j)) => T.letterMatrix s (𝓔.terminusBasisChange b) i j
  | .inr (.inr (e,i,j)) => 𝓔.transition e i j

end FrobeniusCycle

namespace Data

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {X H : Type} [Fintype H] [DecidableEq H] {N k r m : ℕ} {l : FinPlace D.E}

/-- The raw original letter and transition inputs have bounded residue
words in one local field. The row addressed by each actual finite
input reconstructs exactly its integral class in the quotient. -/
theorem exists_edge_raw_residue_words
    (T : FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing)
    (𝓔 : EdgeCoordinates (l.valuationSubringAtPrime D.E) embValRing k r X H)
    (hEmbedding : ∀ s w, (T.embedding s w : ℂ) ∈ IntermediateField.normalClosure ℚ D.E ℂ)
    (hTransition : ∀ e i j, (𝓔.transition e i j : ℂ) ∈ IntermediateField.normalClosure ℚ D.E ℂ)
    (ordinal : RawEdgeInput X (ParahoricCosets (l.valuationSubringAtPrime D.E) k r) H N k ≃ Fin m)
    (h : ℕ) (hh : 0 < h) :
    ∃ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : Module.Finite ℚ_[p] L),
      finrank ℚ_[p] L ≤ 2 * D.f ∧
      ∃ (a : Fin m → integralClosure ℤ_[p] L) (rawWord unitWord productWord : ℕ),
        rawWord < (p^h)^(m*(2*D.f)) ∧ unitWord < (p^h)^(2*D.f) ∧ productWord < (p^h)^((2*D.f)^3) ∧
        productWord = padicResidueTableWord L h ∧ readPadicResidueWordRow L h unitWord 0 = 1 ∧
        ∀ u, padicIntegralClosureMap L (a (ordinal u)) = ιₚ (T.edgeRawInput 𝓔 u : ℂ) ∧
          readPadicResidueWordRow L h rawWord (finrank ℚ_[p] L*(ordinal u).val) =
            Ideal.Quotient.mk (padicResidueIdeal L h) (a (ordinal u)) := by
  let U := RawEdgeInput X (ParahoricCosets (l.valuationSubringAtPrime D.E) k r) H N k
  let K := IntermediateField.normalClosure ℚ D.E ℂ
  have hMem (u : U) : (T.edgeRawInput 𝓔 u : ℂ) ∈ K := by
    rcases u with ⟨⟨e,s⟩,i,j⟩ | ⟨⟨b,s⟩,i,j⟩ | ⟨e,i,j⟩
    · change (T.letterMatrix s (𝓔.originBasisChange e) i j : ℂ) ∈ K
      rw [T.letterMatrix_apply_eq_embedding]
      exact hEmbedding _ _
    · change (T.letterMatrix s (𝓔.terminusBasisChange b) i j : ℂ) ∈ K
      rw [T.letterMatrix_apply_eq_embedding]
      exact hEmbedding _ _
    · exact hTransition e i j
  let x (i : Fin m) : K := ⟨(T.edgeRawInput 𝓔 (ordinal.symm i) : ℂ), hMem _⟩
  let f := ιₚ.comp (algebraMap K ℂ)
  have hNorm (i : Fin m) : ‖f (x i)‖ ≤ 1 := (T.edgeRawInput 𝓔 (ordinal.symm i)).prop
  obtain ⟨L, hFinite, hDegree, a, hRead⟩ := exists_integral_local_field_repr f x hNorm
  have hBound : finrank ℚ_[p] L ≤ 2 * D.f := hDegree.trans_eq D.chainHeckeEmbeddingField_finrank
  let unit (_ : Fin 1) : integralClosure ℤ_[p] L := 1
  refine ⟨L, hFinite, hBound, a, vacuumSampleResidueWord L h a, vacuumSampleResidueWord L h unit,
    padicResidueTableWord L h, vacuumSampleResidueWord_lt L h _ hh hBound a, ?_,
    padicResidueTableWord_lt L h _ hh hBound, rfl, ?_, ?_⟩
  · simpa only [one_mul] using vacuumSampleResidueWord_lt L h _ hh hBound unit
  · rw [← (Ideal.Quotient.mk (padicResidueIdeal L h)).map_one]
    exact readPadicResidueWordRow_eq L h _ _ _ (by
      simpa only [Fin.val_zero, Nat.mul_zero, Nat.add_zero] using vacuumSampleResidueWord_digit L h unit 0)
  · intro u
    refine ⟨?_, ?_⟩
    · rw [padicIntegralClosureMap_apply, hRead]
      change ιₚ (T.edgeRawInput 𝓔 (ordinal.symm (ordinal u)) : ℂ) = _
      rw [ordinal.symm_apply_apply]
    · exact readPadicResidueWordRow_eq L h _ _ _ (vacuumSampleResidueWord_digit L h a (ordinal u))

open ComplexConjugate in
/-- For the actual source embedding and rational Schur transition
data, the word can be packed in any specified native ordinal order.
Using `rawEdgeInputEquiv` produces the mixed-radix order consumed by
the coded edge contraction. -/
theorem exists_source_edge_raw_residue_words
    {Q : D.Φ → Prop} [DecidablePred Q]
    (T : FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing)
    (t : ZMod N → D.Φ) (ht : ∀ i, inducedPlace (t i) = l ∨ inducedPlace (t i) = star l)
    (hLetters : ∀ i, T.embedding i = letterEmbedding (t i) (ht i))
    (𝓔 : EdgeCoordinates (l.valuationSubringAtPrime D.E) embValRing k r X
      (WeylIndex (D.X 0) (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)))
    (hTransitions : ∀ e, ∃ z : Matrix (D.X 0) (D.X 0) D.E,
      schur (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)
        (fun τ ↦ z.map ((Φ τ.val).comp conj)) =
        (𝓔.transition e).val.map embValRing.subtype)
    (ordinal : RawEdgeInput X (ParahoricCosets (l.valuationSubringAtPrime D.E) k r)
      (WeylIndex (D.X 0) (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)) N k ≃ Fin m)
    (h : ℕ) (hh : 0 < h) :
    ∃ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : Module.Finite ℚ_[p] L),
      finrank ℚ_[p] L ≤ 2 * D.f ∧
      ∃ (a : Fin m → integralClosure ℤ_[p] L) (rawWord unitWord productWord : ℕ),
        rawWord < (p^h)^(m*(2*D.f)) ∧ unitWord < (p^h)^(2*D.f) ∧ productWord < (p^h)^((2*D.f)^3) ∧
        productWord = padicResidueTableWord L h ∧ readPadicResidueWordRow L h unitWord 0 = 1 ∧
        ∀ u, padicIntegralClosureMap L (a (ordinal u)) = ιₚ (T.edgeRawInput 𝓔 u : ℂ) ∧
          readPadicResidueWordRow L h rawWord (finrank ℚ_[p] L*(ordinal u).val) =
            Ideal.Quotient.mk (padicResidueIdeal L h) (a (ordinal u)) := by
  apply D.exists_edge_raw_residue_words T 𝓔 _ _ ordinal h hh
  · intro s w
    rw [hLetters s]
    exact coe_letterEmbedding_mem_sourceEmbeddingField (t s) (ht s) w
  · intro e i j
    obtain ⟨z, hz⟩ := hTransitions e
    have hz' := schur_entries_mem_normalClosure
      (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)
      (fun τ ↦ (Φ τ.val).comp conj) (fun _ ↦ z) i j
    rw [hz] at hz'
    exact hz'

end Data

end New

end
