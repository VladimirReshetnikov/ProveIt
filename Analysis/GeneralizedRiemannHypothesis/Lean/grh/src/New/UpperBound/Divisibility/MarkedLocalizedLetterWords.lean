import New.UpperBound.Divisibility.EdgeRawResidueWords
import New.UpperBound.Divisibility.LocalizedFrobeniusPacket
import New.UpperBound.Divisibility.LocalizedFamilyGlobalMonic
import New.UpperBound.Divisibility.MarkedSourceValuationMap

/-!
# Global coordinate words for the exact marked Frobenius letters
-/

noncomputable section

namespace New.FrobeniusCycle

open Data IntermediateField Matrix Module NumberField Padic
open scoped Polynomial

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {l : FinPlace D.E} {N k n : ℕ}

/-- Each addressed entry of an original letter recovers the same
marked local representative from its integral numerator and unit
denominator. The shared basis-image word uses the actual selected
Frobenius embedding and applies to both edge ends. -/
theorem exists_marked_localized_letter_words
    (T : FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing)
    (s : ZMod N) (g : GL (Fin k) (l.valuationSubringAtPrime D.E))
    (η : D.Φ) (hη : inducedPlace η = l ∨ inducedPlace η = star l)
    (hEmbedding : T.embedding s = letterEmbedding η hη)
    (τ : D.Φ) (σ : D.E →+* PadicAlgCl p)
    (hσ : ∀ x : D.E, (σ x : ℂ_[p]) = ιₚ ((Φ τ) x))
    (b : Basis (Fin n) ℤ (𝓞 D.E)) {F : ℤ_[p][X]}
    (basis : IsAdjoinRootMonic (integralClosure ℤ_[p] (adjoin ℚ_[p] (Set.range σ))) F)
    (h : ℕ) (hh : 0 < h) :
    let q := p^h
    let L := adjoin ℚ_[p] (Set.range σ)
    let Q := Ideal.Quotient.mk (padicResidueIdeal L h)
    ∃ (G : Matrix (Fin k) (Fin k) (integralClosure ℤ_[p] L)) (B den : ℕ)
      (num : Matrix (Fin k) (Fin k) ℕ),
      let read (W : ℕ) := ∑ j : Fin n,
        padicResidueQuotientScalar L h (((W / q^j.val) % q : ℕ) : ZMod q) *
          readPadicMonicWordRow L basis h B (F.natDegree*j.val)
      B < q^(n*F.natDegree) ∧ den < q^n ∧ IsUnit (read den) ∧
        ∀ i j, num i j < q^n ∧
          padicIntegralClosureMap L (G i j) = ιₚ (T.letterMatrix s g i j : ℂ) ∧
          read den * Q (G i j) = read (num i j) := by
  dsimp only
  let L := adjoin ℚ_[p] (Set.range σ)
  let V := l.valuationSubringAtPrime D.E
  let a := T.localLetterEntries l s g
  let packet := T.localizedLetterPacket l s g
  let lift := D.markedSourceValuationMap τ σ hσ (embeddingToward l η) l (placeOfEmb_embeddingToward hη)
  let A : Matrix (Fin k) (Fin k) (integralClosure ℤ_[p] L) := fun i j ↦ lift.val (a (i,j))
  obtain ⟨hB, hDen, hUnit, hNum⟩ := packet.global_monic_words_read b L basis lift.val h hh
  refine ⟨A, padicMonicRawWord L basis h (fun j ↦ lift.val (algebraMap (𝓞 D.E) V (b j))),
    sourceIntegralWord b (p^h) (packet.denominator : 𝓞 D.E),
    fun i j ↦ sourceIntegralWord b (p^h) (packet.numerator (i,j)), hB, hDen, hUnit, ?_⟩
  intro i j
  refine ⟨(hNum (i,j)).1, ?_, (hNum (i,j)).2⟩
  rw [show A i j = lift.val (a (i,j)) from rfl, lift.prop, T.letterMatrix_apply_eq_embedding,
    hEmbedding, coe_letterEmbedding]
  rfl

end New.FrobeniusCycle

end
