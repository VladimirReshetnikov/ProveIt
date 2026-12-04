import New.UpperBound.Divisibility.LocalizedFamilyPacket
import Lib.ClassField.Places.ValuationSubrings
import New.UpperBound.ElementaryDivisors.TwistingData

/-!
# The original local numerators of a Frobenius letter
-/

noncomputable section

namespace New.FrobeniusCycle

open NumberField Matrix

set_option autoImplicit false
set_option maxHeartbeats 460000

variable {E R : Type} [Field E] [NumberField E] [CommRing R]
  {N k : ℕ} (l : FinPlace E)

/-- The entries to which the source Frobenius embedding is applied,
including the inverse-transposed entry at each odd letter. -/
def localLetterEntries
    (T : FrobeniusCycle N (l.valuationSubringAtPrime E) R)
    (s : ZMod N) (g : GL (Fin k) (l.valuationSubringAtPrime E)) :
    Fin k × Fin k → l.valuationSubringAtPrime E :=
  fun (i,j) ↦ if T.isEven s then g.val i j else g⁻¹.val j i

/-- A common integral denominator for the literal Frobenius letter
uses the source prime at which its matrix entries are integral. -/
def localizedLetterPacket
    (T : FrobeniusCycle N (l.valuationSubringAtPrime E) R)
    (s : ZMod N) (g : GL (Fin k) (l.valuationSubringAtPrime E)) :
    LocalizedFamilyPacket l.asIdeal.primeCompl (T.localLetterEntries l s g) :=
  LocalizedFamilyPacket.ofFamily _

/-- Evaluating the original letter is exactly solving the bounded
numerator equation after mapping its unit denominator. -/
theorem localized_letter_evaluated_eq_iff
    (T : FrobeniusCycle N (l.valuationSubringAtPrime E) R)
    (s : ZMod N) (g : GL (Fin k) (l.valuationSubringAtPrime E))
    (i j : Fin k) (z : R) :
    let V := l.valuationSubringAtPrime E
    let packet := T.localizedLetterPacket l s g
    T.embedding s (algebraMap (𝓞 E) V (packet.denominator : 𝓞 E)) * z =
      T.embedding s (algebraMap (𝓞 E) V (packet.numerator (i,j))) ↔ z = T.letterMatrix s g i j := by
  dsimp only
  have read : T.letterMatrix s g i j = T.embedding s (T.localLetterEntries l s g (i,j)) := by
    change ((if T.isEven s then g.val else g⁻¹.valᵀ).map (T.embedding s)) i j = _
    unfold localLetterEntries
    cases T.isEven s <;> rfl
  rw [read]
  exact (T.localizedLetterPacket l s g).evaluated_eq_iff (T.embedding s) (i,j) z

end New.FrobeniusCycle

end
