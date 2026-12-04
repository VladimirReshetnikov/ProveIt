import New.UpperBound.Divisibility.IntegralCoefficientWord
import New.UpperBound.Divisibility.LocalizedFamilyPacket

/-!
# The global-coordinate words of a localized source packet
-/

noncomputable section

namespace New.LocalizedFamilyPacket

open Module

set_option autoImplicit false
set_option maxHeartbeats 410000

variable {R V A I : Type*} [CommRing R] [CommRing V] [CommRing A] [Algebra R V]
  {M : Submonoid R} [IsLocalization M V] {n q : ℕ} [NeZero q] {a : I → V}

/-- One bounded global word records the denominator and one records
each numerator. Their evaluations in any compatible residue ring
give the exact source quotient equation. -/
theorem global_words_read (packet : LocalizedFamilyPacket M a)
    (b : Basis (Fin n) ℤ R) (scalar : ZMod q →+* A) (f : V →+* A)
    (hq : 1 < q) :
    let den := sourceIntegralWord b q (packet.denominator : R)
    let num (i : I) := sourceIntegralWord b q (packet.numerator i)
    let eval (W : ℕ) := ∑ j : Fin n,
      scalar (((W / q^j.val) % q : ℕ) : ZMod q) * f (algebraMap R V (b j))
    den < q^n ∧ IsUnit (eval den) ∧
      ∀ i : I, num i < q^n ∧ eval den * f (a i) = eval (num i) := by
  dsimp only
  let g := f.comp (algebraMap R V)
  have read (x : R) :
      ∑ j : Fin n, scalar (((sourceIntegralWord b q x / q^j.val) % q : ℕ) : ZMod q) *
        f (algebraMap R V (b j)) = f (algebraMap R V x) :=
    source_integral_word_reads b scalar g x
  rw [read]
  refine ⟨source_integral_word_lt b hq _, (IsLocalization.map_units V packet.denominator).map f, ?_⟩
  intro i
  rw [read]
  exact ⟨source_integral_word_lt b hq _, (packet.evaluated_eq_iff f i _).2 rfl⟩

end New.LocalizedFamilyPacket

end
