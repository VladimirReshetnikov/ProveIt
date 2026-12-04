import New.UpperBound.Divisibility.LocalizedFamilyPacket
import New.UpperBound.Divisibility.PadicResidueMonicWords

/-!
# Numerator and denominator words in the prescribed local basis
-/

noncomputable section

namespace New.LocalizedFamilyPacket

open Padic
open scoped Polynomial

set_option autoImplicit false
set_option maxHeartbeats 420000

variable {R V : Type*} [CommRing R] [CommRing V] [Algebra R V]
  {M : Submonoid R} [IsLocalization M V] {p m : ℕ} [Fact p.Prime]

/-- The finite localized family yields one bounded denominator word
and one bounded numerator word in the original power basis. Their
exact residue equation uses the original localized coefficient. -/
theorem monic_words_read
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) {F : ℤ_[p][X]}
    (basis : IsAdjoinRootMonic (integralClosure ℤ_[p] L) F)
    (a : Fin m → V) (packet : LocalizedFamilyPacket M a)
    (eval : V →+* integralClosure ℤ_[p] L) (h : ℕ) (hh : 0 < h) :
    let Q := Ideal.Quotient.mk (padicResidueIdeal L h)
    let den (_ : Fin 1) := eval (algebraMap R V (packet.denominator : R))
    let num (i : Fin m) := eval (algebraMap R V (packet.numerator i))
    let D := padicMonicRawWord L basis h den
    let A := padicMonicRawWord L basis h num
    let readDen := readPadicMonicWordRow L basis h D 0
    D < (p^h)^F.natDegree ∧ A < (p^h)^(m*F.natDegree) ∧ IsUnit readDen ∧
      ∀ i : Fin m, readDen * Q (eval (a i)) =
        readPadicMonicWordRow L basis h A (F.natDegree*i.val) := by
  dsimp only
  let Q := Ideal.Quotient.mk (padicResidueIdeal L h)
  let den (_ : Fin 1) := eval (algebraMap R V (packet.denominator : R))
  let num (i : Fin m) := eval (algebraMap R V (packet.numerator i))
  have dRead : readPadicMonicWordRow L basis h (padicMonicRawWord L basis h den) 0 = Q (den 0) := by
    simpa only [Fin.val_zero, Nat.mul_zero] using read_padic_monic_raw_word_row L basis h den 0
  have nRead (i : Fin m) :
      readPadicMonicWordRow L basis h (padicMonicRawWord L basis h num) (F.natDegree*i.val) =
        Q (num i) := read_padic_monic_raw_word_row L basis h num i
  refine ⟨?_, padic_monic_raw_word_lt _ basis h hh num, ?_, ?_⟩
  · simpa only [Nat.one_mul] using padic_monic_raw_word_lt L basis h hh den
  · rw [dRead]
    exact ((IsLocalization.map_units V packet.denominator).map eval).map Q
  · intro i
    rw [dRead, nRead]
    change Q (eval (algebraMap R V (packet.denominator : R))) * Q (eval (a i)) =
      Q (eval (algebraMap R V (packet.numerator i)))
    rw [packet.clears, map_mul, map_mul]

end New.LocalizedFamilyPacket

end
