import Mathlib.RingTheory.Localization.Integer

/-!
# Finite localized coefficient families
-/

noncomputable section

namespace New

set_option autoImplicit false
set_option maxHeartbeats 520000

/-- One denominator from the localization monoid clears all of the
entries of a finite family. -/
structure LocalizedFamilyPacket {R S I : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) (a : I → S) where
  denominator : M
  numerator : I → R
  clears (i : I) :
    algebraMap R S (numerator i) = algebraMap R S (denominator : R) * a i

namespace LocalizedFamilyPacket

variable {R S I A : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {M : Submonoid R} [IsLocalization M S] [CommRing A] {a : I → S}

/-- Obtain the finite family with the actual common denominator in
the original localization monoid. -/
def ofFamily [Finite I] (a : I → S) : LocalizedFamilyPacket M a := by
  classical
  let h := IsLocalization.exist_integer_multiples_of_finite M a
  let d := h.choose
  have hnum (i : I) :
      ∃ x : R, algebraMap R S x = algebraMap R S (d : R) * a i := by
    have hi := h.choose_spec i
    change ∃ x : R, algebraMap R S x = ((d : R) • a i) at hi
    simpa only [Algebra.smul_def] using hi
  exact ⟨d, fun i ↦ (hnum i).choose, fun i ↦ (hnum i).choose_spec⟩

/-- In every evaluation ring the original entry is the unique
solution of multiplication by the mapped denominator. -/
theorem evaluated_eq_iff (packet : LocalizedFamilyPacket M a) (f : S →+* A) (i : I) (z : A) :
    f (algebraMap R S (packet.denominator : R)) * z =
      f (algebraMap R S (packet.numerator i)) ↔ z = f (a i) := by
  have unit := (IsLocalization.map_units S packet.denominator).map f
  rw [packet.clears, map_mul]
  exact unit.mul_right_inj

end LocalizedFamilyPacket

end New

end
