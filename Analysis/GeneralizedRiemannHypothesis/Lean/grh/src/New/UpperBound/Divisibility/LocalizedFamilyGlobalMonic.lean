import New.UpperBound.Divisibility.LocalizedFamilyIntegralWords
import New.UpperBound.Divisibility.PadicResidueMonicWords

/-!
# Convert one global packet through the original local power basis
-/

noncomputable section

namespace New.LocalizedFamilyPacket

open Module Padic
open scoped Polynomial

set_option autoImplicit false
set_option maxHeartbeats 480000

variable {R V I : Type*} [CommRing R] [CommRing V] [Algebra R V]
  {M : Submonoid R} [IsLocalization M V] {p n : ℕ} [Fact p.Prime] {a : I → V}

/-- The original integral numerator and denominator words can be
read using one shared word for the images of the global basis in
the prescribed local monic basis. Its coordinate order is the one
used by the bounded localized evaluator. -/
theorem global_monic_words_read (packet : LocalizedFamilyPacket M a) (b : Basis (Fin n) ℤ R)
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) {F : ℤ_[p][X]}
    (basis : IsAdjoinRootMonic (integralClosure ℤ_[p] L) F)
    (eval : V →+* integralClosure ℤ_[p] L) (h : ℕ) (hh : 0 < h) :
    let q := p^h
    let Q := Ideal.Quotient.mk (padicResidueIdeal L h)
    let den := sourceIntegralWord b q (packet.denominator : R)
    let num (i : I) := sourceIntegralWord b q (packet.numerator i)
    let B := padicMonicRawWord L basis h (fun j ↦ eval (algebraMap R V (b j)))
    let read (W : ℕ) := ∑ j : Fin n,
      padicResidueQuotientScalar L h (((W / q^j.val) % q : ℕ) : ZMod q) *
        readPadicMonicWordRow L basis h B (F.natDegree*j.val)
    B < q^(n*F.natDegree) ∧ den < q^n ∧ IsUnit (read den) ∧
      ∀ i : I, num i < q^n ∧ read den * Q (eval (a i)) = read (num i) := by
  dsimp only
  have : NeZero (p^h) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hq : 1 < p^h := Nat.one_lt_pow hh.ne' (Fact.out : p.Prime).one_lt
  let Q : integralClosure ℤ_[p] L →+* PadicResidueQuotient L h :=
    Ideal.Quotient.mk (padicResidueIdeal L h)
  let aBasis (j : Fin n) := eval (algebraMap R V (b j))
  have read (j : Fin n) :
      readPadicMonicWordRow L basis h (padicMonicRawWord L basis h aBasis) (F.natDegree*j.val) =
        Q (aBasis j) := read_padic_monic_raw_word_row L basis h aBasis j
  refine ⟨padic_monic_raw_word_lt L basis h hh aBasis, ?_⟩
  simpa only [aBasis, read, RingHom.comp_apply] using
    packet.global_words_read (A := PadicResidueQuotient L h) (q := p^h) b
      (padicResidueQuotientScalar L h) (Q.comp eval) hq

end New.LocalizedFamilyPacket

end
