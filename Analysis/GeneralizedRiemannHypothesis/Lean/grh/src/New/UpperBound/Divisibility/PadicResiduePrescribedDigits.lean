import New.UpperBound.Divisibility.PadicResiduePrescribedPresentation
import New.UpperBound.Divisibility.MarkedPadicPowerBasisInput
import Mathlib.Algebra.Polynomial.Eval.Irreducible

/-!
# Use the natural digits of the selected prime residue word

The native power basis realizes the specified lower coefficients as
natural integers at every precision used by the original residue
determinant.
-/

noncomputable section

namespace New

open Padic IsLocalRing Polynomial Module

set_option autoImplicit false
set_option maxHeartbeats 550000

variable {p : ℕ} [Fact p.Prime]

/-- Lift the lower base-`p` digits as nonnegative integer coefficients. -/
def padicDigitMonicPolynomial (d W : ℕ) : ℤ_[p][X] :=
  Polynomial.X^d + ∑ i ∈ Finset.range d, monomial i (((W / p^i) % p : ℕ) : ℤ_[p])

private theorem lower_digit_degree_lt (d W : ℕ) :
    (∑ i ∈ Finset.range d, monomial i (((W / p^i) % p : ℕ) : ℤ_[p])).degree < d := by
  apply (degree_lt_iff_coeff_zero _ _).2
  intro j hj
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [coeff_monomial, ite_eq_right (ne_of_lt ((Finset.mem_range.mp hi).trans_le hj))]

theorem padic_digit_monic (d W : ℕ) : (padicDigitMonicPolynomial (p := p) d W).Monic :=
  monic_X_pow_add (lower_digit_degree_lt d W)

theorem padic_digit_monic_natDegree (d W : ℕ) :
    (padicDigitMonicPolynomial (p := p) d W).natDegree = d := by
  apply natDegree_eq_of_degree_eq_some
  rw [padicDigitMonicPolynomial, degree_add_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact lower_digit_degree_lt d W

private theorem padic_digit_monic_map {R : Type*} [CommSemiring R] (f : ℤ_[p] →+* R) (d W : ℕ) :
    (padicDigitMonicPolynomial d W).map f =
      Polynomial.X^d + ∑ i ∈ Finset.range d, monomial i (((W / p^i) % p : ℕ) : R) := by
  simp only [padicDigitMonicPolynomial, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.map_monomial, map_natCast]

/-- The higher precision relation has exactly the same natural
coefficients as the selected prime residue word. -/
theorem padic_digit_monic_mod_prime_power (d W h : ℕ) :
    (padicDigitMonicPolynomial d W).map (PadicInt.toZModPow h) =
      Polynomial.X^d + ∑ i ∈ Finset.range d, monomial i (((W / p^i) % p : ℕ) : ZMod (p^h)) :=
  padic_digit_monic_map (PadicInt.toZModPow h) d W

/-- The original local integral ring has a presentation by the
specified digits whenever they form an irreducible prime-field word
at its actual degree. -/
theorem exists_padicDigitMonicPresentation
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [Module.Finite ℚ_[p] L]
    (uniformizer : ∀ x : integralClosure ℤ_[p] L, ¬IsUnit x ↔ (p : integralClosure ℤ_[p] L) ∣ x)
    (d W : ℕ) (degree : d = finrank ℚ_[p] L)
    (irred : Irreducible (Polynomial.X^d + ∑ i ∈ Finset.range d,
      monomial i (((W / p^i) % p : ℕ) : ZMod p))) :
    Nonempty (IsAdjoinRootMonic (integralClosure ℤ_[p] L) (padicDigitMonicPolynomial (p := p) d W)) := by
  apply exists_padicResiduePrescribedPresentation L uniformizer _ (padic_digit_monic (p := p) d W)
    ((padic_digit_monic_natDegree (p := p) d W).trans degree)
  apply Monic.irreducible_of_irreducible_map PadicInt.residueField.toRingHom
  · exact (padic_digit_monic (p := p) d W).map (residue ℤ_[p])
  · rw [Polynomial.map_map, ← PadicInt.toZMod_eq_residueField_comp_residue,
      padic_digit_monic_map]
    exact irred

namespace Data

open NumberField IntermediateField

/-- At the original marked embedding, the prescribed irreducible
digits give the power basis used to read the source coefficients. -/
theorem IsMarked.padicDigitMonicPresentation
    {P : Parameters} {D : Data P} [PadicPlace p] {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}
    (mark : D.IsMarked Λ) (hl : l ∈ Λ) (σ : D.E →+* PadicAlgCl p)
    (hPlace : placeOfEmb σ = l) (W : ℕ)
    (irred : let d := finrank ℚ_[p] (adjoin ℚ_[p] (Set.range σ))
      Irreducible (Polynomial.X^d + ∑ i ∈ Finset.range d,
        monomial i (((W / p^i) % p : ℕ) : ZMod p))) :
    let L := adjoin ℚ_[p] (Set.range σ)
    Nonempty (IsAdjoinRootMonic (integralClosure ℤ_[p] L)
      (padicDigitMonicPolynomial (p := p) (finrank ℚ_[p] L) W)) :=
  exists_padicDigitMonicPresentation (adjoin ℚ_[p] (Set.range σ))
    (mark.prime_dvd_iff_nonunit_generated_padic_field hl σ hPlace) _ W rfl irred

end Data

end New

end
