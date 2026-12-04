import New.Reduction.Lattices.Colength

/-! The Smith-coordinate restrictions use prime powers at the original determinant budget. -/

noncomputable section

namespace New

open Finset Matrix
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 520000

private theorem unit_mul_dvd_iff {O : Type*} [CommMonoid O] (u : Oˣ) (a x : O) :
    (↑u : O) * a ∣ x ↔ a ∣ x := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨↑u * z, by ac_rfl⟩
  · rintro ⟨z, rfl⟩
    refine ⟨↑u⁻¹ * z, ?_⟩
    symm
    calc
      (↑u : O) * a * (↑u⁻¹ * z) = ((↑u : O) * ↑u⁻¹) * (a * z) := by ac_rfl
      _ = a * z := by simp

private theorem eq_unit_mul_pow_of_dvd_pow {O : Type*} [CommRing O] [IsDomain O]
    {p : O} (hp : p ≠ 0) (uniformizer : ∀ x : O, ¬IsUnit x → p ∣ x)
    {e : ℕ} {x : O} (hx : x ∣ p^e) : ∃ n : ℕ, ∃ u : Oˣ, x = (↑u : O) * p^n := by
  induction e generalizing x with
  | zero =>
      rw [pow_zero, ← isUnit_iff_dvd_one] at hx
      obtain ⟨u, rfl⟩ := hx
      exact ⟨0, u, by simp⟩
  | succ e ih =>
      by_cases hUnit : IsUnit x
      · obtain ⟨u, rfl⟩ := hUnit
        exact ⟨0, u, by simp⟩
      · obtain ⟨y, rfl⟩ := uniformizer x hUnit
        rw [pow_succ', mul_dvd_mul_iff_left hp] at hx
        obtain ⟨n, u, rfl⟩ := ih hx
        refine ⟨n+1, u, ?_⟩
        rw [pow_succ']
        ac_rfl

/-- If a selected determinant divides the given prime power, its
original Smith projection needs only prime-power restrictions with
total exponent at most that same budget. -/
theorem smith_prime_power_projection_of_det_dvd {O I : Type*}
    [CommRing O] [IsDomain O] [ValuationRing O] [Fintype I] [DecidableEq I]
    {p : O} (hp : p ≠ 0) (hpUnit : ¬IsUnit p)
    (uniformizer : ∀ x : O, ¬IsUnit x → p ∣ x)
    (A : Matrix I I O) (e : ℕ) (detBound : A.det ∣ p^e) :
    ∃ (g : (Matrix I I O)ˣ) (E : I → ℕ), (∑ j, E j) ≤ e ∧
      ∀ x : I → O, x ∈ A.mulVecLin.range ↔
        ∀ j, p^(E j) ∣ (g⁻¹.val *ᵥ x) j := by
  obtain ⟨g, -, g', -, d, rfl⟩ := isValuationPair_top.smith_normal_form A
  have hProd : ∏ j, d j ∣ p^e := .trans (by simp) detBound
  have factors (j : I) : ∃ n : ℕ, ∃ u : Oˣ, d j = (↑u : O) * p^n :=
    eq_unit_mul_pow_of_dvd_pow hp uniformizer ((Finset.dvd_prod_of_mem d (mem_univ j)).trans hProd)
  choose E u hd using factors
  have prodEq : ∏ j, d j = (∏ j, (↑(u j) : O)) * p^(∑ j, E j) := by
    simp only [hd, prod_mul_distrib, prod_pow_eq_pow_sum]
  have expDvd : p^(∑ j, E j) ∣ ∏ j, d j := by
    rw [prodEq]
    exact dvd_mul_left _ _
  refine ⟨g, E, (pow_dvd_pow_iff hp hpUnit).1 (expDvd.trans hProd), ?_⟩
  have sameDivisors (j : I) (z : O) : d j ∣ z ↔ p^(E j) ∣ z := by
    rw [hd j]
    exact unit_mul_dvd_iff (u j) _ z
  intro x
  simp_rw [← sameDivisors]
  constructor
  · rintro ⟨y, rfl⟩
    intro j
    have hDiag : g⁻¹.val *ᵥ ((g.val * diagonal d * g'.val) *ᵥ y) =
        diagonal d *ᵥ (g'.val *ᵥ y) := by
      have cancel : (g⁻¹.val : Matrix I I O) * g.val = 1 := congrArg Units.val (inv_mul_cancel g)
      rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cancel, one_mul, mulVec_mulVec]
    rw [show (g.val * diagonal d * g'.val).mulVecLin y =
      (g.val * diagonal d * g'.val) *ᵥ y from rfl, hDiag, mulVec_diagonal]
    exact dvd_mul_right _ _
  · intro hx
    choose w hw using hx
    have hDiag : diagonal d *ᵥ w = g⁻¹.val *ᵥ x :=
      funext fun j => by simpa only [mulVec_diagonal] using (hw j).symm
    exact ⟨g'⁻¹.val *ᵥ w, by simp [mul_assoc, hDiag]⟩

end New

end
