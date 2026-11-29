import Mathlib.RingTheory.PowerSeries.Substitution

namespace FiniteKatz
open PowerSeries

/-- Substitution into a parameter carrying a scalar factor forces the same
factor in each positive-degree coefficient, over any commutative ring. -/
theorem dvd_pos_coeff_subst_scaled {R : Type*} [CommRing R]
    (a : R) (Y H : PowerSeries R) (hY : constantCoeff Y = 0)
    {n : ℕ} (hn : n ≠ 0) :
    a ∣ coeff n (H.subst (C a * Y)) := by
  have h : HasSubst (C a * Y) := HasSubst.of_constantCoeff_zero' (by simp [hY])
  let H₁ : PowerSeries R := mk (fun i ↦ coeff (i+1) H)
  have hdecomp : H = X * H₁ + C (constantCoeff H) :=
    eq_X_mul_shift_add_const H
  conv_rhs => rw [hdecomp]
  rw [subst_add h, subst_mul h, subst_X h, subst_C, map_add]
  change a ∣ coeff n (C a * Y * H₁.subst (C a * Y)) + coeff n (C (constantCoeff H))
  rw [coeff_C_of_ne_zero hn, add_zero, mul_assoc, coeff_C_mul]
  exact dvd_mul_right _ _

#print axioms dvd_pos_coeff_subst_scaled
end FiniteKatz
