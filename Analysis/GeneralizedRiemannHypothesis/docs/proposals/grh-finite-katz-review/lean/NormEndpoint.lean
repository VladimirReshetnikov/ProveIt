import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-! Exact finite Katz-row endpoint after rescaling a formal parameter. -/
namespace FiniteKatz
open PowerSeries

/-- R can be the valuation ring in K. Boundedness is imposed only on the
    coefficient map, so it applies automatically to powers of the integral Y.
    For positive N the scaled row has the stated upper bound in every column,
    and column one attains it. In particular it is the maximum over 0 ≤ k ≤ N. -/
theorem norm_endpoint {R K : Type*} [CommRing R] [NormedField K]
    (ι : R →+* K) (bounded : ∀ u, ‖ι u‖ ≤ 1)
    (T : PowerSeries K) (Y : PowerSeries R) {t : K} (ht : t ≠ 0) (ht₁ : ‖t‖ ≤ 1)
    (scale : rescale t T = C t * map ι Y)
    {N : ℕ} (hN : 0 < N) (unit : ‖ι (coeff N Y)‖ = 1) :
    (∀ k : ℕ, ‖(N.factorial : K) * coeff N (T ^ k)‖ ≤
      ‖(N.factorial : K)‖ * ‖t‖ / ‖t‖ ^ N) ∧
    ‖(N.factorial : K) * coeff N T‖ = ‖(N.factorial : K)‖ * ‖t‖ / ‖t‖ ^ N := by
  have hpos : 0 < ‖t‖ ^ N := pow_pos (norm_pos_iff.mpr ht) _
  have scaled (k : ℕ) :
      t^N * coeff N (T^k) = t^k * ι (coeff N (Y^k)) := by
    calc
      _ = coeff N (rescale t (T^k)) := (coeff_rescale _ _ _).symm
      _ = coeff N (C (t^k) * map ι (Y^k)) := by rw [map_pow, scale, mul_pow, map_pow, map_pow]
      _ = _ := by rw [coeff_C_mul, coeff_map]
  have row (k : ℕ) : ‖(N.factorial : K) * coeff N (T^k)‖ * ‖t‖^N =
      ‖(N.factorial : K)‖ * (‖t‖^k * ‖ι (coeff N (Y^k))‖) := by
    have h := congrArg norm (scaled k)
    simp only [norm_mul, norm_pow] at h
    rw [norm_mul, mul_assoc, mul_comm _ (‖t‖^N), h]
  constructor
  · intro k
    cases k with
    | zero =>
      rw [pow_zero, coeff_one, ite_eq_right (Nat.ne_of_gt hN), mul_zero, norm_zero]
      exact div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hpos.le
    | succ j =>
      apply (le_div_iff₀ hpos).mpr
      rw [row]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc
        _ ≤ ‖t‖^(j+1) * 1 := mul_le_mul_of_nonneg_left (bounded _) (pow_nonneg (norm_nonneg _) _)
        _ = ‖t‖^j * ‖t‖ := by rw [mul_one, pow_succ]
        _ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) ht₁) (norm_nonneg _)
        _ = _ := one_mul _
  · apply (eq_div_iff hpos.ne').mpr
    simpa only [pow_one, unit, mul_one] using row 1

/-- The exact maximum of the finite row, stated in order-theoretic form. -/
theorem norm_endpoint_isGreatest {R K : Type*} [CommRing R] [NormedField K]
    (ι : R →+* K) (bounded : ∀ u, ‖ι u‖ ≤ 1)
    (T : PowerSeries K) (Y : PowerSeries R) {t : K} (ht : t ≠ 0) (ht₁ : ‖t‖ ≤ 1)
    (scale : rescale t T = C t * map ι Y)
    {N : ℕ} (hN : 0 < N) (unit : ‖ι (coeff N Y)‖ = 1) :
    IsGreatest ((fun k : ℕ ↦ ‖(N.factorial : K) * coeff N (T^k)‖) '' Set.Icc 0 N)
      (‖(N.factorial : K)‖ * ‖t‖ / ‖t‖^N) := by
  obtain ⟨upper, attained⟩ := norm_endpoint ι bounded T Y ht ht₁ scale hN unit
  refine ⟨⟨1, ⟨Nat.zero_le _, hN⟩, ?_⟩, ?_⟩
  · simpa only [pow_one] using attained
  · rintro _ ⟨k, _, rfl⟩
    exact upper k

end FiniteKatz
#print axioms FiniteKatz.norm_endpoint

#print axioms FiniteKatz.norm_endpoint_isGreatest
