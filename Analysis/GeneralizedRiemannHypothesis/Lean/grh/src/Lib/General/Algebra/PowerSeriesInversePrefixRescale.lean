import Lib.General.Algebra.PowerSeriesInversePrefix

/-!
# Rescaling reciprocal coefficients

In a reciprocal of constant coefficient one, rescaling the input
variable by `a` multiplies its coefficient at degree `i` by `a^i`.
-/

namespace PowerSeries

variable {R : Type*} [CommRing R]

theorem invOfUnit_one_rescale (φ : R⟦X⟧) (hφ : constantCoeff φ = 1) (a : R) :
    (rescale a φ).invOfUnit 1 = rescale a (φ.invOfUnit 1) := by
  have hRescale : constantCoeff (rescale a φ) = (1 : Rˣ) := by
    simpa only [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul, Units.val_one] using hφ
  have hProduct : rescale a φ * rescale a (φ.invOfUnit 1) = 1 := by
    rw [← map_mul, mul_invOfUnit φ 1 hφ, map_one]
  calc (rescale a φ).invOfUnit 1 =
      (rescale a φ).invOfUnit 1 * (rescale a φ * rescale a (φ.invOfUnit 1)) := by
        rw [hProduct, mul_one]
    _ = rescale a (φ.invOfUnit 1) := by
      rw [← mul_assoc, invOfUnit_mul (rescale a φ) 1 hRescale, one_mul]

/-- The finite readback also preserves the degree of the variable
rescaling, so a common scalar in the input linear factors contributes
just its corresponding power in each output coefficient. -/
theorem inverseOnePrefix_getD_rescale (φ : R⟦X⟧) (hφ : constantCoeff φ = 1)
    (a : R) {k i : ℕ} (hi : i ≤ k) :
    (inverseOnePrefix (fun j ↦ coeff j (rescale a φ)) k).getD i 0 =
      a ^ i * (inverseOnePrefix (fun j ↦ coeff j φ) k).getD i 0 := by
  rw [inverseOnePrefix_getD _ hi, inverseOnePrefix_getD _ hi, invOfUnit_one_rescale φ hφ, coeff_rescale]

end PowerSeries
