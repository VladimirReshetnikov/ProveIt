import Lib.General.Algebra.PowerSeriesInversePrefixRescale

/-!
# Integer coefficients of the Hecke reciprocal factors

Each linear factor uses the same character value. At reciprocal
degree `i`, its entire dependence on that value is a single power.
-/

open Finset

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- The product of the linear factors in one Hecke transfer. -/
noncomputable def heckeTransferFactors (q z rank width : ℕ) (χ : R) : R⟦X⟧ :=
  ∏ k ∈ range width, (1 - C ((q : R) ^ k * (z : R) ^ rank * χ) * X)

@[simp]
theorem constantCoeff_heckeTransferFactors (q z rank width : ℕ) (χ : R) :
    constantCoeff (heckeTransferFactors q z rank width χ) = 1 := by
  simp [heckeTransferFactors, map_prod]

theorem heckeTransferFactors_eq_rescale (q z rank width : ℕ) (χ : R) :
    heckeTransferFactors q z rank width χ =
      rescale χ (heckeTransferFactors q z rank width (1 : R)) := by
  have hC (b : R) : rescale χ (C b) = C b := by
    ext n
    cases n <;> simp [coeff_C]
  simp only [heckeTransferFactors, map_prod, map_sub, map_one, map_mul, mul_one, rescale_X, hC]
  apply prod_congr rfl
  intro k hk
  rw [← mul_assoc, ← map_mul]

theorem map_heckeTransferFactors {S : Type*} [CommRing S] (f : R →+* S)
    (q z rank width : ℕ) (χ : R) :
    map f (heckeTransferFactors q z rank width χ) = heckeTransferFactors q z rank width (f χ) := by
  simp [heckeTransferFactors, map_prod]

/-- The exact finite coefficient is an integer computed at character
value one, multiplied by the original character to the output degree. -/
theorem inverseOnePrefix_heckeTransferFactors_getD (q z rank width : ℕ) (χ : R)
    {cutoff i : ℕ} (hi : i ≤ cutoff) :
    (inverseOnePrefix (fun j ↦ coeff j (heckeTransferFactors q z rank width χ)) cutoff).getD i 0 =
      χ ^ i * ((inverseOnePrefix
        (fun j ↦ coeff j (heckeTransferFactors q z rank width (1 : ℤ))) cutoff).getD i 0 : R) := by
  rw [heckeTransferFactors_eq_rescale, inverseOnePrefix_getD_rescale _ (by simp) χ hi]
  congr 1
  let f := Int.castRingHom R
  have hMap := inverseOnePrefix_map f
    (fun j ↦ coeff j (heckeTransferFactors q z rank width (1 : ℤ))) cutoff
  have hCoeff (j : ℕ) : f (coeff j (heckeTransferFactors q z rank width (1 : ℤ))) =
      coeff j (heckeTransferFactors q z rank width (1 : R)) := by
    rw [← coeff_map, map_heckeTransferFactors, map_one]
  simp only [Function.comp_def, hCoeff] at hMap
  rw [← hMap]
  simpa only [map_zero, f, Int.coe_castRingHom] using
    (List.getD_map (l := inverseOnePrefix
      (fun j ↦ coeff j (heckeTransferFactors q z rank width (1 : ℤ))) cutoff)
        (d := (0 : ℤ)) (n := i) f)

end PowerSeries
