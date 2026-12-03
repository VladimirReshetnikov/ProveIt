import Lib.CM.Integrality.LogTheta

/-!
# Finite coefficient recurrences for the original CM jet factors

The differential equations of the actual translated coordinates and
theta function determine their Taylor coefficients by finite convolution.
The base parameters are the curve coefficient and the second coefficient
of its normalized negative logarithmic theta series.
-/

noncomputable section

namespace New.CMLattice

open PowerSeries
open scoped PowerSeries

set_option maxHeartbeats 900000

variable {d p : ℕ} [Fact p.Prime] [PadicPlace p] (C : CMLattice d)

/-- The original translated coordinates start at zero, the negative
logarithm starts at order two, and the original theta series starts at one. -/
theorem jet_factor_initial_coefficients :
    coeff 0 (taylorVia ιₚ C.translatedX) = 0 ∧ coeff 0 (taylorVia ιₚ C.translatedY) = 0 ∧
      coeff 0 C.negLogTheta = 0 ∧ coeff 1 C.negLogTheta = 0 ∧
      coeff 0 (taylorVia ιₚ C.θ) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
    C.constantCoeff_taylorVia_translatedX, C.constantCoeff_negLogTheta,
    C.coeff_one_negLogTheta, C.constantCoeff_taylorVia_theta,
    constantCoeff_taylorVia, C.translatedY_zero, map_zero]
  simp

/-- A coefficient of the actual translated `X` factor is computed by the
linear part of the curve differential equation. -/
theorem translatedX_jet_coefficient_succ (n : ℕ) :
    coeff (n+1) (taylorVia ιₚ C.translatedX) * (n+1 : ℂ_[p]) =
      2 * coeff n (taylorVia ιₚ C.translatedY) + ιₚ C.a₁ * coeff n (taylorVia ιₚ C.translatedX) := by
  have h := congrArg (coeff n) (C.derivative_taylorVia_translatedX ιₚ)
  have two (f : PowerSeries ℂ_[p]) : coeff n (2 * f) = 2 * coeff n f := by
    simpa only [map_ofNat] using coeff_C_mul n f (2 : ℂ_[p])
  simpa only [coeff_derivative, map_add, two, coeff_C_mul] using h

/-- The only nonlinear part of the original translated `Y` recurrence is
the finite antidiagonal convolution of its paired `X` coefficients. -/
theorem translatedY_jet_coefficient_succ (n : ℕ) :
    coeff (n+1) (taylorVia ιₚ C.translatedY) * (n+1 : ℂ_[p]) =
      coeff n 1 + 3 * (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
        coeff ab.1 (taylorVia ιₚ C.translatedX) * coeff ab.2 (taylorVia ιₚ C.translatedX)) -
        ιₚ C.a₁ * coeff n (taylorVia ιₚ C.translatedY) := by
  have h := congrArg (coeff n) (C.derivative_taylorVia_translatedY ιₚ)
  have three (f : PowerSeries ℂ_[p]) : coeff n (3 * f) = 3 * coeff n f := by
    simpa only [map_ofNat] using coeff_C_mul n f (3 : ℂ_[p])
  simp only [coeff_derivative, map_sub, map_add, three, coeff_C_mul] at h
  simpa only [pow_two, coeff_mul] using h

/-- The highest derivative needed for a normalized negative logarithmic
theta factor is computed from the original `X` coefficient and one
second-order parameter. -/
theorem negLogTheta_jet_coefficient_succ_succ (n : ℕ) :
    coeff (n+1+1) C.negLogTheta * ((n+1 : ℕ) + 1 : ℂ_[p]) * (n+1 : ℂ_[p]) =
      coeff n (PowerSeries.C (2 * coeff 2 C.negLogTheta)) + coeff n (taylorVia ιₚ C.translatedX) := by
  have h := congrArg (coeff n) C.derivative_derivative_negLogTheta
  simpa only [coeff_derivative, map_add, Nat.cast_add, Nat.cast_one] using h

/-- The next coefficient of the actual original theta factor is a finite
convolution with the derivative of its negative logarithm. -/
theorem theta_jet_coefficient_succ (n : ℕ) :
    coeff (n+1) (taylorVia ιₚ C.θ) * (n+1 : ℂ_[p]) =
      -(∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
        coeff ab.1 (taylorVia ιₚ C.θ) * (coeff (ab.2+1) C.negLogTheta * (ab.2+1 : ℂ_[p]))) := by
  have h := congrArg (coeff n) C.derivative_taylorVia_theta
  simpa only [coeff_derivative, map_neg, coeff_mul] using h

end New.CMLattice

end
