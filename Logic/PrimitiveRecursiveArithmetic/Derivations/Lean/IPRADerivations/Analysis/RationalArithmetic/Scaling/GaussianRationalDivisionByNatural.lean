import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalReciprocal
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds

/-! # Norm bounds for division by a positive natural number -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalDivisionByNatural

open_ipra
open GaussianRationalHorner (ofGaussian ofGaussian_represents qmul)
open GaussianRationalMetric (bounded bounded_of_same_denominator)
open GaussianRationalReciprocal (bounded_product bound_congr)
open ComplexLogarithmRemainder (oneCode normSq_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_bound (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] bounded (ofGaussian oneCode m) one m :=
  bounded_of_same_denominator hm (ofGaussian_represents _ _ hm)
    (le_congr normSq_one.eqSymm (one_mul one).eqSymm (le_refl one))

/-- Multiplying by the literal Gaussian rational `1/m` divides the original norm budget by `m`. -/
theorem division_bound (q A D m : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] bounded q A D) :
    Γ ⊢[PRAAx] bounded (qmul (ofGaussian oneCode m) q) A (m*D) :=
  bound_congr (.eqRefl _) (one_mul A) (.eqRefl _)
    (bounded_product _ _ one m A D hm hD (inverse_bound m hm) h)

/-- Dividing a sum by its positive count removes that count from a uniform bound. -/
theorem average_bound (q A D m : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] bounded q (m*A) D) :
    Γ ⊢[PRAAx] bounded (qmul (ofGaussian oneCode m) q) A D :=
  GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ A D (Common.one_le_mul _ _ hm hD) hD
    (le_of_eq_add (d := zero) (by ipra_ring)) (division_bound q (m*A) D m hm hD h)

end LeanProofs.IPRA.Analysis.GaussianRationalDivisionByNatural
