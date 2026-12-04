import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightNamedLogDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightRawApartness

/-! The named logarithmic derivative of the original nonprincipal right-edge function in iPRA. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightOriginalLogDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (negativeData negativeF)
open RetainedRightNamedEulerDerivative (eulerVertex)
open RetainedRightNamedLogDerivative (logarithmicDerivativeData logarithmicDerivativeF
  logarithmic_derivative_euler_cross logarithmic_derivative_regular)
open RetainedRightTaylorDerivativeName (source)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original right-edge source itself supplies the canonical
reciprocal input at the fixed precision reserve. -/
theorem original_logarithmic_derivative_regular (q o J S H j : PTm n)
    (hs : Γ ⊢[PRAAx] source q o J S H j) :
    Γ ⊢[PRAAx] pointCN logarithmicDerivativeF (logarithmicDerivativeData q o J S H j (num 3)) := by
  have raw := RetainedRightRawApartness.raw_reciprocal_input q o S H j
    hs.andE₁.andE₁ hs.andE₁.andE₂ hs.andE₂.andE₁ (le_of_lt hs.andE₂.andE₂.andE₁)
  exact logarithmic_derivative_regular q o J S H j (num 3) hs raw.andE₂

/-- The canonical right logarithmic derivative is the negative of the
original Euler name at every live original right vertex. -/
theorem original_logarithmic_derivative_euler_cross (q o J S H j : PTm n)
    (hs : Γ ⊢[PRAAx] source q o J S H j) :
    Γ ⊢[PRAAx] crossEquivalent logarithmicDerivativeF (negativeF RetainedPrimePowerEulerName.nameF)
      (logarithmicDerivativeData q o J S H j (num 3)) (negativeData (eulerVertex q o S H j)) := by
  have raw := RetainedRightRawApartness.raw_reciprocal_input q o S H j
    hs.andE₁.andE₁ hs.andE₁.andE₂ hs.andE₂.andE₁ (le_of_lt hs.andE₂.andE₂.andE₁)
  exact logarithmic_derivative_euler_cross q o J S H j (num 3) hs raw.andE₂

theorem original_logarithmic_derivative_euler_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (source (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) ⟶
      crossEquivalent logarithmicDerivativeF (negativeF RetainedPrimePowerEulerName.nameF)
        (logarithmicDerivativeData (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (num 3))
        (negativeData (eulerVertex (var 0) (var 1) (var 3) (var 4) (var 5)))) :=
  closeUniv 6 (.impI (original_logarithmic_derivative_euler_cross _ _ _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightOriginalLogDerivative
