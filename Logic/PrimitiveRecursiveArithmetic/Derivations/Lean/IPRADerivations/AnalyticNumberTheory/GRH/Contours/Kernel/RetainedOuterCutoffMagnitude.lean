import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorOuterBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorOuterSuffix
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedLocalTermCountBound

/-! # Magnitude of the literal outer-prefix comparison numerator -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedOuterCutoffMagnitude

open_ipra
open LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds (unit)
open RetainedTaylorDegreeBudget (magnitude)
open RetainedTaylorOuterSuffix (suffixCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem suffix_cost_le_magnitude (q J : PTm n) :
    Γ ⊢[PRAAx] le (suffixCost q J) (magnitude q J) :=
  le_congr (by unfold suffixCost; ipra_ring) (.eqRefl _)
    (RetainedTaylorOuterBudget.corrected_outer_cap_le_magnitude q J)

theorem suffix_cost_upper (q J u : PTm n)
    (hbig : Γ ⊢[PRAAx] le (num 1024) u) (hq : Γ ⊢[PRAAx] le (succ q) u)
    (hJ : Γ ⊢[PRAAx] le (J+num 12) u) :
    Γ ⊢[PRAAx] le (suffixCost q J) (unit (num 8*u)) :=
  le_trans (suffix_cost_le_magnitude q J) (RetainedLocalTermCountBound.magnitude_upper q J u hbig hq hJ)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedOuterCutoffMagnitude
