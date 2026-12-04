import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterMachinSampleReal
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootQuarterSeparation

/-!
# The literal root sampler is separated from one on the first half-turn
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootFirstHalfSeparation

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterMachinSampleReal (piNumerator piDenominator pi_sample_positive_readback)
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootQuarterSeparation (halfTurnDenominator halfTurnPrecision half_turn_budget
  half_turn_apart_of_pi_readback)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qone)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual sampler at an adequate scheduled precision retains the
uniform half-turn margin (1/(2cdot 16^4 h)). -/
theorem root_sample_first_half_lower (p h r t : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le one r) (hhalf : Γ ⊢[PRAAx] le (two*r) h)
    (ht : Γ ⊢[PRAAx] le (halfTurnPrecision h) t)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] lower (qsub (rootSample p h r) qone) one (halfTurnDenominator h) := by
  let s := p+num 3
  have hi := pi_sample_positive_readback (Γ := Γ) s
  exact half_turn_apart_of_pi_readback p h r t (piNumerator s) (piDenominator s)
    hh hr hhalf hp hi.andE₂.andE₁ hi.andE₂.andE₂ hi.andE₁ (half_turn_budget ht)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootFirstHalfSeparation
