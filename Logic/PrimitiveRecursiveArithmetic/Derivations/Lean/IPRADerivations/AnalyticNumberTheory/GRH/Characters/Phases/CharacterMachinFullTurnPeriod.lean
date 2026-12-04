import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterMachinCayleyPeriod
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterMachinLiteralTurnBridge
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterArctanNativeNameBridge

/-!
# The period of the exact Machin full-turn sampler

The two literal arctangent prefixes, the actual phase program and the
Gaussian rational Cayley endpoints are connected inside iPRA.
-/

set_option autoImplicit false
set_option maxRecDepth 1200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterMachinFullTurnPeriod

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterArctanQuadratureClock (branchF)
open CharacterArctanBranchRegularity (branch_regular)
open CharacterArctanNativeNameBridge (native_cross)
open CharacterMachinCayleyPeriod (quadratureFullTurnF turnArgument full_turn_exponential_cross_of_phase_match
    full_turn_constant_cross_of_phase_match)
open CharacterMachinFullTurnName (fullTurnName full_turn_input full_turn_sample_of_exp_cross)
open CharacterMachinLiteralTurnBridge (literal_full_turn_branch_cross)
open CharacterMachinNameAssembly (turn_congr)
open GaussianArctangentPartialQuadrature (nameF data name_regular)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (oneF)
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianGammaCanonicalExponent (constantF)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem five_le_239 : Γ ⊢[PRAAx] le (num 5) (num 239) := by ipra_le 234
private theorem one_le_five : Γ ⊢[PRAAx] le one (num 5) := by ipra_le 4

theorem full_turn_phase_cross (z : PTm n) :
    Γ ⊢[PRAAx] crossEquivalent fullTurnName quadratureFullTurnF z turnArgument := by
  let a : PTm n := num 5
  let b : PTm n := num 239
  have hb := le_trans (one_le_five (Γ := Γ)) five_le_239
  have hA := native_cross a (Γ := Γ) (le_refl _)
  have hB := native_cross b (Γ := Γ) five_le_239
  have transport := turn_congr branchF nameF branchF nameF a (data one a) b (data one b)
    (branch_regular a (le_refl _)) (name_regular one a one_le_five one_le_five)
    (branch_regular b five_le_239) (name_regular one b hb hb)
    (cross_symm _ _ _ _ hA) (cross_symm _ _ _ _ hB)
  exact cross_trans _ _ _ _ _ _ (literal_full_turn_branch_cross z) transport

/-- The exponential of the report's original full-turn phase name equals one in iPRA. -/
theorem full_turn_exponential_cross (z : PTm n) : Γ ⊢[PRAAx]
    crossEquivalent (GaussianRadiusExponentialName.nameF fullTurnName) oneF
      (GaussianRadiusExponentialName.data (num 8) z) z :=
  full_turn_exponential_cross_of_phase_match fullTurnName (num 8) z
    (full_turn_input z) (full_turn_phase_cross z)

theorem full_turn_exponential_constant_cross (z : PTm n) : Γ ⊢[PRAAx]
    crossEquivalent (GaussianRadiusExponentialName.nameF fullTurnName) constantF
      (GaussianRadiusExponentialName.data (num 8) z) qone :=
  full_turn_constant_cross_of_phase_match fullTurnName (num 8) z
    (full_turn_input z) (full_turn_phase_cross z)

/-- The literal finite root sample at its full turn has the original dyadic
error required for wrapped multiplication. -/
theorem full_turn_sample_bound (p h t : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p h h) qone (num 3+pw (num 3) (num 8)) (unit t) :=
  full_turn_sample_of_exp_cross p h t zero hh hp (full_turn_exponential_constant_cross zero)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterMachinFullTurnPeriod
