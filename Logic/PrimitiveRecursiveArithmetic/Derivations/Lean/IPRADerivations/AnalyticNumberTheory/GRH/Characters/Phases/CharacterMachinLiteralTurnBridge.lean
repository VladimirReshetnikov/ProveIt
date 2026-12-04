import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterMachinNameAssembly
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterArctanBranchRegularity

/-! The original full-turn program agrees with the signed name built from
the actual finite Machin branches, at their certified common clock. -/

set_option autoImplicit false
set_option maxRecDepth 1200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterMachinLiteralTurnBridge

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterArctanQuadratureClock (branchF branch_at)
open CharacterArctanBranchRegularity (branch_regular)
open CharacterMachinFullTurnName (fullTurnName)
open CharacterMachinNameAssembly (turnNameF turnData matchesBranch full_turn_cross_of_branch_matches)
open GaussianNameEquivalence (crossEquivalent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem branch_matches (b : PTm n) : Γ ⊢[PRAAx] matchesBranch branchF b b :=
  .allI (branch_at (var 0) (Syn.shift b))

/-- There are no supplied clock, regularity, or finite-arithmetic premises. -/
theorem literal_full_turn_branch_cross (z : PTm n) :
    Γ ⊢[PRAAx] crossEquivalent fullTurnName (turnNameF branchF branchF) z (turnData (num 5) (num 239)) :=
  full_turn_cross_of_branch_matches branchF branchF (num 5) (num 239) z
    (branch_regular (num 5) (le_refl _)) (branch_regular (num 239) (by ipra_le 234))
    (branch_matches (num 5)) (branch_matches (num 239))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterMachinLiteralTurnBridge
