import IPRADerivations.Foundations.NegativeTranslation
import IPRADerivations.AnalyticNumberTheory.Riemann.Hypotheses

/- A conditional last step for the existing, exact ProveIt sentence.
   Evaluate in the root Lake project at dfb23ca4949d4f8768d5a2db872459e5a5c729ec.
   The mathematical input h must be a derivation in classical PRA.
   The Lean compiler was unavailable during preparation of this adapter. -/
namespace GRHPort

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.NegativeTranslation
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann

theorem matrix_unchanged : trN RiemannIPRA.GRH = RiemannIPRA.GRH := rfl

theorem classicalPRA_to_iPRA
    (h : Prf CPRAAx [] RiemannIPRA.GRH) : Prf PRAAx [] RiemannIPRA.GRH :=
  proof_translation h

#print axioms classicalPRA_to_iPRA

end GRHPort
