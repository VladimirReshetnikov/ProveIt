import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Unique factorization inherits fixed points

This small, independent lemma records the algebraic step proposed for positive QR.
It has no `sorry` or new axiom. It has NOT been compiled in this review environment.
It is not an integrated replacement for any GRH source file.

For the application, `factor (k,b) = k*b`, thetaG is conjugation by the sign
matrix, and thetaK/thetaB are its restrictions. Positive QR supplies injectivity.
-/

namespace FlagDensityProposal

theorem fixed_factors_of_unique
    {G K B : Type*}
    (factor : K × B → G)
    (thetaG : G → G) (thetaK : K → K) (thetaB : B → B)
    (factor_injective : Function.Injective factor)
    (factor_equivariant : ∀ p : K × B,
      factor (thetaK p.1, thetaB p.2) = thetaG (factor p))
    {p : K × B} (hfixed : thetaG (factor p) = factor p) :
    thetaK p.1 = p.1 ∧ thetaB p.2 = p.2 := by
  have hp : (thetaK p.1, thetaB p.2) = p :=
    factor_injective ((factor_equivariant p).trans hfixed)
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

end FlagDensityProposal
