import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterMachinFullTurnPeriod
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterFullTurn

/-! Wrapped multiplication for the actual finite roots, with the
full-turn contribution supplied by the literal Machin period. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterCyclicRootMultiplication

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootWrappedProduct (wrapBudget root_sample_product_mod)
open CharacterMachinFullTurnPeriod (full_turn_sample_bound)
open RetainedCharacterFullTurn (cycle_bound_from_full_turn)
open RetainedCharacterCycle (cycleSum selectedRoot selectedExponent_range)
open GeneratedExponentTables (block count)
open NonprincipalTaylorCoefficientProgram (valuePrecision)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalLowerBounds (lower)
open GaussianRationalReciprocal (qone)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cyclicProductBudget : PTm n := wrapBudget (num 3+pw (num 3) (num 8))

theorem cyclic_root_product (p h r s t : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] lt r h) (hs : Γ ⊢[PRAAx] lt s h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (qmul (rootSample p h r) (rootSample p h s))
      (rootSample p h (rem (r+s) h)) cyclicProductBudget (pw two t) :=
  root_sample_product_mod p h r s t _ hh hr hs hp (full_turn_sample_bound p h t hh hp)

/-- At adequate sampling precision the selected-root separation is
the only remaining root estimate for the actual cycle. -/
theorem cycle_bound_of_separation (q a p t B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hB : Γ ⊢[PRAAx] le one B)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (apart : Γ ⊢[PRAAx] lower (qsub (selectedRoot q a p) qone) one B) :
    let T := entry (block q) a
    Γ ⊢[PRAAx] bounded (cycleSum (sndT T) q (fstT T) p)
      (q*cyclicProductBudget*B) (pw two t) := by
  have erange := selectedExponent_range q a hq ha
  have hh := le_trans erange.andE₁ (le_of_lt erange.andE₂)
  exact cycle_bound_from_full_turn q a p t _ B hq ha hB hp
    (full_turn_sample_bound _ _ t hh hp) apart

/-- At adequate sampling precision the selected-root separation is
the only remaining root estimate for the actual scheduled cycle. -/
theorem scheduled_cycle_bound_of_separation (q a J s j t B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hB : Γ ⊢[PRAAx] le one B)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) (valuePrecision q J s j))
    (apart : Γ ⊢[PRAAx] lower (qsub (selectedRoot q a (valuePrecision q J s j)) qone) one B) :
    let T := entry (block q) a
    Γ ⊢[PRAAx] bounded (cycleSum (sndT T) q (fstT T) (valuePrecision q J s j))
      (q*cyclicProductBudget*B) (pw two t) :=
  cycle_bound_of_separation q a (valuePrecision q J s j) t B hq ha hB hp apart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterCyclicRootMultiplication
