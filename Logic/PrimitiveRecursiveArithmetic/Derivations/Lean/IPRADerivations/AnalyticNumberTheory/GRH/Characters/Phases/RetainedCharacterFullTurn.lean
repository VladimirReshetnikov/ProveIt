import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootWrappedProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterCycle

/-!
# Full-turn receiver for the literal character cycle

At the scheduled value precision, a single error at the full turn
implies the whole wrapped multiplication premise of the character
cycle cancellation theorem.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterFullTurn

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GeneratedExponentTables (block count)
open NonprincipalTaylorCoefficientProgram (valuePrecision)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor productBudget)
open CharacterRootWrappedProduct (wrapBudget root_sample_product_mod)
open RetainedCharacterCycle (rootProductBound selectedRoot selectedExponent selectedExponent_range
  cycleSum packetCycle_bound)
open GaussianRationalReciprocal (qone subst_qone)
open GaussianRationalMetric (bounded distanceBounded qsub subst_distanceBounded)
open GaussianRationalLowerBounds (lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem root_products_of_full_turn (p h e t A : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (he : Γ ⊢[PRAAx] lt e h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (hturn : Γ ⊢[PRAAx] distanceBounded (rootSample p h h) qone A (pw two t)) :
    Γ ⊢[PRAAx] rootProductBound p h e (wrapBudget A) (pw two t) := by
  have hP : Γ.map Fm.shift ⊢[PRAAx] le (phasePrecisionFloor (Syn.shift t)) (Syn.shift p) := by
    simpa only [Fm.shift, subst_le, subst_phasePrecisionFloor, Syn.shift] using hp.shift
  have turn : Γ.map Fm.shift ⊢[PRAAx]
      distanceBounded (rootSample (Syn.shift p) (Syn.shift h) (Syn.shift h)) qone
        (Syn.shift A) (pw two (Syn.shift t)) := by
    simpa only [Fm.shift, subst_distanceBounded, subst_rootSample, subst_qone, pw, subst_ap2,
      two, one, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, Syn.shift] using hturn.shift
  have hH : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift h) := by
    simpa only [Syn.shift, one, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using
      Order.shift_le hh
  refine .allI (.impI ?_)
  simpa only [Syn.shift, wrapBudget, productBudget, LeanProofs.IPRA.PTm.subst_add,
    LeanProofs.IPRA.PTm.subst_mul, LeanProofs.IPRA.PTm.subst_num, pw, subst_ap2, two, one,
    ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using
    root_sample_product_mod (Syn.shift p) (Syn.shift h) (Syn.shift e) (var 0) (Syn.shift t)
      (Syn.shift A) hH.wk (Order.shift_lt he).wk Prf.hyp0 hP.wk turn.wk

/-- One full-turn estimate and one separation estimate suffice for
the original retained cycle at any adequate sampling precision. -/
theorem cycle_bound_from_full_turn (q a p t A B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hB : Γ ⊢[PRAAx] le one B)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (hturn : let h := fstT (entry (block q) a)
      Γ ⊢[PRAAx] distanceBounded (rootSample p h h) qone A (pw two t))
    (apart : Γ ⊢[PRAAx] lower (qsub (selectedRoot q a p) qone) one B) :
    let T := entry (block q) a
    Γ ⊢[PRAAx] bounded (cycleSum (sndT T) q (fstT T) p)
      (q*wrapBudget A*B) (pw two t) := by
  have he := selectedExponent_range q a hq ha
  have hh := le_trans he.andE₁ (le_of_lt he.andE₂)
  exact packetCycle_bound q a p (wrapBudget A) (pw two t) B hq ha
    (GaussianCoefficientNameBounds.unit_positive t) hB apart
    (root_products_of_full_turn _ _ _ t A hh he.andE₂ hp hturn)

/-- One full-turn estimate and one separation estimate suffice for
the original retained cycle at its scheduled precision. -/
theorem scheduled_cycle_bound_from_full_turn (q a J s j t A B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hB : Γ ⊢[PRAAx] le one B)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) (valuePrecision q J s j))
    (hturn : let h := fstT (entry (block q) a)
      Γ ⊢[PRAAx] distanceBounded (rootSample (valuePrecision q J s j) h h) qone A (pw two t))
    (apart : Γ ⊢[PRAAx] lower (qsub (selectedRoot q a (valuePrecision q J s j)) qone) one B) :
    let T := entry (block q) a
    Γ ⊢[PRAAx] bounded (cycleSum (sndT T) q (fstT T) (valuePrecision q J s j))
      (q*wrapBudget A*B) (pw two t) :=
  cycle_bound_from_full_turn q a (valuePrecision q J s j) t A B hq ha hB hp hturn apart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterFullTurn
