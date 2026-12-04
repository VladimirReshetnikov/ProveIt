import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.WindowEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.SieveConductor

/-!
# The exact GRH window above both elementary cutoffs

The literal GRH sentence is equivalent in iPRA to the requirement that its
exact dyadic product window hold above both the wide and sieve cutoffs.
The half-open window and its integer radius are those of `WindowEndpoint`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx qf_conservative)
open LeanProofs.ConciseIPRA.Syn (var)
open scoped Fm

/-- The exact window under the original binders, above both elementary cutoffs. -/
abbrev sieveWindowSentence : Fm PTm 0 :=
  .all (.all ((largeRange ⋏ sieveLargeRange) ⟶ exactWindow (var 1) (var 0)))

/-- The restricted window and the literal GRH sentence are equivalent in iPRA. -/
theorem exact_sieve_window_equiv : ([] : List (Fm PTm 0)) ⊢[PRAAx]
    (RiemannIPRA.GRH ⟶ sieveWindowSentence) ⋏ (sieveWindowSentence ⟶ RiemannIPRA.GRH) := by
  refine .andI (.impI (.allI (.allI (.impI ?_)))) (.impI ?_)
  · exact window_of_excess _ _
      (Prf.hyp0 (Ax := PRAAx) (Γ := []) (φ := RiemannIPRA.GRH)).allOpen.allOpen.wk
  · have restored : [sieveWindowSentence] ⊢[PRAAx] largeWindowSentence := by
      refine .allI (.allI (.impI ?_))
      let d : PTm 2 := var 1
      let t : PTm 2 := var 0
      have window := (Prf.hyp0 (Ax := PRAAx) (Γ := []) (φ := sieveWindowSentence)).allOpen.allOpen
      refine .orE (lt_or_le (sieveConductorCutoff (degreeTm d) (cutoffTm t)) (cutoffTm t)) ?_ ?_
      · exact .impE window.wk.wk (.andI Prf.hyp1 Prf.hyp0)
      · exact window_of_excess d t (sieve_conductor_excess_zero d t Prf.hyp0)
    exact .impE exact_large_window_equiv.andE₂.wk restored

/-- An iPRA derivation of the remaining quantifier-free window gives literal GRH. -/
theorem grh_of_sieve_window
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶ exactWindow (var 1) (var 0)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  .impE exact_sieve_window_equiv.andE₂ (.allI (.allI h))

/-- A classical-PRA derivation of the same quantifier-free window also suffices. -/
theorem grh_of_classical_sieve_window
    (h : ([] : List (Fm PTm 2)) ⊢[CPRAAx] (largeRange ⋏ sieveLargeRange) ⟶ exactWindow (var 1) (var 0)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_sieve_window (qf_conservative ⟨⟨lt_QF _ _, lt_QF _ _⟩, le_QF _ _, lt_QF _ _⟩ h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
