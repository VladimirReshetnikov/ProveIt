import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalMarkedRankNumerals
import IPRADerivations.Foundations.BoundedSyntax

/-!
# Prove standard-model bounded facts at fixed numeral inputs

The certified Boolean compiler reduces a true bounded formula to a
closed equality of primitive-recursive terms. The equality unroller
then constructs its object proof at the requested numerals.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardBoundedNumerals

open_ipra exports
open LeanProofs.ConciseIPRA (TermModel)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bounded_reflection)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open TerminalMarkedRankNumerals (prove_eq_at_numerals)

set_option autoImplicit false

variable {k : ℕ}

theorem prove_bounded_at_numerals (A : BFm k) (e : Fin k → ℕ)
    (h : naturalTerms.Holds (formula A) e) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] (formula A).subst (fun i => num (e i)) := by
  have original := bounded_reflection (Γ := ([] : List (Fm PTm k))) A var
  rw [Fm.subst_id] at original
  have model := naturalTerms_sound original e (by simp)
  have accepted : termValue (bit A var) e = termValue (one : PTm k) e := model.2 h
  let numerals : Fin k → PTm 0 := fun i => num (e i)
  have accept : ([] : List (Fm PTm 0)) ⊢[PRAAx] bit A numerals ≐ one := by
    simpa only [bit_subst,Syn.subst_var,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
      using prove_eq_at_numerals (bit A var) one e accepted
  exact (bounded_reflection A numerals).iffMp accept

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardBoundedNumerals
