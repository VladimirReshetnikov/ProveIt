import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation
import IPRADerivations.Foundations.RuntimeWordAppend

/-!
# The valuation at the source residue precision

The same prime-power divisibility test as in the unbounded-value
valuation searches only up to the exponent of the packet modulus.
Its failure value is the precision exponent, including at zero.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCappedValuation

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (vB at_vB eq_of_eqb_ne ne_of_eqb_zero)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (remainder_small power_positive)

set_option autoImplicit false

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Search for the first failed prime-power divisibility test, with
the residue precision as the cap. -/
def cappedValuation (p H x : PTm k) : PTm k := Search.mu vB H (pairT p x)

ipra_subst cappedValuation [Search.mu, subst_ap2, subst_pairT]

theorem capped_valuation_le (p H x : PTm k) :
    Γ ⊢[PRAAx] le (cappedValuation p H x) H :=
  (Search.search_spec (f := vB) H zero (pairT p x)).andE₁

/-- All powers through the returned exponent divide the input. -/
theorem capped_valuation_divisible (p H x e : PTm k)
    (he : Γ ⊢[PRAAx] le e (cappedValuation p H x)) :
    Γ ⊢[PRAAx] rem x (pw p e) ≐ zero := by
  refine .orE (zero_or_succ e) ?_ ?_
  · exact (congrAp2 remF (.eqRefl x) ((congrAp2 powF Prf.hyp0 (.eqRefl p)).eqTrans (pw_zero p))).eqTrans
      (AnalyticNumberTheory.Euler.rem_one x)
  · let Δ := (e ≐ succ (pred e)) :: Γ
    have hn : Δ ⊢[PRAAx] e ≐ succ (pred e) := Prf.hyp0
    have prev : Δ ⊢[PRAAx] lt (pred e) (cappedValuation p H x) :=
      le_congr hn (.eqRefl _) he.wk
    have no := Search.search_minimal (f := vB) prev
    have yes := eq_of_eqb_ne (.impI (no.wk.impE ((at_vB (pred e) p x).eqTrans Prf.hyp0)))
    exact (congrAp2 remF (.eqRefl x) (congrAp2 powF hn (.eqRefl p))).eqTrans yes

/-- When the search stops strictly below the cap, the succeeding
prime power fails to divide. -/
theorem capped_valuation_next_fails (p H x : PTm k)
    (h : Γ ⊢[PRAAx] lt (cappedValuation p H x) H) :
    Γ ⊢[PRAAx] neg (rem x (pw p (succ (cappedValuation p H x))) ≐ zero) := by
  have test := ((Search.search_spec (f := vB) H zero (pairT p x)).andE₂.andE₁).impE h
  exact ne_of_eqb_zero ((at_vB (cappedValuation p H x) p x).eqSymm.eqTrans test)

/-- A reduced nonzero coefficient is never assigned the cap. -/
theorem capped_valuation_lt_of_nonzero (p H x : PTm k) (hp : Γ ⊢[PRAAx] le one p)
    (bound : Γ ⊢[PRAAx] lt x (pw p H)) (h : Γ ⊢[PRAAx] neg (x ≐ zero)) :
    Γ ⊢[PRAAx] lt (cappedValuation p H x) H := by
  refine .orE (lt_or_le (cappedValuation p H x) H) Prf.hyp0 ?_
  have divides : le H (cappedValuation p H x) :: Γ ⊢[PRAAx] rem x (pw p H) ≐ zero :=
    capped_valuation_divisible p H x H Prf.hyp0
  have small : le H (cappedValuation p H x) :: Γ ⊢[PRAAx] rem x (pw p H) ≐ x :=
    remainder_small (pw p H) x (power_positive p H hp.wk) bound.wk
  exact .botE _ (h.wk.impE (small.eqSymm.eqTrans divides))

/-- Zero is assigned the full precision exponent. -/
theorem capped_valuation_zero (p H : PTm k) : Γ ⊢[PRAAx] cappedValuation p H zero ≐ H := by
  refine le_antisymm (capped_valuation_le p H zero) (.orE (lt_or_le (cappedValuation p H zero) H) ?_ Prf.hyp0)
  exact .botE _ ((capped_valuation_next_fails p H zero Prf.hyp0).impE (rem_zero _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCappedValuation
