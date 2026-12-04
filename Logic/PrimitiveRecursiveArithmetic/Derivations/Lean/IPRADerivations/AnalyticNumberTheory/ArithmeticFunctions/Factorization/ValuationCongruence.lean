import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd

/-!
# The exact precision needed to transfer a nonzero prime valuation

For a positive natural x compare remainders modulo p^(v_p(x)+1).
The first v_p(x) powers divide both inputs. The next power fails to
divide both, so the second input is positive and has the same valuation.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ValuationCongruence

open_ipra
open Valuation (val pw_pos' val_dvd val_not_dvd)
open ValuationAdd (le_val_of_dvd dvd_of_le_val)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cutoff (p x : PTm n) : PTm n := pw p (succ (val p x))
ipra_subst cutoff [FactorVector.subst_val]

theorem cutoff_positive (p x : PTm n) (h₂ : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] cutoff p x ≐ succ (pred (cutoff p x)) :=
  pw_pos' (Common.pos_of_two_le h₂) _

theorem valuation_from_remainder (p x y : PTm n)
    (h₂ : Γ ⊢[PRAAx] le two p) (hx : Γ ⊢[PRAAx] x ≐ succ (pred x))
    (h : Γ ⊢[PRAAx] rem y (cutoff p x) ≐ rem x (cutoff p x)) :
    Γ ⊢[PRAAx] (y ≐ succ (pred y)) ⋏ (val p y ≐ val p x) := by
  let d := pw p (val p x)
  let M := cutoff p x
  have hm : Γ ⊢[PRAAx] M ≐ succ (pred M) := cutoff_positive p x h₂
  have hd : Γ ⊢[PRAAx] d ≐ succ (pred d) := pw_pos' (Common.pos_of_two_le h₂) _
  have fac : Γ ⊢[PRAAx] M ≐ d*p := pw_succ _ _
  have r : Γ ⊢[PRAAx] rem y d ≐ rem x d :=
    (Division.rem_rem_of_mul (x := y) hd hm fac).eqSymm.eqTrans
      ((congrAp2 remF h (.eqRefl d)).eqTrans (Division.rem_rem_of_mul (x := x) hd hm fac))
  have hy : Γ ⊢[PRAAx] neg (dvd M y) :=
    .impI (.impE (val_not_dvd h₂ hx).wk (h.wk.eqSymm.eqTrans Prf.hyp0))
  have pos : Γ ⊢[PRAAx] y ≐ succ (pred y) := by
    refine .orE (zero_or_succ y) ?_ Prf.hyp0
    have e : (y ≐ zero) :: Γ ⊢[PRAAx] rem y M ≐ zero :=
      (congrAp2 remF Prf.hyp0 (.eqRefl M)).eqTrans (rem_zero M)
    exact .botE _ (.impE hy.wk e)
  have below := le_val_of_dvd h₂ pos (r.eqTrans (val_dvd (p := p) (m := x)))
  have above : Γ ⊢[PRAAx] le (val p y) (val p x) :=
    .orE (lt_or_le (val p x) (val p y))
      (.botE _ (.impE hy.wk (dvd_of_le_val h₂.wk Prf.hyp0))) Prf.hyp0
  exact .andI pos (le_antisymm above below)

theorem valuation_from_remainder_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (le two (var 0) ⟶ var 1 ≐ succ (pred (var 1)) ⟶
      rem (var 2) (cutoff (var 0) (var 1)) ≐ rem (var 1) (cutoff (var 0) (var 1)) ⟶
      (var 2 ≐ succ (pred (var 2))) ⋏ (val (var 0) (var 2) ≐ val (var 0) (var 1))) :=
  closeUniv 3 (.impI (.impI (.impI (valuation_from_remainder _ _ _ Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.AnalyticNumberTheory.ValuationCongruence
