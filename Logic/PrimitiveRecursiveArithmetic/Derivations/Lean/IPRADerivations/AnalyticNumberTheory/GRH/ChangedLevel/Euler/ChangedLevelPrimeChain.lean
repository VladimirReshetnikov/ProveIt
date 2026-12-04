import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.FactorTrace
import IPRADerivations.Foundations.GuardedTotalization

/-!
# Prime-step modulus chain for a changed level

The existing least-factor trace of the quotient gives the unprocessed
part of the modulus. Quotienting the target modulus by that remainder
gives the current level. Once the trace reaches one, the remaining
edges have multiplier one.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelPrimeChain

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.FactorTrace
  (trT trF tr_zero tr_succ step_pos step_small trace_end trace_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_lpf)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_trans' dvd_self' dvd_le' eq_of_dvd' pos_of_eq_mul)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (lpf prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The multiplier of an edge of the bounded least-factor trace. -/
def edge (m i : PTm n) : PTm n :=
  sel (eqb (trT i m) one) one (lpf (trT i m))

/-- The current modulus after processing the first (i) trace edges. -/
def level (q m i : PTm n) : PTm n := quo (q*m) (trT i m)

ipra_subst edge [sel,subst_lpf,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
ipra_subst level

theorem trace_positive (m i : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le one (trT i m) := by
  refine .orE (zero_or_succ i) ?_ ?_
  · have eq := (congrAp2 trF (Prf.hyp0 : (i ≐ zero) :: Γ ⊢[PRAAx] i ≐ zero) (.eqRefl m)).eqTrans (tr_zero m)
    exact le_congr (.eqRefl _) eq.eqSymm hm.wk
  · have eq := (congrAp2 trF (Prf.hyp0 : (i ≐ succ (pred i)) :: Γ ⊢[PRAAx] i ≐ succ (pred i))
        (.eqRefl m)).eqTrans (tr_succ (pred i) m)
    exact le_congr (.eqRefl _) eq.eqSymm (step_pos _)

theorem trace_edge (m i : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] (edge m i ≐ one ⋎ prime (edge m i)) ⋏ trT (succ i) m*edge m i ≐ trT i m := by
  let x := trT i m
  have hx := trace_positive m i hm
  refine .orE (lt_or_le one x) ?_ ?_
  · let Δ := lt one x :: Γ
    have h : Δ ⊢[PRAAx] le two x := Prf.hyp0
    have nx : Δ ⊢[PRAAx] neg (x ≐ one) := .impI (lt_irrefl one _ (lt_congr (.eqRefl one) Prf.hyp0 Prf.hyp1))
    have e : Δ ⊢[PRAAx] edge m i ≐ lpf x := sel_zero (eqb_of_ne nx)
    have fact := trace_prime h
    exact .andI (.orI₂ (Valuation.prime_congr e.eqSymm fact.andE₁))
      ((congrMul (.eqRefl _) e).eqTrans fact.andE₂)
  · let Δ := le x one :: Γ
    have xone : Δ ⊢[PRAAx] x ≐ one := le_antisymm Prf.hyp0 hx.wk
    have e : Δ ⊢[PRAAx] edge m i ≐ one := sel_one (eqb_of_eq xone)
    have nxt : Δ ⊢[PRAAx] trT (succ i) m ≐ one := (tr_succ i m).eqTrans (step_small Prf.hyp0)
    exact .andI (.orI₁ e) ((congrMul nxt e).eqTrans ((one_mul one).eqTrans xone.eqSymm))

theorem trace_divides (m i : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] dvd (trT i m) m := by
  let sh (z : PTm n) := Syn.shift z
  let Δ := Γ.map Fm.shift
  let P := dvd (trT (var 0) (sh m)) (sh m)
  have hm' : Δ ⊢[PRAAx] le one (sh m) := Order.shift_one_le hm
  suffices goal : Γ ⊢[PRAAx] P.subst (Syn.inst i) by
    simpa only [P,sh,FactorVector.subst_dvd,subst_ap2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using goal
  refine qfIndUpTo (P := P) i (by simp [P,Fm.QF]) ?_ ?_
  · have init := dvd_congr_left (tr_zero (Γ := Γ) m).eqSymm (dvd_self' (Common.pos_of_one_le hm))
    simpa only [P,sh,FactorVector.subst_dvd,subst_ap2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using init
  · refine .impI ?_
    let j : PTm (n+1) := var 0
    let Δj := lt j (sh i) :: P :: Δ
    have prev : Δj ⊢[PRAAx] dvd (trT j (sh m)) (sh m) := Prf.hyp1
    have hmj : Δj ⊢[PRAAx] le one (sh m) := hm'.wk.wk
    have cur := Common.pos_of_one_le (trace_positive (sh m) j hmj)
    have nxt := Common.pos_of_one_le (trace_positive (sh m) (succ j) hmj)
    have step := (trace_edge (sh m) j hmj).andE₂
    have out := dvd_trans' nxt cur (dvd_of_eq' nxt step.eqSymm) prev
    simpa only [P,Δj,j,sh,Δ,FactorVector.subst_dvd,subst_ap2,Syn.subst_var,Syn.repl_zero,subst_repl_shift] using out

theorem level_decomposition (q m i : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] q*m ≐ trT i m*level q m i := by
  let r := trT i m
  have hr := Common.pos_of_one_le (trace_positive m i hm)
  have h := trace_divides m i hm
  exact eq_of_dvd' hr (dvd_congr (mul_comm m q) (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_mul' hr q h))

theorem level_positive (q m i : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le one (level q m i) :=
  Common.one_le_of_pos (pos_of_eq_mul (Common.pos_of_one_le (Common.one_le_mul q m hq hm))
    (level_decomposition q m i hm))

theorem level_divides_target (q m i : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] dvd (level q m i) (q*m) :=
  dvd_of_eq' (Common.pos_of_one_le (level_positive q m i hq hm))
    ((level_decomposition q m i hm).eqTrans (mul_comm _ _))

theorem level_start (q m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] level q m zero ≐ q := by
  have e : Γ ⊢[PRAAx] m*level q m zero ≐ m*q :=
    (congrMul (tr_zero (Γ := Γ) m).eqSymm (.eqRefl _)).eqTrans
      ((level_decomposition q m zero hm).eqSymm.eqTrans (mul_comm q m))
  exact Common.mul_cancel_eq (Common.pos_of_one_le hm) e

theorem level_end (q m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] level q m m ≐ q*m :=
  (((level_decomposition q m m hm).eqTrans (congrMul (trace_end (Common.pos_of_one_le hm)) (.eqRefl _))).eqTrans
    (one_mul _)).eqSymm

/-- Each edge multiplies the level by a prime or by one. -/
theorem level_step (q m i : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] (edge m i ≐ one ⋎ prime (edge m i)) ⋏ level q m (succ i) ≐ level q m i*edge m i := by
  let r := trT (succ i) m
  let A := level q m i
  let d := edge m i
  have edgeEq := trace_edge m i hm
  have e : Γ ⊢[PRAAx] r*level q m (succ i) ≐ r*(A*d) :=
    (level_decomposition q m (succ i) hm).eqSymm.eqTrans
      ((level_decomposition q m i hm).eqTrans
        ((congrMul edgeEq.andE₂.eqSymm (.eqRefl A)).eqTrans (by ipra_ring)))
  exact .andI edgeEq.andE₁ (Common.mul_cancel_eq (Common.pos_of_one_le (trace_positive m (succ i) hm)) e)

theorem edge_positive (m i : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le one (edge m i) := by
  refine .orE (trace_edge m i hm).andE₁ ?_ ?_
  · exact le_congr (.eqRefl _) Prf.hyp0.eqSymm (le_refl one)
  · exact le_trans Common.one_le_two (Prf.andE₁ Prf.hyp0)

theorem edge_divides_target (q m i : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] dvd (edge m i) (q*m) :=
  dvd_trans' (Common.pos_of_one_le (edge_positive m i hm))
    (Common.pos_of_one_le (level_positive q m (succ i) hq hm))
    (dvd_of_eq' (Common.pos_of_one_le (edge_positive m i hm))
      ((level_step q m i hm).andE₂.eqTrans (mul_comm _ _)))
    (level_divides_target q m (succ i) hq hm)

theorem edge_le_target (q m i : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le (edge m i) (q*m) :=
  dvd_le' (Common.pos_of_one_le (edge_positive m i hm)) (edge_divides_target q m i hq hm)
    (Common.pos_of_one_le (Common.one_le_mul q m hq hm))

/-- The literal quotient of positive divisible moduli supplies the
chain bound and both endpoints. -/
theorem quotient_endpoints (q Q : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hd : Γ ⊢[PRAAx] dvd q Q) :
    let m := quo Q q
    Γ ⊢[PRAAx] le one m ⋏ (level q m zero ≐ q ⋏ level q m m ≐ Q) := by
  let m := quo Q q
  have eq := eq_of_dvd' hq hd
  have hm := Common.one_le_of_pos (pos_of_eq_mul hQ eq)
  exact .andI hm (.andI (level_start q m hm) ((level_end q m hm).eqTrans eq.eqSymm))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelPrimeChain
