import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.PolyOps
import IPRADerivations.Foundations.FiniteSetExponential

/-!
# GRH in iPRA, step 23: equality of coefficient words, and the commutative product

Ring identities between polynomials modulo `p` are equalities of words, which are quantifier-free.
They follow from equal coefficients:

* `word_ext`: two words below `p^N` with the same coefficients below `N` are equal, since
  `FiniteSetExponential.curry_ev` reconstructs each word from those coefficients;
* `pmul_comm`: `a · b = b · a` (`GRH/Arithmetic/Finite/Convolution.conv_comm`).

The coefficient premise of `word_ext` is stated at the counter `var 0 < N` in the shifted context,
where the operations are read through `shift_four`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

theorem subst_four {m : Nat} (σ : Fin k → PTm m) (f : PR 4) (a b c d : PTm k) :
    Syn.subst σ (app f (four a b c d)) =
      app f (four (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ c) (Syn.subst σ d)) := by
  simp only [three, subst_counter_app, subst_counter_args]

theorem shift_four (f : PR 4) (a b c d : PTm k) :
    Syn.shift (app f (four a b c d)) =
      app f (four (Syn.shift a) (Syn.shift b) (Syn.shift c) (Syn.shift d)) :=
  subst_four _ f a b c d

/-- `rem x 1 = 0`. -/
theorem rem_one (x : PTm k) : Γ ⊢[PRAAx] rem x (succ zero) ≐ zero := by
  have h := Prf.andE₂ (div_mod_at (Γ := Γ) (x := x) (.eqRefl (succ zero)))
  exact le_antisymm (Order.le_of_lt_succ h) (zero_le _)

/-! ## Word extensionality -/

open Foundations.FiniteSetExponential in
/-- Words below `p^N` with equal coefficients below `N` are equal. -/
theorem word_ext {p N a b : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p)
    (ha : Γ ⊢[PRAAx] lt a (pw p N)) (hb : Γ ⊢[PRAAx] lt b (pw p N))
    (hc : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      coef (Syn.shift p) (Syn.shift a) (var 0) ≐ coef (Syn.shift p) (Syn.shift b) (var 0)) :
    Γ ⊢[PRAAx] a ≐ b := by
  have hm := Common.pos_of_one_le hp
  refine (curry_ev hm ha).eqSymm.eqTrans
    ((sum_congr_bounded (cB evT) (cB evT) _ _ N (.allI (.impI ?_))).eqTrans (curry_ev hm hb))
  simp only [shift_pairT]
  let p' := Syn.shift p
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hp' : Δ ⊢[PRAAx] p' ≐ succ (pred p') := Common.pos_of_one_le (Order.shift_one_le hp).wk
  have read (w : PTm (k + 1)) : Δ ⊢[PRAAx]
      inst2 (cB evT) (var 0) (pairT p' (pairT p' w)) ≐ coef p' w (var 0) * pw p' (var 0) :=
    (cB_at evT (var 0) p' (pairT p' w)).eqTrans (congrMul (entry_dB hp' _ _) (.eqRefl _))
  exact (read (Syn.shift a)).eqTrans ((congrMul hc (.eqRefl _)).eqTrans (read (Syn.shift b)).eqSymm)

/-! ## The product is commutative -/

theorem pmul_comm (p N a b : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) :
    Γ ⊢[PRAAx] pmul p N a b ≐ pmul p N b a := by
  refine word_ext hp (pmul_lt p N a b hp) (pmul_lt p N b a hp) ?_
  simp only [pmul, shift_four]
  have hps := (Order.shift_one_le hp).wk (ψ := lt (var 0) (Syn.shift N))
  have hj : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  exact (pmul_coef _ _ _ _ hps hj).eqTrans ((congrAp2 remF (conv_comm _ _ _ _) (.eqRefl _)).eqTrans
    (pmul_coef _ _ _ _ hps hj).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
