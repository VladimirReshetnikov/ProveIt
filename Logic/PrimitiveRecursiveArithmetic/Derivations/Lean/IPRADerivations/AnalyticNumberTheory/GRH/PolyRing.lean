import IPRADerivations.AnalyticNumberTheory.GRH.PolyOps

/-!
# GRH in iPRA, step 23: equality of coefficient words, and the commutative product

Ring identities between polynomials modulo `p` are equalities of words, which are quantifier-free.
They follow from equal coefficients:

* `word_ext`: two words below `p^N` with the same coefficients below `N` are equal. The proof is
  one induction on `t ≤ N`, `a rem p^t = b rem p^t`, through the library's
  `a rem (p^t·p) = p^t·(coefficient t) + a rem p^t` (`Division.div_mod_mul`);
* `pmul_comm`: `a · b = b · a` (`GRH/Convolution.conv_comm`).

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
  rw [ConciseIPRA.PTm.subst_app]
  congr 1
  funext i
  rcases casesFour i with h | h | h | h <;> subst i <;> rfl

theorem shift_four (f : PR 4) (a b c d : PTm k) :
    Syn.shift (app f (four a b c d)) =
      app f (four (Syn.shift a) (Syn.shift b) (Syn.shift c) (Syn.shift d)) :=
  subst_four _ f a b c d

/-- `rem x 1 = 0`. -/
theorem rem_one (x : PTm k) : Γ ⊢[PRAAx] rem x (succ zero) ≐ zero := by
  have h := Prf.andE₂ (div_mod_at (Γ := Γ) (x := x) (.eqRefl (succ zero)))
  exact le_antisymm (Order.le_of_lt_succ h) (zero_le _)

/-! ## Word extensionality -/

/-- Words below `p^N` with equal coefficients below `N` are equal. -/
theorem word_ext {p N a b : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p)
    (ha : Γ ⊢[PRAAx] lt a (pw p N)) (hb : Γ ⊢[PRAAx] lt b (pw p N))
    (hc : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      coef (Syn.shift p) (Syn.shift a) (var 0) ≐ coef (Syn.shift p) (Syn.shift b) (var 0)) :
    Γ ⊢[PRAAx] a ≐ b := by
  let sh : PTm k → PTm (k + 1) := Syn.shift
  let P : Fm PTm (k + 1) := rem (sh a) (pw (sh p) (var 0)) ≐ rem (sh b) (pw (sh p) (var 0))
  have hps : Γ.map Fm.shift ⊢[PRAAx] le (succ zero) (sh p) := Order.shift_one_le hp
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, sh, rem, pw, Fm.subst_eq, subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact (congrAp2 remF (.eqRefl a) (pw_zero p)).eqTrans ((rem_one a).eqTrans
      ((rem_one b).eqSymm.eqTrans (congrAp2 remF (.eqRefl b) (pw_zero p)).eqSymm))
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift N) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, sh, rem, pw, Fm.subst_eq, subst_ap2, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
      Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] rem (sh a) (pw (sh p) (var 0)) ≐ rem (sh b) (pw (sh p) (var 0)) := Prf.hyp1
    have hcΔ : Δ ⊢[PRAAx] coef (sh p) (sh a) (var 0) ≐ coef (sh p) (sh b) (var 0) :=
      hc.weaken (List.cons_subset_cons _ (List.subset_cons_self _ _))
    have hpΔ : Δ ⊢[PRAAx] le (succ zero) (sh p) := hps.wk.wk
    have hP : Δ ⊢[PRAAx] pw (sh p) (var 0) ≐ succ (pred (pw (sh p) (var 0))) :=
      Common.pos_of_one_le (pw_one_le hpΔ _)
    have hpp : Δ ⊢[PRAAx] sh p ≐ succ (pred (sh p)) := Common.pos_of_one_le hpΔ
    have split : ∀ x : PTm (k + 1), Δ ⊢[PRAAx] rem x (pw (sh p) (succ (var 0))) ≐
        pw (sh p) (var 0) * coef (sh p) x (var 0) + rem x (pw (sh p) (var 0)) := fun x =>
      (congrAp2 remF (.eqRefl x) (pw_succ _ _)).eqTrans
        (Prf.andE₂ (Division.div_mod_mul (x := x) hP hpp))
    exact (split (sh a)).eqTrans ((congrAdd (congrMul (.eqRefl _) hcΔ) ih).eqTrans (split (sh b)).eqSymm)
  have h := qfIndAtMost (P := P) (le_refl N) trivial base step
  simp only [P, sh, rem, pw, Fm.subst_eq, subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h
  have hPN : Γ ⊢[PRAAx] pw p N ≐ succ (pred (pw p N)) := Common.pos_of_one_le (pw_one_le hp N)
  exact (Prf.andE₂ (Division.div_mod_of_lt hPN ha)).eqSymm.eqTrans
    (h.eqTrans (Prf.andE₂ (Division.div_mod_of_lt hPN hb)))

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
