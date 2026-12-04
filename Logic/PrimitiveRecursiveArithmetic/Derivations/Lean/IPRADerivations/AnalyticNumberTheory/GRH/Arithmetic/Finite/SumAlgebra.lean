import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.WordDigits

/-!
# GRH in iPRA, step 17: algebra of the packet's sums

Coefficient identities of polynomials modulo `p` are identities between packet sums
`Σ_{i < J} body(i)` (`aggAt .total`). This module gives their basic algebra for arbitrary compiled
bodies and environments:

* `agg_sum_eq_of_rec`: a total is determined by its initial value and increments;
* `agg_sum_congr`: bodies that agree below the bound have equal sums; the two bodies may come from
  different programs;
* `agg_sum_add`: `Σ (b₁ + b₂) = Σ b₁ + Σ b₂` for bodies in the same program;
* `agg_sum_mul_left`: `Σ x · b = x · Σ b` for a factor `x` read from an outer variable;
* `agg_eq_sum`: a packet sum agrees with a library sum with the same terms;
* `agg_sum_single`: a sum whose terms vanish away from one index `s < J` equals the term at `s`.

Premises about the body at the counter are stated in the shifted context, as in
`GRH/Primes/Bounds/ProductBounds.agg_prod_le`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

variable {ctx : List String}

/-- Any recurrence with initial value zero and increments given by the body reads the same sum. -/
theorem agg_sum_eq_of_rec {name : String} (b : E (name :: ctx)) (w : Fin ctx.length → PTm k)
    (J : PTm k) (s : PTm (k + 1))
    (h0 : Γ ⊢[PRAAx] Syn.subst (Syn.inst zero) s ≐ zero)
    (hs : (lt (var 0) (Syn.shift J) :: Γ.map Fm.shift) ⊢[PRAAx]
      Syn.subst (Syn.repl (succ (var 0))) s ≐ s + bodyAt b (var 0) (fun i => Syn.shift (w i))) :
    Γ ⊢[PRAAx] aggAt .total b J w ≐ Syn.subst (Syn.inst J) s := by
  let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
  let P : Fm PTm (k + 1) := aggAt .total b (var 0) ws ≐ s
  have h : Γ ⊢[PRAAx] P.subst (Syn.inst J) := by
    refine qfIndUpTo J trivial ?_ ?_
    · simpa only [P, ws, Fm.subst_eq, subst_aggAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
        (agg_zero_total b w).eqTrans h0.eqSymm
    · simp only [P, ws, Fm.subst_eq, subst_aggAt, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ((agg_sum_succ b (var 0) ws).eqTrans ?_)
      exact (congrAdd Prf.hyp1 (.eqRefl _)).eqTrans
        (hs.weaken (List.cons_subset_cons _ (List.subset_cons_self _ _))).eqSymm
  simpa only [P, ws, Fm.subst_eq, subst_aggAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h

/-- Sums of bodies that agree below the bound are equal. -/
theorem agg_sum_congr {n₁ n₂ : String} {c₁ c₂ : List String} (b₁ : E (n₁ :: c₁)) (b₂ : E (n₂ :: c₂))
    (w₁ : Fin c₁.length → PTm k) (w₂ : Fin c₂.length → PTm k) (J : PTm k)
    (hf : (lt (var 0) (Syn.shift J) :: Γ.map Fm.shift) ⊢[PRAAx]
      bodyAt b₁ (var 0) (fun l => Syn.shift (w₁ l)) ≐ bodyAt b₂ (var 0) (fun l => Syn.shift (w₂ l))) :
    Γ ⊢[PRAAx] aggAt .total b₁ J w₁ ≐ aggAt .total b₂ J w₂ := by
  let ws₂ : Fin c₂.length → PTm (k + 1) := fun i => Syn.shift (w₂ i)
  simpa only [ws₂, subst_aggAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
    agg_sum_eq_of_rec b₁ w₁ J (aggAt .total b₂ (var 0) ws₂)
      (by simpa only [ws₂, subst_aggAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
        agg_zero_total b₂ w₂)
      (by
        simp only [ws₂, subst_aggAt, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
        exact (agg_sum_succ b₂ _ _).eqTrans (congrAdd (.eqRefl _) hf.eqSymm))

/-- `Σ (b₁ + b₂) = Σ b₁ + Σ b₂`. -/
theorem agg_sum_add {name : String} (b₁ b₂ : E (name :: ctx)) (w : Fin ctx.length → PTm k) (J : PTm k) :
    Γ ⊢[PRAAx] aggAt .total (b₁ + b₂) J w ≐ aggAt .total b₁ J w + aggAt .total b₂ J w := by
  let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
  simpa only [ws, PTm.subst_add, subst_aggAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
    agg_sum_eq_of_rec (b₁ + b₂) w J (aggAt .total b₁ (var 0) ws + aggAt .total b₂ (var 0) ws)
      (by
        simp only [ws, PTm.subst_add, subst_aggAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
        exact (congrAdd (agg_zero_total b₁ w) (agg_zero_total b₂ w)).eqTrans (add_zero _))
      (by
        simp only [ws, PTm.subst_add, subst_aggAt, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
        refine (congrAdd (agg_sum_succ b₁ _ _) (agg_sum_succ b₂ _ _)).eqTrans ?_
        refine .eqTrans ?_ (congrAdd (.eqRefl _) (readAdd (.eqRefl _) (.eqRefl _)).eqSymm)
        ipra_ring)

/-- `Σ x · b = x · Σ b` for a factor read from the outer variable `ix`. -/
theorem agg_sum_mul_left {name : String} (ix : Fin ctx.length) (b : E (name :: ctx))
    (w : Fin ctx.length → PTm k) (J : PTm k) :
    Γ ⊢[PRAAx] aggAt .total (E.var (ctx := name :: ctx) ix.succ * b) J w ≐ w ix * aggAt .total b J w := by
  let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
  simpa only [ws, PTm.subst_mul, subst_aggAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
    agg_sum_eq_of_rec (E.var (ctx := name :: ctx) ix.succ * b) w J (ws ix * aggAt .total b (var 0) ws)
      (by
        simp only [ws, PTm.subst_mul, subst_aggAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
        exact (congrMul (.eqRefl _) (agg_zero_total b w)).eqTrans (mul_zero _))
      (by
        simp only [ws, PTm.subst_mul, subst_aggAt, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
        exact (congrMul (.eqRefl _) (agg_sum_succ b _ _)).eqTrans
          ((mul_add _ _ _).eqTrans
            (congrAdd (.eqRefl _) (readMul (readVar (ctx := name :: ctx) ix.succ (Fin.cases (var 0) ws)) (.eqRefl _)).eqSymm)))

/-- A packet sum and a library sum with the same terms below the bound are equal. -/
theorem agg_eq_sum {name : String} (body : E (name :: ctx)) (g : PTm 2) (w : Fin ctx.length → PTm k)
    (x J : PTm k)
    (hf : (lt (var 0) (Syn.shift J) :: Γ.map Fm.shift) ⊢[PRAAx]
      bodyAt body (var 0) (fun l => Syn.shift (w l)) ≐ inst2 g (var 0) (Syn.shift x)) :
    Γ ⊢[PRAAx] aggAt .total body J w ≐ ap2 (sumF g) J x := by
  simpa only [subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
    agg_sum_eq_of_rec body w J (ap2 (sumF g) (var 0) (Syn.shift x))
      (by simpa only [subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using sum_zero g x)
      (by
        simp only [subst_ap2, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
        exact (sum_succ' g _ _).eqTrans (congrAdd (.eqRefl _) hf.eqSymm))

/-- A sum whose terms vanish away from `s < J` is its term at `s`. -/
theorem agg_sum_single {name : String} (b : E (name :: ctx)) (w : Fin ctx.length → PTm k) {J s : PTm k}
    (hs : Γ ⊢[PRAAx] lt s J)
    (hf : (neg (var 0 ≐ Syn.shift s) :: lt (var 0) (Syn.shift J) :: Γ.map Fm.shift) ⊢[PRAAx]
      bodyAt b (var 0) (fun l => Syn.shift (w l)) ≐ zero) :
    Γ ⊢[PRAAx] aggAt .total b J w ≐ bodyAt b s w := by
  let x := bodyAt b s w
  let q := Syn.shift s
  let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
  let S := leBit (succ q) (var 0) * Syn.shift x
  have res := agg_sum_eq_of_rec (Γ := Γ) b w J S
    (by
      simp only [S, q, leBit, PTm.subst_monus, PTm.subst_mul, ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact mul_eq_zero_of_left (leBit_of_lt (Order.succ_le_succ (zero_le s))))
    (by
      simp only [S, q, leBit, PTm.subst_monus, PTm.subst_mul, ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      rw [show Syn.shift x = bodyAt b q ws from subst_bodyAt _ _ _ _]
      let Δ := lt (var 0) (Syn.shift J) :: Γ.map Fm.shift
      let i : PTm (k + 1) := var 0
      refine .orE (lt_or_le q i) ?_ ?_
      · have h : (lt q i :: Δ) ⊢[PRAAx] lt q i := Prf.hyp0
        have hz := Prf.impE (Prf.impI hf).wk
          (.impI (.impE (Common.ne_of_lt h.wk) Prf.hyp0.eqSymm))
        exact (mul_eq_of_left_one (leBit_of_le (le_trans h (le_succ_self _)))).eqTrans
          ((congrAdd (mul_eq_of_left_one (leBit_of_le h)) hz).eqTrans (add_zero _)).eqSymm
      · refine .orE (lt_or_eq_of_le (Γ := le i q :: Δ) Prf.hyp0) ?_ ?_
        · have h : (lt i q :: le i q :: Δ) ⊢[PRAAx] lt i q := Prf.hyp0
          have hz := Prf.impE (Prf.impI hf).wk.wk (Common.ne_of_lt h)
          exact (mul_eq_zero_of_left (leBit_of_lt (Order.succ_le_succ h))).eqTrans
            ((congrAdd (mul_eq_zero_of_left (leBit_of_lt (lt_of_lt_of_le h (le_succ_self _)))) hz).eqTrans
              (add_zero _)).eqSymm
        · have he : ((i ≐ q) :: le i q :: Δ) ⊢[PRAAx] i ≐ q := Prf.hyp0
          have h0 : ((i ≐ q) :: le i q :: Δ) ⊢[PRAAx] leBit (succ q) i ≐ zero :=
            leBit_of_lt (Order.lt_succ_of_le Prf.hyp1)
          have h1 := leBit_of_le (le_congr (.eqRefl _) (congrSucc he).eqSymm (le_refl (succ q)))
          exact (mul_eq_of_left_one h1).eqTrans
            ((congrAdd (mul_eq_zero_of_left h0) (bodyAt_congr b ws he)).eqTrans (zero_add _)).eqSymm)
  simp only [S, q, leBit, PTm.subst_monus, PTm.subst_mul, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at res
  exact res.eqTrans (mul_eq_of_left_one (leBit_of_le hs))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
