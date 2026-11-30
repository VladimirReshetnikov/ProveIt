import IPRADerivations.AnalyticNumberTheory.GRH.WordDigits

/-!
# GRH in iPRA, step 17: algebra of the packet's sums

Coefficient identities of polynomials modulo `p` are identities between packet sums
`Σ_{i < J} body(i)` (`aggAt .total`). This module gives their basic algebra for arbitrary compiled
bodies and environments:

* `agg_sum_congr`: bodies that agree below the bound have equal sums; the two bodies may come from
  different programs;
* `agg_sum_add`: `Σ (b₁ + b₂) = Σ b₁ + Σ b₂` for bodies in the same program;
* `agg_sum_mul_left`: `Σ x · b = x · Σ b` for a factor `x` read from an outer variable;
* `agg_sum_single`: a sum whose terms vanish away from one index `s < J` equals the term at `s`.

Premises about the body at the counter are stated in the shifted context, as in
`GRH/ProductBounds.agg_prod_le`.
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

/-- Sums of bodies that agree below the bound are equal. -/
theorem agg_sum_congr {n₁ n₂ : String} {c₁ c₂ : List String} (b₁ : E (n₁ :: c₁)) (b₂ : E (n₂ :: c₂))
    (w₁ : Fin c₁.length → PTm k) (w₂ : Fin c₂.length → PTm k) (J : PTm k)
    (hf : (lt (var 0) (Syn.shift J) :: Γ.map Fm.shift) ⊢[PRAAx]
      bodyAt b₁ (var 0) (fun l => Syn.shift (w₁ l)) ≐ bodyAt b₂ (var 0) (fun l => Syn.shift (w₂ l))) :
    Γ ⊢[PRAAx] aggAt .total b₁ J w₁ ≐ aggAt .total b₂ J w₂ := by
  let ws₁ : Fin c₁.length → PTm (k + 1) := fun l => Syn.shift (w₁ l)
  let ws₂ : Fin c₂.length → PTm (k + 1) := fun l => Syn.shift (w₂ l)
  let P : Fm PTm (k + 1) := aggAt .total b₁ (var 0) ws₁ ≐ aggAt .total b₂ (var 0) ws₂
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, ws₁, ws₂, aggAt, Fm.subst_eq, subst_cases_app, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift]
    exact (agg_zero_total b₁ w₁).eqTrans (agg_zero_total b₂ w₂).eqSymm
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift J) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, ws₁, ws₂, aggAt, Fm.subst_eq, subst_cases_app, ConciseIPRA.PTm.subst_succ,
      Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    have ih : (lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
        aggAt .total b₁ (var 0) ws₁ ≐ aggAt .total b₂ (var 0) ws₂ := Prf.hyp1
    have hb : (lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
        bodyAt b₁ (var 0) ws₁ ≐ bodyAt b₂ (var 0) ws₂ :=
      hf.weaken (List.cons_subset_cons _ (List.subset_cons_self _ _))
    exact (agg_sum_succ b₁ (var 0) ws₁).eqTrans
      ((congrAdd ih hb).eqTrans (agg_sum_succ b₂ (var 0) ws₂).eqSymm)
  have h := qfIndAtMost (P := P) (le_refl J) trivial base step
  simp only [P, ws₁, ws₂, aggAt, Fm.subst_eq, subst_cases_app, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at h
  exact h

variable {ctx : List String}

/-- `Σ (b₁ + b₂) = Σ b₁ + Σ b₂`. -/
theorem agg_sum_add {name : String} (b₁ b₂ : E (name :: ctx)) (w : Fin ctx.length → PTm k) (J : PTm k) :
    Γ ⊢[PRAAx] aggAt .total (b₁ + b₂) J w ≐ aggAt .total b₁ J w + aggAt .total b₂ J w := by
  let ws : Fin ctx.length → PTm (k + 1) := fun l => Syn.shift (w l)
  let P : Fm PTm (k + 1) :=
    aggAt .total (b₁ + b₂) (var 0) ws ≐ aggAt .total b₁ (var 0) ws + aggAt .total b₂ (var 0) ws
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, ws, aggAt, Fm.subst_eq, PTm.subst_add, subst_cases_app, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift]
    exact (agg_zero_total (b₁ + b₂) w).eqTrans
      ((zero_add zero).eqSymm.eqTrans (congrAdd (agg_zero_total b₁ w) (agg_zero_total b₂ w)).eqSymm)
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift J) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, ws, aggAt, Fm.subst_eq, PTm.subst_add, subst_cases_app, ConciseIPRA.PTm.subst_succ,
      Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    have ih : (lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
        aggAt .total (b₁ + b₂) (var 0) ws ≐ aggAt .total b₁ (var 0) ws + aggAt .total b₂ (var 0) ws :=
      Prf.hyp1
    have e₁ := agg_sum_succ (Γ := lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift) (b₁ + b₂) (var 0) ws
    have e₂ : (lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
        bodyAt (b₁ + b₂) (var 0) ws ≐ bodyAt b₁ (var 0) ws + bodyAt b₂ (var 0) ws :=
      readAdd (.eqRefl _) (.eqRefl _)
    have e₃ := agg_sum_succ (Γ := lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift) b₁ (var 0) ws
    have e₄ := agg_sum_succ (Γ := lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift) b₂ (var 0) ws
    ipra_lc natEq e₁ + natEq e₂ + natEq ih - natEq e₃ - natEq e₄
  have h := qfIndAtMost (P := P) (le_refl J) trivial base step
  simp only [P, ws, aggAt, Fm.subst_eq, PTm.subst_add, subst_cases_app, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at h
  exact h

/-- `Σ x · b = x · Σ b` for a factor read from the outer variable `ix`. -/
theorem agg_sum_mul_left {name : String} (ix : Fin ctx.length) (b : E (name :: ctx))
    (w : Fin ctx.length → PTm k) (J : PTm k) :
    Γ ⊢[PRAAx] aggAt .total (E.var (ctx := name :: ctx) ix.succ * b) J w ≐ w ix * aggAt .total b J w := by
  let ws : Fin ctx.length → PTm (k + 1) := fun l => Syn.shift (w l)
  let P : Fm PTm (k + 1) := aggAt .total (E.var (ctx := name :: ctx) ix.succ * b) (var 0) ws ≐ ws ix * aggAt .total b (var 0) ws
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, ws, aggAt, Fm.subst_eq, PTm.subst_mul, subst_cases_app, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift]
    exact (agg_zero_total _ w).eqTrans
      ((mul_zero (w ix)).eqSymm.eqTrans (congrMul (.eqRefl _) (agg_zero_total b w)).eqSymm)
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift J) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, ws, aggAt, Fm.subst_eq, PTm.subst_mul, subst_cases_app, ConciseIPRA.PTm.subst_succ,
      Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    have ih : (lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
        aggAt .total (E.var (ctx := name :: ctx) ix.succ * b) (var 0) ws ≐ ws ix * aggAt .total b (var 0) ws := Prf.hyp1
    have e₁ := agg_sum_succ (Γ := lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift)
      (E.var (ctx := name :: ctx) ix.succ * b) (var 0) ws
    have e₂ : (lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
        bodyAt (E.var (ctx := name :: ctx) ix.succ * b) (var 0) ws ≐ ws ix * bodyAt b (var 0) ws :=
      readMul (readVar _ _) (.eqRefl _)
    have e₃ := agg_sum_succ (Γ := lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift) b (var 0) ws
    ipra_lc natEq e₁ + natEq e₂ + natEq ih - 𝔞 (ws ix) * natEq e₃
  have h := qfIndAtMost (P := P) (le_refl J) trivial base step
  simp only [P, ws, aggAt, Fm.subst_eq, PTm.subst_mul, subst_cases_app, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at h
  exact h

/-- A sum whose terms vanish away from `s < J` is its term at `s`. -/
theorem agg_sum_single {name : String} (b : E (name :: ctx)) (w : Fin ctx.length → PTm k) {J s : PTm k}
    (hs : Γ ⊢[PRAAx] lt s J)
    (hf : (neg (var 0 ≐ Syn.shift s) :: lt (var 0) (Syn.shift J) :: Γ.map Fm.shift) ⊢[PRAAx]
      bodyAt b (var 0) (fun l => Syn.shift (w l)) ≐ zero) :
    Γ ⊢[PRAAx] aggAt .total b J w ≐ bodyAt b s w := by
  let ws : Fin ctx.length → PTm (k + 1) := fun l => Syn.shift (w l)
  let P : Fm PTm (k + 1) :=
    (le (var 0) (Syn.shift s) ⟶ aggAt .total b (var 0) ws ≐ zero) ⋏
      (lt (Syn.shift s) (var 0) ⟶ aggAt .total b (var 0) ws ≐ bodyAt b (Syn.shift s) ws)
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, ws, aggAt, bodyAt, Fm.subst_and, Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt,
      subst_cases_app, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact .andI (.impI (agg_zero_total b w)) (.impI (lt_zero_absurd _ Prf.hyp0))
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift J) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, ws, aggAt, bodyAt, Fm.subst_and, Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt,
      subst_cases_app, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] P := Prf.hyp1
    have hrec := agg_sum_succ (Γ := Δ) b (var 0) ws
    -- The term at the counter is zero unless the counter is `s`.
    have hzero : (neg (var 0 ≐ Syn.shift s) :: Δ) ⊢[PRAAx] bodyAt b (var 0) ws ≐ zero :=
      hf.weaken (List.cons_subset_cons _ (List.cons_subset_cons _ (List.subset_cons_self _ _)))
    refine .andI (.impI ?_) (.impI ?_)
    · -- `J' + 1 ≤ s`: every term so far vanishes.
      have hle : (le (succ (var 0)) (Syn.shift s) :: Δ) ⊢[PRAAx] le (succ (var 0)) (Syn.shift s) := Prf.hyp0
      have hne : (le (succ (var 0)) (Syn.shift s) :: Δ) ⊢[PRAAx] neg (var 0 ≐ Syn.shift s) :=
        .impI (lt_irrefl _ _ (le_congr (.eqRefl _) (Prf.eqSymm Prf.hyp0) hle.wk))
      have h0 := Prf.impE (.andE₁ ih.wk) (le_trans (le_succ_self _) hle)
      have hz := Prf.impE (Prf.impI (hzero.weaken
        (List.cons_subset_cons _ (List.subset_cons_of_subset _ (List.Subset.refl _))))) hne
      exact hrec.wk.eqTrans ((congrAdd h0 hz).eqTrans (add_zero _))
    · -- `s < J' + 1`: either `s` was passed already or it is the counter.
      have hlt : (lt (Syn.shift s) (succ (var 0)) :: Δ) ⊢[PRAAx] lt (Syn.shift s) (succ (var 0)) := Prf.hyp0
      refine .orE (Order.lt_succ_cases hlt) ?_ ?_
      · have hs' : (lt (Syn.shift s) (var 0) :: lt (Syn.shift s) (succ (var 0)) :: Δ) ⊢[PRAAx]
            lt (Syn.shift s) (var 0) := Prf.hyp0
        have hne : (lt (Syn.shift s) (var 0) :: lt (Syn.shift s) (succ (var 0)) :: Δ) ⊢[PRAAx]
            neg (var 0 ≐ Syn.shift s) :=
          .impI (lt_irrefl _ _ (lt_congr (.eqRefl _) Prf.hyp0 hs'.wk))
        have h1 := Prf.impE (.andE₂ ih.wk.wk) hs'
        have hz := Prf.impE (Prf.impI (hzero.weaken
          (List.cons_subset_cons _ (List.subset_cons_of_subset _ (List.subset_cons_of_subset _
            (List.Subset.refl _)))))) hne
        exact hrec.wk.wk.eqTrans ((congrAdd h1 hz).eqTrans (add_zero _))
      · have he : ((Syn.shift s ≐ var 0) :: lt (Syn.shift s) (succ (var 0)) :: Δ) ⊢[PRAAx]
            Syn.shift s ≐ var 0 := Prf.hyp0
        have h0 := Prf.impE (.andE₁ ih.wk.wk) (le_congr he (.eqRefl _) (le_refl _))
        exact hrec.wk.wk.eqTrans ((congrAdd h0 (bodyAt_congr b ws he).eqSymm).eqTrans (zero_add _))
  have h := qfIndAtMost (P := P) (le_refl J) ⟨⟨trivial, trivial⟩, trivial, trivial⟩ base step
  simp only [P, ws, aggAt, bodyAt, Fm.subst_and, Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt,
    subst_cases_app, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h
  exact .impE (.andE₂ h) hs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
