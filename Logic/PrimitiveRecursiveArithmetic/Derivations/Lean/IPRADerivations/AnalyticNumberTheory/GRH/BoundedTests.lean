import IPRADerivations.AnalyticNumberTheory.GRH.PolyWords

/-!
# GRH in iPRA, step 13: the packet's bounded tests `allTo` and `anyTo`

The packet's polynomial predicates (`productEquals`, `divides`, `irred`) are bounded universal and
existential tests, compiled as `allTo` (`everyBit`) and `anyTo` (`someBit`) aggregates. This module
gives their logical reading inside iPRA, for any compiled body and environment:

* `all_elim`: if `allTo_{i < J} body(i)` is `1`, then every `body(i)` with `i < J` is positive;
* `all_intro`: if every `body(i)` below `J` is positive, the test is `1`;
* `any_intro`: one positive `body(i)` with `i < J` makes `anyTo_{i < J} body(i)` equal to `1`.

Each is one bounded induction (`Core/BoundedSums.qfIndAtMost`) on the running value, with the
index `i` carried as a shifted parameter. Premises about the body at the counter are stated in the
shifted context, as in `GRH/ProductBounds.agg_prod_le`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-- `sg x = 1` for a positive `x`. -/
theorem sg_of_pos {x : PTm k} (h : Γ ⊢[PRAAx] le (succ zero) x) : Γ ⊢[PRAAx] sg x ≐ succ zero :=
  (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) (Common.pos_of_one_le h))).eqTrans (sg_succ _)

/-- The compiled body at two equal counters. -/
theorem bodyAt_congr {name : String} (body : E (name :: ctx)) {i i' : PTm k}
    (w : Fin ctx.length → PTm k) (h : Γ ⊢[PRAAx] i ≐ i') :
    Γ ⊢[PRAAx] bodyAt body i w ≐ bodyAt body i' w := by
  refine congrApp _ (fun j => ?_)
  refine Fin.cases ?_ (fun l => ?_) j
  · exact h
  · exact .eqRefl _

/-! ## `allTo` -/

/-- If the universal test is `1`, every body below the bound is positive. -/
theorem all_elim {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k) {J i : PTm k}
    (hall : Γ ⊢[PRAAx] aggAt .everyBit body J w ≐ succ zero) (hi : Γ ⊢[PRAAx] lt i J) :
    Γ ⊢[PRAAx] le (succ zero) (bodyAt body i w) := by
  let ws : Fin ctx.length → PTm (k + 1) := fun l => Syn.shift (w l)
  let P : Fm PTm (k + 1) :=
    (aggAt .everyBit body (var 0) ws ≐ succ zero) ⟶
      (lt (Syn.shift i) (var 0) ⟶ le (succ zero) (bodyAt body (Syn.shift i) ws))
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, ws, aggAt, bodyAt, Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt, subst_cases_app,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift]
    exact .impI (.impI (lt_zero_absurd _ Prf.hyp0))
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift J) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, ws, aggAt, bodyAt, Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt, subst_cases_app,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero,
      subst_repl_shift]
    refine .impI (.impI (.impI ?_))
    -- Context: `i' < J' + 1`, `E(J' + 1) = 1`, `J' < J`, `P(J')`.
    let Δ : List (Fm PTm (k + 1)) :=
      lt (Syn.shift i) (succ (var 0)) :: (aggAt .everyBit body (succ (var 0)) ws ≐ succ zero) ::
        lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift
    have hlt : Δ ⊢[PRAAx] lt (Syn.shift i) (succ (var 0)) := Prf.hyp0
    have hE : Δ ⊢[PRAAx] aggAt .everyBit body (succ (var 0)) ws ≐ succ zero := Prf.hyp1
    have ih : Δ ⊢[PRAAx] P := .hyp (by simp [Δ])
    have hrec := (agg_all_succ (Γ := Δ) body (var 0) ws).eqSymm.eqTrans hE
    refine .orE (zero_or_succ (bodyAt body (var 0) ws)) ?_ ?_
    · -- A zero body makes the test `0`, against `E(J' + 1) = 1`.
      have hb : ((bodyAt body (var 0) ws ≐ zero) :: Δ) ⊢[PRAAx] bodyAt body (var 0) ws ≐ zero := Prf.hyp0
      have h0 : ((bodyAt body (var 0) ws ≐ zero) :: Δ) ⊢[PRAAx]
          aggAt .everyBit body (var 0) ws * sg (bodyAt body (var 0) ws) ≐ zero :=
        (congrMul (.eqRefl _) ((congrMonus (.eqRefl _) (congrMonus (.eqRefl _) hb)).eqTrans sg_zero)).eqTrans
          (mul_zero _)
      exact succ_ne_zero' _ (hrec.wk.eqSymm.eqTrans h0)
    · have hb : ((bodyAt body (var 0) ws ≐ succ (pred (bodyAt body (var 0) ws))) :: Δ) ⊢[PRAAx]
          bodyAt body (var 0) ws ≐ succ (pred (bodyAt body (var 0) ws)) := Prf.hyp0
      have hs : ((bodyAt body (var 0) ws ≐ succ (pred (bodyAt body (var 0) ws))) :: Δ) ⊢[PRAAx]
          sg (bodyAt body (var 0) ws) ≐ succ zero :=
        (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) hb)).eqTrans (sg_succ _)
      have hE' : ((bodyAt body (var 0) ws ≐ succ (pred (bodyAt body (var 0) ws))) :: Δ) ⊢[PRAAx]
          aggAt .everyBit body (var 0) ws ≐ succ zero :=
        ((congrMul (.eqRefl _) hs).eqTrans
          ((mul_succ _ _).eqTrans ((congrAdd (mul_zero _) (.eqRefl _)).eqTrans (zero_add _)))).eqSymm.eqTrans
          hrec.wk
      refine .orE (Order.lt_succ_cases hlt.wk) ?_ ?_
      · exact .impE (.impE ih.wk.wk hE'.wk) Prf.hyp0
      · have he : ((Syn.shift i ≐ var 0) ::
            (bodyAt body (var 0) ws ≐ succ (pred (bodyAt body (var 0) ws))) :: Δ) ⊢[PRAAx]
            Syn.shift i ≐ var 0 := Prf.hyp0
        exact le_congr (.eqRefl _) (bodyAt_congr body ws he).eqSymm
          (le_congr (.eqRefl _) hb.wk.eqSymm (Order.succ_le_succ (zero_le _)))
  have h := qfIndAtMost (P := P) (le_refl J) ⟨trivial, trivial, trivial⟩ base step
  simp only [P, ws, aggAt, bodyAt, Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt, subst_cases_app,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at h
  exact .impE (.impE h hall) hi

/-- If every body below the bound is positive, the universal test is `1`. -/
theorem all_intro {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k) (J : PTm k)
    (hf : (lt (var 0) (Syn.shift J) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (succ zero) (bodyAt body (var 0) (fun l => Syn.shift (w l)))) :
    Γ ⊢[PRAAx] aggAt .everyBit body J w ≐ succ zero := by
  let ws : Fin ctx.length → PTm (k + 1) := fun l => Syn.shift (w l)
  let P : Fm PTm (k + 1) := aggAt .everyBit body (var 0) ws ≐ succ zero
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, ws, aggAt, Fm.subst_eq, subst_cases_app, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact agg_zero_everyBit body w
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift J) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, ws, aggAt, Fm.subst_eq, subst_cases_app, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    have ih : (lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
        aggAt .everyBit body (var 0) ws ≐ succ zero := Prf.hyp1
    have hb : (lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
        le (succ zero) (bodyAt body (var 0) ws) :=
      hf.weaken (List.cons_subset_cons _ (List.subset_cons_self _ _))
    exact (agg_all_succ body (var 0) ws).eqTrans
      ((congrMul ih (sg_of_pos hb)).eqTrans (one_mul _))
  have h := qfIndAtMost (P := P) (le_refl J) trivial base step
  simp only [P, ws, aggAt, Fm.subst_eq, subst_cases_app, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h
  exact h

/-! ## `anyTo` -/

/-- One positive body below the bound makes the existential test `1`. -/
theorem any_intro {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k) {J i : PTm k}
    (hi : Γ ⊢[PRAAx] lt i J) (hb : Γ ⊢[PRAAx] le (succ zero) (bodyAt body i w)) :
    Γ ⊢[PRAAx] aggAt .someBit body J w ≐ succ zero := by
  let ws : Fin ctx.length → PTm (k + 1) := fun l => Syn.shift (w l)
  let P : Fm PTm (k + 1) := lt (Syn.shift i) (var 0) ⟶ (aggAt .someBit body (var 0) ws ≐ succ zero)
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, ws, aggAt, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_cases_app,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift]
    exact .impI (lt_zero_absurd _ Prf.hyp0)
  have hbs : Γ.map Fm.shift ⊢[PRAAx] le (succ zero) (bodyAt body (Syn.shift i) ws) := by
    simpa only [Syn.shift, ws, bodyAt, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
      subst_cases_app] using Order.shift_one_le hb
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift J) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, ws, aggAt, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_cases_app,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero,
      subst_repl_shift]
    refine .impI (.impI ?_)
    let Δ : List (Fm PTm (k + 1)) :=
      lt (Syn.shift i) (succ (var 0)) :: lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift
    have hlt : Δ ⊢[PRAAx] lt (Syn.shift i) (succ (var 0)) := Prf.hyp0
    have ih : Δ ⊢[PRAAx] P := .hyp (by simp [Δ])
    have hrec := agg_any_succ (Γ := Δ) body (var 0) ws
    refine hrec.eqTrans (sg_of_pos ?_)
    refine .orE (Order.lt_succ_cases hlt) ?_ ?_
    · -- `i < J'`: the running value is already `1`.
      have h1 := Prf.impE ih.wk (Prf.hyp0 : (lt (Syn.shift i) (var 0) :: Δ) ⊢[PRAAx] lt (Syn.shift i) (var 0))
      exact le_congr (.eqRefl _) (congrAdd h1.eqSymm (.eqRefl _)) (le_add_right _ _)
    · -- `i = J'`: the new body is positive.
      have he : ((Syn.shift i ≐ var 0) :: Δ) ⊢[PRAAx] Syn.shift i ≐ var 0 := Prf.hyp0
      have hb' : ((Syn.shift i ≐ var 0) :: Δ) ⊢[PRAAx] le (succ zero) (bodyAt body (var 0) ws) :=
        le_congr (.eqRefl _) (bodyAt_congr body ws he)
          (hbs.weaken (List.subset_cons_of_subset _ (List.subset_cons_of_subset _
            (List.subset_cons_of_subset _ (List.subset_cons_of_subset _ (List.Subset.refl _))))))
      exact le_trans hb' (le_add_left _ _)
  have h := qfIndAtMost (P := P) (le_refl J) ⟨trivial, trivial⟩ base step
  simp only [P, ws, aggAt, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_cases_app,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at h
  exact .impE h hi

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
