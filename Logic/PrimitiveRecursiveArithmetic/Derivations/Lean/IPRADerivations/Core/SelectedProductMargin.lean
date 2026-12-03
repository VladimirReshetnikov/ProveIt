import IPRADerivations.Core.ProdLemmas

/-!
# Lower bounds for selected factors of a bounded product

Isolate a selected slot of the actual bounded product, then multiply
through the scale factors of the product and the selected slot.
-/

namespace LeanProofs.IPRA

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm
open ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus pred)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A bounded product with each factor at most `B` is at most `B^N`. -/
theorem prod_le_pow_of_bounded (f : PTm 2) (x N B : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (Syn.shift B))) :
    Γ ⊢[PRAAx] le (ap2 (prodF f) N x) (pw B N) := by
  let P : Fm PTm (n + 1) :=
    le (ap2 (prodF f) (var 0) (Syn.shift x)) (pw (Syn.shift B) (var 0))
  suffices hP : Γ ⊢[PRAAx] P.subst (Syn.inst N) by
    simpa only [P, pw, subst_le, subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hP
  refine qfIndUpTo (P := P) N (le_QF _ _) ?_ ?_
  · simpa only [P, pw, subst_le, subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      using le_congr (prod_zero (Γ := Γ) f x).eqSymm (pw_zero B).eqSymm (le_refl one)
  · simp only [P, pw, subst_le, subst_ap2, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    exact le_congr (prod_succ f _ _).eqSymm (pw_succ _ _).eqSymm
      (Common.mul_le_mul (Prf.hyp1 (φ := P)) (.impE h.allOpen.wk.wk Prf.hyp0))

/-- Isolate a live factor and bound the remaining `N - 1` factors by `B`. -/
theorem prod_le_selected_mul_pow_pred (f : PTm 2) (x N B i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hbound : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (Syn.shift B))) :
    Γ ⊢[PRAAx] le (ap2 (prodF f) N x) (inst2 f i x * pw B (pred N)) := by
  let M := succ i
  let K := monus N M
  have splitLength : Γ ⊢[PRAAx] N ≐ M + K := eq_add_of_le hi
  have hpre : Γ ⊢[PRAAx] le (ap2 (prodF f) i x) (pw B i) := by
    refine prod_le_pow_of_bounded f x i B (.allI (.impI ?_))
    exact .impE hbound.allOpen.wk (lt_of_lt_of_le Prf.hyp0 (le_of_lt (Order.shift_lt hi).wk))
  have htail : Γ ⊢[PRAAx] le (ap2 (prodF (offB f)) K (pairT M x)) (pw B K) := by
    refine prod_le_pow_of_bounded (offB f) (pairT M x) K B (.allI (.impI ?_))
    rw [show Syn.shift (pairT M x) = pairT (Syn.shift M) (Syn.shift x) by
      simp only [Syn.shift, subst_pairT]]
    let j : PTm (n + 1) := var 0
    let Δ := lt j (Syn.shift K) :: Γ.map Fm.shift
    have e : Δ ⊢[PRAAx] Syn.shift N ≐ Syn.shift M + Syn.shift K := by
      simpa only [Syn.shift, PTm.subst_add] using (Order.shift_eq splitLength).wk
    have hj : Δ ⊢[PRAAx] lt (Syn.shift M + j) (Syn.shift N) :=
      le_congr (add_succ _ _) e.eqSymm (add_le_add_left (Syn.shift M) Prf.hyp0)
    let index := Syn.shift M + j
    have fixes (A : Fm PTm n) : A.shift.subst (Syn.repl index) = A.shift := by
      simp only [Fm.shift, Fm.subst_subst]
      rfl
    have h := hbound.allOpen.subst (Syn.repl index)
    simp only [List.map_map, Function.comp_def, fixes, Fm.subst_imp, subst_lt, subst_le, subst_inst2,
      Syn.subst_var, Syn.repl_zero, subst_repl_shift] at h
    exact le_congr (inst2_offB_pair f j (Syn.shift M) (Syn.shift x)).eqSymm (.eqRefl _)
      (.impE h.wk hj)
  have split := (congrAp2 (prodF f) splitLength (.eqRefl x)).eqTrans (prod_split_at f M K x)
  have factors := split.eqTrans (congrMul (prod_succ f i x) (.eqRefl _))
  have exponent : Γ ⊢[PRAAx] pred N ≐ i + K :=
    (congrPred (splitLength.eqTrans (succ_add i K))).eqTrans (pred_succ _)
  have combine : Γ ⊢[PRAAx] pw B i * inst2 f i x * pw B K ≐ inst2 f i x * pw B (pred N) := by
    refine (show Γ ⊢[PRAAx] pw B i * inst2 f i x * pw B K ≐
      inst2 f i x * (pw B i * pw B K) from by ipra_ring).eqTrans ?_
    exact congrMul (.eqRefl _) ((pw_add B i K).eqSymm.eqTrans
      (congrAp2 powF exponent.eqSymm (.eqRefl B)))
  exact le_congr factors.eqSymm combine
    (Common.mul_le_mul (Common.mul_le_mul hpre (le_refl (inst2 f i x))) htail)

/-- Transfer a cleared product lower bound to any live factor. The
second cleared inequality can account for the factor's scale or for a
comparison with a factor from a different level. -/
theorem cleared_margin_of_prod (f : PTm 2) (x N B i L D u v W : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hbound : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (Syn.shift B)))
    (hprod : Γ ⊢[PRAAx] le L (D * ap2 (prodF f) N x))
    (hfactor : Γ ⊢[PRAAx] le (u * inst2 f i x) (v * W)) :
    Γ ⊢[PRAAx] le (u * L) ((D * v * pw B (pred N)) * W) := by
  let E := pw B (pred N)
  have hP := prod_le_selected_mul_pow_pred f x N B i hi hbound
  have hL := mul_le_mul_left u (le_trans hprod (mul_le_mul_left D hP))
  exact le_trans hL (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (D * E) hfactor))

end LeanProofs.IPRA
