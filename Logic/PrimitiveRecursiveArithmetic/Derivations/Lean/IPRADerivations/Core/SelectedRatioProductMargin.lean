import IPRADerivations.Core.ProdLemmas

/-!
# Selected-factor margins with independent denominators

A cap on each fraction bounds the prefix and tail around a selected
factor. The product of the other denominators cancels because they
are positive.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem prod_cross_cap (f g : PTm 2) (x N C E : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift E * inst2 f (var 0) (Syn.shift x))
        (Syn.shift C * inst2 g (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le (pw E N * ap2 (prodF f) N x) (pw C N * ap2 (prodF g) N x) := by
  let P : Fm PTm (n + 1) :=
    le (pw (Syn.shift E) (var 0) * ap2 (prodF f) (var 0) (Syn.shift x))
      (pw (Syn.shift C) (var 0) * ap2 (prodF g) (var 0) (Syn.shift x))
  suffices hP : Γ ⊢[PRAAx] P.subst (Syn.inst N) by
    simpa only [P, pw, subst_le, PTm.subst_mul, subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      using hP
  refine qfIndUpTo (P := P) N (le_QF _ _) ?_ ?_
  · have base (F : PTm 2) (B : PTm n) :
        Γ ⊢[PRAAx] pw B zero * ap2 (prodF F) zero x ≐ one :=
      (congrMul (pw_zero B) (prod_zero F x)).eqTrans (one_mul one)
    simpa only [P, pw, subst_le, PTm.subst_mul, subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      using le_congr (base f E).eqSymm (base g C).eqSymm (le_refl one)
  · simp only [P, pw, subst_le, PTm.subst_mul, subst_ap2, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
    have step (F : PTm 2) (B : PTm (n + 1)) :
        Δ ⊢[PRAAx] pw B (succ (var 0)) * ap2 (prodF F) (succ (var 0)) (Syn.shift x) ≐
          (pw B (var 0) * ap2 (prodF F) (var 0) (Syn.shift x)) *
            (B * inst2 F (var 0) (Syn.shift x)) :=
      have prodStep : Δ ⊢[PRAAx] ap2 (prodF F) (succ (var 0)) (Syn.shift x) ≐
          ap2 (prodF F) (var 0) (Syn.shift x) * inst2 F (var 0) (Syn.shift x) :=
        prod_succ F _ _
      (congrMul (pw_succ _ _) prodStep).eqTrans (by ipra_ring)
    exact le_congr (step f (Syn.shift E)).eqSymm (step g (Syn.shift C)).eqSymm
      (Common.mul_le_mul (Prf.hyp1 (φ := P)) (.impE h.allOpen.wk.wk Prf.hyp0))

private theorem at_tail_index (N M K : PTm n) (P : Fm PTm (n + 1))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ P))
    (split : Γ ⊢[PRAAx] N ≐ M + K) :
    (lt (var 0) (Syn.shift K) :: Γ.map Fm.shift) ⊢[PRAAx]
      P.subst (Syn.repl (Syn.shift M + var 0)) := by
  let j : PTm (n + 1) := var 0
  let Δ := lt j (Syn.shift K) :: Γ.map Fm.shift
  have e : Δ ⊢[PRAAx] Syn.shift N ≐ Syn.shift M + Syn.shift K := by
    simpa only [Syn.shift, PTm.subst_add] using (Order.shift_eq split).wk
  have hj : Δ ⊢[PRAAx] lt (Syn.shift M + j) (Syn.shift N) :=
    le_congr (add_succ _ _) e.eqSymm (add_le_add_left (Syn.shift M) Prf.hyp0)
  let index := Syn.shift M + j
  have fixes (A : Fm PTm n) : A.shift.subst (Syn.repl index) = A.shift := by
    simp only [Fm.shift, Fm.subst_subst]
    rfl
  have h := h.allOpen.subst (Syn.repl index)
  simp only [List.map_map, Function.comp_def, fixes, Fm.subst_imp, subst_lt, Syn.subst_var,
    Syn.repl_zero, subst_repl_shift] at h
  exact .impE h.wk hj

/-- If the fractions (f(j)/g(j)) are bounded by (C/E), a cleared
product margin yields the selected factor's cleared margin, paying the
cap for precisely the other slots. Each factor retains its original
denominator in the product and the pointwise bounds. -/
theorem cleared_margin_of_ratio_prod (f g : PTm 2) (x N i C E L D : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hcap : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift E * inst2 f (var 0) (Syn.shift x))
        (Syn.shift C * inst2 g (var 0) (Syn.shift x))))
    (hpos : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le one (inst2 g (var 0) (Syn.shift x))))
    (hprod : Γ ⊢[PRAAx] le (L * ap2 (prodF g) N x) (D * ap2 (prodF f) N x)) :
    Γ ⊢[PRAAx] le (L * pw E (pred N) * inst2 g i x) (D * pw C (pred N) * inst2 f i x) := by
  let M := succ i
  let K := monus N M
  let y := pairT M x
  let P := ap2 (prodF g) i x
  let T := ap2 (prodF (offB g)) K y
  have split : Γ ⊢[PRAAx] N ≐ M + K := eq_add_of_le hi
  have hpre := prod_cross_cap f g x i C E (.allI (.impI (show
      (lt (var 0) (Syn.shift i) :: Γ.map Fm.shift) ⊢[PRAAx] _ from
    .impE hcap.allOpen.wk (lt_of_lt_of_le Prf.hyp0 (le_of_lt (Order.shift_lt hi).wk)))))
  have hprePos : Γ ⊢[PRAAx] le one P := by
    apply prod_one_le_bounded g x i
    exact .allI (.impI (.impE hpos.allOpen.wk (lt_of_lt_of_le Prf.hyp0 (le_of_lt (Order.shift_lt hi).wk))))
  have shiftedPair : Syn.shift y = pairT (Syn.shift M) (Syn.shift x) := by
    simp only [y, Syn.shift, subst_pairT]
  have htail := prod_cross_cap (offB f) (offB g) y K C E (.allI (.impI (by
    have h := at_tail_index N M K _ hcap split
    simp only [subst_le, PTm.subst_mul, subst_inst2, Syn.subst_var, Syn.repl_zero, subst_repl_shift] at h
    rw [shiftedPair]
    exact le_congr (congrMul (.eqRefl _) (inst2_offB_pair f _ _ _).eqSymm)
      (congrMul (.eqRefl _) (inst2_offB_pair g _ _ _).eqSymm) h)))
  have htailPos : Γ ⊢[PRAAx] le one T := by
    apply prod_one_le_bounded
    refine .allI (.impI ?_)
    have h := at_tail_index N M K _ hpos split
    simp only [subst_le, subst_inst2, Syn.subst_var, Syn.repl_zero, subst_repl_shift,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at h
    rw [shiftedPair]
    exact le_congr (.eqRefl _) (inst2_offB_pair g _ _ _).eqSymm h
  have factors (F : PTm 2) : Γ ⊢[PRAAx] ap2 (prodF F) N x ≐
      ap2 (prodF F) i x * inst2 F i x * ap2 (prodF (offB F)) K y :=
    ((congrAp2 (prodF F) split (.eqRefl x)).eqTrans (prod_split_at F M K x)).eqTrans
      (congrMul (prod_succ F i x) (.eqRefl _))
  have exp : Γ ⊢[PRAAx] pred N ≐ i + K :=
    (congrPred (split.eqTrans (succ_add i K))).eqTrans (pred_succ _)
  have rearrange (F : PTm 2) (B : PTm n) : Γ ⊢[PRAAx]
      pw B (pred N) * ap2 (prodF F) N x ≐
        (pw B i * ap2 (prodF F) i x) * (pw B K * ap2 (prodF (offB F)) K y) * inst2 F i x :=
    (congrMul ((congrAp2 powF exp (.eqRefl B)).eqTrans (pw_add B i K)) (factors F)).eqTrans
      (by ipra_ring)
  have cap : Γ ⊢[PRAAx] le (pw E (pred N) * ap2 (prodF f) N x)
      (pw C (pred N) * P * T * inst2 f i x) := by
    have reorder : Γ ⊢[PRAAx] (pw C i * P) * (pw C K * T) * inst2 f i x ≐
        (pw C i * pw C K) * P * T * inst2 f i x := by ipra_ring
    have exponent := (pw_add C i K).eqSymm.eqTrans (congrAp2 powF exp.eqSymm (.eqRefl C))
    exact le_congr (rearrange f E).eqSymm
      (reorder.eqTrans (congrMul (congrMul (congrMul exponent (.eqRefl P)) (.eqRefl T)) (.eqRefl _)))
      (Common.mul_le_mul (Common.mul_le_mul hpre htail) (le_refl _))
  have scaled := le_trans (mul_le_mul_left (pw E (pred N)) hprod)
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left D cap))
  refine Common.mul_cancel_le (c := P * T) (Common.one_le_mul _ _ hprePos htailPos) ?_
  have left : Γ ⊢[PRAAx] (P * T) * (L * pw E (pred N) * inst2 g i x) ≐
      pw E (pred N) * (L * ap2 (prodF g) N x) :=
    (by dsimp only [P,T]; ipra_ring :
      _ ⊢[PRAAx] _ ≐ pw E (pred N) * (L * (P * inst2 g i x * T))).eqTrans
        (congrMul (.eqRefl _) (congrMul (.eqRefl _) (factors g).eqSymm))
  exact le_congr left.eqSymm (by ipra_ring) scaled

end LeanProofs.IPRA
