import IPRADerivations.Core.SumSplit
import IPRADerivations.Core.CommonLemmas

/-!
# Bounded products

Product counterparts of the sum tools of `Core/SumLemmas`, for `∏_{i<N} f(i, x)`:

* `prod_congr_bounded`: products agree when the bodies agree below the bound (the parameters may
  differ);
* `prod_split_at`: split a bounded product at a cut point;
* `prod_one`: `∏_{i<N} 1 = 1`;
* `prod_const_of`: if `h(i, y) = C` for `i < N`, then `∏_{i<N} h(i, y) = C^N`;
* `prod_pow_le_bound`: multiply pointwise bounds whose powers have a common base;
* `prod_pos_bounded`: a product of positive factors is positive;
* `prod_one_le_bounded`: a product of factors at least one is at least one;
* `prod_zero_of`: a zero factor below the bound makes the product zero;
* `pos_of_eq_succ`, `pos_mul'`: positivity helpers (`a > 0` is written `a = succ (pred a)`).
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm
open ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Positivity helpers -/

theorem pos_of_eq_succ {a c : PTm n} (h : Γ ⊢[PRAAx] a ≐ succ c) : Γ ⊢[PRAAx] a ≐ succ (pred a) :=
  h.eqTrans (congrSucc ((congrPred h).eqTrans (pred_succ c)).eqSymm)

theorem pos_mul' {a b : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] a * b ≐ succ (pred (a * b)) :=
  pos_of_eq_succ (c := pred a * pred b + pred a + pred b)
    ((congrMul ha hb).eqTrans (by ipra_ring))

/-! ## Congruence -/

/-- Products agree when the bodies agree below the bound (with possibly different parameters). -/
theorem prod_congr_bounded (f g : PTm 2) (x y N : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ap2 (prodF f) N x ≐ ap2 (prodF g) N y := by
  let P : Fm PTm (n + 1) :=
    ap2 (prodF f) (var 0) (Syn.shift x) ≐ ap2 (prodF g) (var 0) (Syn.shift y)
  have atBound : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · simpa [P] using (prod_zero (Γ := Γ) f x).eqTrans (prod_zero g y).eqSymm
    · simp only [P, Fm.subst_eq, subst_ap2, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ((prod_succ f (var 0) _).eqTrans (.eqTrans ?_ (prod_succ g (var 0) _).eqSymm))
      exact congrMul Prf.hyp1 (.impE h.allOpen.wk.wk Prf.hyp0)
  simpa [P] using atBound

/-! ## Splitting a product -/

theorem prod_split_base (f : PTm 2) (M x : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF f) (M + zero) x ≐ ap2 (prodF f) M x * ap2 (prodF (offB f)) zero (pairT M x) :=
  (congrAp2 (prodF f) (add_zero M) (.eqRefl x)).eqTrans
    ((congrMul (.eqRefl _) (prod_zero (offB f) _)).eqTrans (Common.mul_one_right _)).eqSymm

theorem prod_split_step (f : PTm 2) {M K x : PTm n}
    (ih : Γ ⊢[PRAAx] ap2 (prodF f) (M + K) x ≐ ap2 (prodF f) M x * ap2 (prodF (offB f)) K (pairT M x)) :
    Γ ⊢[PRAAx] ap2 (prodF f) (M + succ K) x ≐
      ap2 (prodF f) M x * ap2 (prodF (offB f)) (succ K) (pairT M x) := by
  have tail := (prod_succ (Γ := Γ) (offB f) K (pairT M x)).eqTrans
    (congrMul (.eqRefl _) (inst2_offB_pair f K M x))
  exact (congrAp2 (prodF f) (add_succ M K) (.eqRefl x)).eqTrans
    ((prod_succ f (M + K) x).eqTrans ((congrMul ih (.eqRefl _)).eqTrans
      ((mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) tail.eqSymm))))

/-- Variables: `0 = K` (induction), `1 = M`, `2 = x`. -/
private abbrev prodSplitF (f : PTm 2) : Fm PTm 3 :=
  ap2 (prodF f) (var 1 + var 0) (var 2) ≐
    ap2 (prodF f) (var 1) (var 2) * ap2 (prodF (offB f)) (var 0) (pairT (var 1) (var 2))

private theorem prod_split₀ (f : PTm 2) : ([] : List (Fm PTm 3)) ⊢[PRAAx] prodSplitF f := by
  ipra_ind [subst_ap2, subst_pairT]
  · exact prod_split_base f _ _
  · exact prod_split_step f Prf.hyp0

/-- `∏_{i<M+K} f(i, x) = ∏_{i<M} f(i, x) · ∏_{i<K} f(M + i, x)`. -/
theorem prod_split_at (f : PTm 2) (M K x : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF f) (M + K) x ≐ ap2 (prodF f) M x * ap2 (prodF (offB f)) K (pairT M x) := by
  have h := inst (Γ := Γ) (prod_split₀ f) (![K, M, x] : Fin 3 → PTm n)
  simpa using h

/-! ## Constant products -/

/-- If `h(i, y) = C` for `i < N`, then `∏_{i<N} h(i, y) = C^N`. -/
theorem prod_const_of (h : PTm 2) (N C y : PTm n)
    (hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ (inst2 h (var 0) (Syn.shift y) ≐ Syn.shift C))) :
    Γ ⊢[PRAAx] ap2 (prodF h) N y ≐ pw C N :=
  prod_congr_bounded h (var 1) y C N (by simpa [inst2] using hp)

/-- Variables: `0 = N`, `1 = x`. -/
private abbrev prodOneF : Fm PTm 2 := ap2 (prodF (one : PTm 2)) (var 0) (var 1) ≐ one

private theorem prod_one₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] prodOneF := by
  refine (prod_const_of one (var 0) one (var 1) ?_).eqTrans (pw_base_one _)
  simp [inst2, Syn.shift]
  exact .allI (.impI (.eqRefl _))

/-- `∏_{i<N} 1 = 1`. -/
theorem prod_one (N x : PTm n) : Γ ⊢[PRAAx] ap2 (prodF (one : PTm 2)) N x ≐ one := by
  simpa using inst (Γ := Γ) prod_one₀ (![N, x] : Fin 2 → PTm n)

/-- Multiply pointwise bounds, adding the error exponents of the common base `C`. -/
theorem prod_pow_le_bound (f g e : PTm 2) (x y w C M N : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (pw (inst2 f (var 0) (Syn.shift x)) (Syn.shift M))
        (pw (inst2 g (var 0) (Syn.shift y)) (Syn.shift M) * pw (Syn.shift C) (inst2 e (var 0) (Syn.shift w))))) :
    Γ ⊢[PRAAx] le (pw (ap2 (prodF f) N x) M) (pw (ap2 (prodF g) N y) M * pw C (ap2 (sumF e) N w)) := by
  let P : Fm PTm (n + 1) :=
    le (pw (ap2 (prodF f) (var 0) (Syn.shift x)) (Syn.shift M))
      (pw (ap2 (prodF g) (var 0) (Syn.shift y)) (Syn.shift M) *
        pw (Syn.shift C) (ap2 (sumF e) (var 0) (Syn.shift w)))
  suffices hres : Γ ⊢[PRAAx] P.subst (Syn.inst N) by
    simpa only [P, pw, subst_le, PTm.subst_mul, subst_ap2, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using hres
  refine qfIndUpTo (P := P) N (le_QF _ _) ?_ ?_
  · simp only [P, pw, subst_le, PTm.subst_mul, subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    have f0 := (congrAp2 powF (.eqRefl M) (prod_zero (Γ := Γ) f x)).eqTrans (pw_base_one M)
    have g0 := (congrAp2 powF (.eqRefl M) (prod_zero (Γ := Γ) g y)).eqTrans (pw_base_one M)
    have power := (congrAp2 powF (sum_zero (Γ := Γ) e w) (.eqRefl C)).eqTrans (pw_zero C)
    exact le_congr f0.eqSymm ((congrMul g0 power).eqTrans (one_mul _)).eqSymm (le_refl _)
  · simp only [P, pw, subst_le, PTm.subst_mul, subst_ap2, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
    have atSucc (body : PTm 2) (parameter : PTm (n + 1)) :
        Δ ⊢[PRAAx] pw (ap2 (prodF body) (succ (var 0)) parameter) (Syn.shift M) ≐
          pw (ap2 (prodF body) (var 0) parameter) (Syn.shift M) *
            pw (inst2 body (var 0) parameter) (Syn.shift M) :=
      (congrAp2 powF (.eqRefl _) (prod_succ body (var 0) parameter)).eqTrans (pw_mul_bases _ _ _)
    have estep := (congrAp2 powF (sum_succ' (Γ := Δ) e (var 0) (Syn.shift w))
      (.eqRefl (Syn.shift C))).eqTrans (pw_add _ _ _)
    refine le_congr (atSucc f (Syn.shift x)).eqSymm ?_
      (Common.mul_le_mul (Prf.hyp1 (φ := P)) (.impE h.allOpen.wk.wk Prf.hyp0))
    refine .eqTrans ?_ (congrMul (atSucc g (Syn.shift y)).eqSymm estep.eqSymm)
    ipra_ring

/-! ## Positivity -/

/-- A product of positive factors is positive. -/
theorem prod_pos_bounded (f : PTm 2) (x N : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 f (var 0) (Syn.shift x) ≐ succ (pred (inst2 f (var 0) (Syn.shift x)))))) :
    Γ ⊢[PRAAx] ap2 (prodF f) N x ≐ succ (pred (ap2 (prodF f) N x)) := by
  let P : Fm PTm (n + 1) :=
    ap2 (prodF f) (var 0) (Syn.shift x) ≐ succ (pred (ap2 (prodF f) (var 0) (Syn.shift x)))
  have atBound : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · simpa [P] using pos_of_eq_succ (prod_zero (Γ := Γ) f x)
    · simp only [P, Fm.subst_eq, subst_ap2, PTm.subst_pred, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift, ConciseIPRA.PTm.subst_succ]
      refine .impI ?_
      let C := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
      have product := pos_mul' (Prf.hyp1 : C ⊢[PRAAx] P) (.impE h.allOpen.wk.wk Prf.hyp0)
      exact pos_of_eq_succ ((prod_succ f (var 0) _).eqTrans product)
  simpa [P] using atBound

/-- A product of factors at least one is at least one. -/
theorem prod_one_le_bounded (f : PTm 2) (x N : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ le one (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le one (ap2 (prodF f) N x) := by
  refine Common.one_le_of_pos (prod_pos_bounded f x N (.allI (.impI ?_)))
  exact Common.pos_of_one_le (.impE h.allOpen.wk Prf.hyp0)

/-! ## A zero factor -/

theorem zero_step (f : PTm 2) {N i x : PTm n}
    (ih : Γ ⊢[PRAAx] lt i N ⟶ ((inst2 f i x ≐ zero) ⟶ (ap2 (prodF f) N x ≐ zero))) :
    Γ ⊢[PRAAx] lt i (succ N) ⟶ ((inst2 f i x ≐ zero) ⟶ (ap2 (prodF f) (succ N) x ≐ zero)) := by
  refine .impI (.impI (.orE (Order.lt_succ_cases Prf.hyp1) ?_ ?_))
  · exact (prod_succ f N x).eqTrans
      (mul_eq_zero_of_left (Prf.impE (Prf.impE ih.wk.wk.wk Prf.hyp0) Prf.hyp1))
  · exact (prod_succ f N x).eqTrans
      (mul_eq_zero_of_right ((congrInst2 f Prf.hyp0.eqSymm (.eqRefl _)).eqTrans Prf.hyp1))

/-- Variables: `0 = N`, `1 = i`, `2 = x`. -/
private abbrev prodZeroF (f : PTm 2) : Fm PTm 3 :=
  lt (var 1) (var 0) ⟶ ((inst2 f (var 1) (var 2) ≐ zero) ⟶ (ap2 (prodF f) (var 0) (var 2) ≐ zero))

private theorem prod_zero_of₀ (f : PTm 2) : ([] : List (Fm PTm 3)) ⊢[PRAAx] prodZeroF f := by
  ipra_ind (⟨lt_QF _ _, ⟨trivial, trivial⟩⟩) [subst_lt, subst_ap2, subst_inst2]
  · exact .impI (lt_zero_absurd _ Prf.hyp0)
  · exact zero_step f Prf.hyp0

/-- A zero factor below the bound makes the product zero. -/
theorem prod_zero_of (f : PTm 2) {N i x : PTm n} (hi : Γ ⊢[PRAAx] lt i N)
    (hf : Γ ⊢[PRAAx] inst2 f i x ≐ zero) : Γ ⊢[PRAAx] ap2 (prodF f) N x ≐ zero := by
  have h := inst (Γ := Γ) (prod_zero_of₀ f) (![N, i, x] : Fin 3 → PTm n)
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_ap2, subst_inst2, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] at h
  exact Prf.impE (Prf.impE h hi) hf

end LeanProofs.IPRA
