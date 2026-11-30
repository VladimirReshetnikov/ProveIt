import IPRADerivations.AnalyticNumberTheory.GRH.PolyMonomial
import IPRADerivations.Core.Search

/-!
# GRH in iPRA, step 30: the degree of a coefficient word

Step (c) of the plan for `factorWordBound` normalizes remainders to monic polynomials, which
needs their degree. For a word `w` with `N` coefficients, the library's bounded search
(`Core/Search.mu`) scans the coefficients from the top: `topGap(p, w, N)` is the least `i < N`
with `coef(w, N − 1 − i) ≠ 0` (and `N` if there is none), and

    wdeg(p, w, N) = N ∸ (topGap + 1).

* `deg_top`: if `topGap < N`, the coefficient at `wdeg` is nonzero;
* `deg_above`: the coefficients at `N ∸ topGap ≤ j < N` vanish (so above `wdeg`, and all of
  them when `topGap = N`);
* `deg_lt`: `wdeg < N` when `topGap < N`;
* `word_zero_of_gap`: a word below `p^N` whose `N` coefficients all vanish is `0`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Indicator facts -/

theorem ne_of_eqb_zero {a b : PTm k} (h : Γ ⊢[PRAAx] eqb a b ≐ zero) : Γ ⊢[PRAAx] neg (a ≐ b) :=
  .impI (succ_ne_zero' Fm.bot ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans h.wk))

theorem eq_of_eqb_ne_zero {a b : PTm k} (h : Γ ⊢[PRAAx] neg (eqb a b ≐ zero)) : Γ ⊢[PRAAx] a ≐ b :=
  .orE (eq_or_ne a b) Prf.hyp0 (.botE _ (.impE h.wk (eqb_of_ne Prf.hyp0)))

/-! ## The top gap and the degree -/

/-- `[coef(p, w, N − 1 − i) = 0]`, with `⟨⟨p, w⟩, N⟩` in variable `1`. -/
def topB : PTm 2 :=
  eqb (coef (fstT (fstT (var 1))) (sndT (fstT (var 1))) (monus (sndT (var 1)) (succ (var 0)))) zero

theorem topB_at (p w N i : PTm k) :
    Γ ⊢[PRAAx] inst2 topB i (pairT (pairT p w) N) ≐ eqb (coef p w (monus N (succ i))) zero := by
  simp only [inst2, topB, coef, rem, quo, pw, subst_eqb, PTm.subst_monus, subst_ap2, subst_fstT,
    subst_sndT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hp : Γ ⊢[PRAAx] fstT (fstT (pairT (pairT p w) N)) ≐ p := (congrFstT (fst_pair _ _)).eqTrans (fst_pair _ _)
  have hw : Γ ⊢[PRAAx] sndT (fstT (pairT (pairT p w) N)) ≐ w := (congrSndT (fst_pair _ _)).eqTrans (snd_pair _ _)
  have hN : Γ ⊢[PRAAx] sndT (pairT (pairT p w) N) ≐ N := snd_pair _ _
  exact Common.congrEqb (coef_congr hp hw (congrMonus hN (.eqRefl _))) (.eqRefl _)

/-- The number of vanishing coefficients at the top of `w`, below `N`. -/
abbrev topGap (p w N : PTm k) : PTm k := Search.mu topB N (pairT (pairT p w) N)

/-- The degree of `w`, read below `N`. -/
abbrev wdeg (p w N : PTm k) : PTm k := monus N (succ (topGap p w N))

theorem gap_le (p w N : PTm k) : Γ ⊢[PRAAx] le (topGap p w N) N :=
  Prf.andE₁ (Search.search_spec N zero _)

theorem deg_lt {p w N : PTm k} (h : Γ ⊢[PRAAx] lt (topGap p w N) N) : Γ ⊢[PRAAx] lt (wdeg p w N) N :=
  Common.monus_succ_lt N _ h

/-- The coefficient at the degree is nonzero. -/
theorem deg_top {p w N : PTm k} (h : Γ ⊢[PRAAx] lt (topGap p w N) N) :
    Γ ⊢[PRAAx] neg (coef p w (wdeg p w N) ≐ zero) := by
  have s := Search.search_spec (Γ := Γ) (f := topB) N zero (pairT (pairT p w) N)
  have hz : Γ ⊢[PRAAx] inst2 topB (topGap p w N) (pairT (pairT p w) N) ≐ zero :=
    .impE (Prf.andE₁ (Prf.andE₂ s)) h
  exact ne_of_eqb_zero ((topB_at _ _ _ _).eqSymm.eqTrans hz)

/-- The coefficients at `N ∸ topGap ≤ j < N` vanish. -/
theorem deg_above {p w N j : PTm k} (hj₁ : Γ ⊢[PRAAx] le (monus N (topGap p w N)) j)
    (hj₂ : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] coef p w j ≐ zero := by
  -- The scan index of `j` is `i = N − 1 − j`, which lies below the gap.
  have e₁ := eq_add_of_le hj₂
  have e₂ := Common.le_add_monus (Γ := Γ) N (topGap p w N)
  have hi : Γ ⊢[PRAAx] lt (monus N (succ j)) (topGap p w N) := by
    show Γ ⊢[PRAAx] le (succ (monus N (succ j))) (topGap p w N)
    ipra_le sl e₂ + sl hj₁ with natEq e₁
  have hne := Search.search_minimal (f := topB) (x := pairT (pairT p w) N) hi
  have hb : Γ ⊢[PRAAx] neg (eqb (coef p w (monus N (succ (monus N (succ j))))) zero ≐ zero) :=
    .impI (.impE hne.wk ((topB_at _ _ _ _).eqTrans Prf.hyp0))
  -- `N − 1 − (N − 1 − j) = j`.
  have hr : Γ ⊢[PRAAx] monus N (succ (monus N (succ j))) ≐ j :=
    Common.monus_of_eq (by ipra_lc natEq e₁)
  exact (coef_congr (.eqRefl _) (.eqRefl _) hr.eqSymm).eqTrans (eq_of_eqb_ne_zero hb)

/-- A word below `p^N` with no nonzero coefficient below `N` is `0`. -/
theorem word_zero_of_gap {p w N : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hw : Γ ⊢[PRAAx] lt w (pw p N))
    (h : Γ ⊢[PRAAx] le N (topGap p w N)) : Γ ⊢[PRAAx] w ≐ zero := by
  have h0 : Γ ⊢[PRAAx] lt zero (pw p N) := lt_of_le_of_lt (zero_le w) hw
  refine word_ext hp hw h0 ?_
  have hps := Order.shift_one_le hp
  -- Every coefficient of `w` vanishes, as does every coefficient of `0`.
  have hz : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (monus (Syn.shift N) (topGap (Syn.shift p) (Syn.shift w) (Syn.shift N))) (var 0) := by
    have hg := Order.shift_le h
    have hg' : (Γ.map Fm.shift) ⊢[PRAAx] le (Syn.shift N) (topGap (Syn.shift p) (Syn.shift w) (Syn.shift N)) := by
      simpa only [topGap, Search.mu, Syn.shift, subst_ap2, subst_pairT] using hg
    have hm : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
        monus (Syn.shift N) (topGap (Syn.shift p) (Syn.shift w) (Syn.shift N)) ≐ zero := hg'.wk
    exact le_congr hm.eqSymm (.eqRefl _) (zero_le _)
  have h00 : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt zero (pw (Syn.shift p) zero) :=
    lt_congr (.eqRefl _) (pw_zero _).eqSymm (le_refl _)
  rw [show Syn.shift (zero : PTm k) = zero by simp [Syn.shift]]
  exact (deg_above hz Prf.hyp0).eqTrans (coef_high_zero hps.wk h00 (zero_le _)).eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
