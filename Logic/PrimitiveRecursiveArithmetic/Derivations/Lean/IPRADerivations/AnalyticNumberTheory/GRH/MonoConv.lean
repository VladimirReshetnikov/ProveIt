import IPRADerivations.AnalyticNumberTheory.GRH.PolyMonomial

/-!
# GRH in iPRA, step 26: the product with a monomial

Long division subtracts `c · X^s · D`. As a convolution (`mono_conv`): for `c < p` and `s ≤ j`,

    conv(p, c · p^s, D, j) = c · coef(p, D, j − s).

Each term `coef(c p^s, i) · coef(D, j − i)` is `[s = i] · c · coef(D, j − i)` (`GRH/PolyMonomial`), so
the library's delta sum (`Core/Fubini.sum_delta`) collapses the sum. The parameters
`c, p, D, j` are packed into one pair.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- `⟨c, ⟨p, ⟨D, j⟩⟩⟩`. -/
abbrev packM (c p D j : PTm k) : PTm k := pairT c (pairT p (pairT D j))

theorem packM_c (c p D j : PTm k) : Γ ⊢[PRAAx] fstT (packM c p D j) ≐ c := fst_pair _ _
theorem packM_p (c p D j : PTm k) : Γ ⊢[PRAAx] fstT (sndT (packM c p D j)) ≐ p :=
  (congrFstT (snd_pair _ _)).eqTrans (fst_pair _ _)
theorem packM_D (c p D j : PTm k) : Γ ⊢[PRAAx] fstT (sndT (sndT (packM c p D j))) ≐ D :=
  (congrFstT ((congrSndT (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans (fst_pair _ _)
theorem packM_j (c p D j : PTm k) : Γ ⊢[PRAAx] sndT (sndT (sndT (packM c p D j))) ≐ j :=
  (congrSndT ((congrSndT (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans (snd_pair _ _)

/-- `c · coef(p, D, j − i)`. -/
def monoG : PTm 2 :=
  fstT (var 1) * coef (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1)))) (monus (sndT (sndT (sndT (var 1)))) (var 0))

theorem monoG_term (c p D j i : PTm k) :
    Γ ⊢[PRAAx] inst2 monoG i (packM c p D j) ≐ c * coef p D (monus j i) := by
  simp only [inst2, monoG, coef, rem, quo, pw, PTm.subst_mul, PTm.subst_monus, subst_ap2, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  exact congrMul (packM_c _ _ _ _) (coef_congr (packM_p _ _ _ _) (packM_D _ _ _ _)
    (congrMonus (packM_j _ _ _ _) (.eqRefl i)))

/-- One term of the convolution with `c · p^s`, in delta form. -/
theorem mono_term {p c s D j i : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hc : Γ ⊢[PRAAx] lt c p) :
    Γ ⊢[PRAAx] coef p (c * pw p s) i * coef p D (monus j i) ≐ eqb s i * (c * coef p D (monus j i)) := by
  refine .orE (eq_or_ne s i) ?_ ?_
  · have he : ((s ≐ i) :: Γ) ⊢[PRAAx] s ≐ i := Prf.hyp0
    have hm : ((s ≐ i) :: Γ) ⊢[PRAAx] coef p (c * pw p s) i ≐ c :=
      (coef_congr (.eqRefl _) (.eqRefl _) he.eqSymm).eqTrans (mono_coef_at hp.wk hc.wk)
    exact (congrMul hm (.eqRefl _)).eqTrans ((one_mul _).eqSymm.eqTrans
      (congrMul (eqb_of_eq he).eqSymm (.eqRefl _)))
  · have hne : ((neg (s ≐ i)) :: Γ) ⊢[PRAAx] neg (s ≐ i) := Prf.hyp0
    have hm : ((neg (s ≐ i)) :: Γ) ⊢[PRAAx] coef p (c * pw p s) i ≐ zero := by
      refine .orE (Order.lt_or_gt_of_ne hne) ?_ ?_
      · exact mono_coef_above hp.wk.wk hc.wk.wk Prf.hyp0
      · exact mono_coef_below hp.wk.wk Prf.hyp0
    exact (congrMul hm (.eqRefl _)).eqTrans ((zero_mul _).eqTrans
      ((zero_mul _).eqSymm.eqTrans (congrMul (eqb_of_ne hne).eqSymm (.eqRefl _))))

/-- `conv(p, c · p^s, D, j) = c · coef(p, D, j − s)` for `c < p` and `s ≤ j`. -/
theorem mono_conv {p c s D j : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hc : Γ ⊢[PRAAx] lt c p)
    (hs : Γ ⊢[PRAAx] le s j) :
    Γ ⊢[PRAAx] conv p (c * pw p s) D j ≐ c * coef p D (monus j s) := by
  refine (sum_congr_bounded convB (dB monoG) (pack4 p (c * pw p s) D j)
    (pairT s (packM c p D j)) (succ j) (.allI ?_)).eqTrans
      ((sum_delta monoG (Order.lt_succ_of_le hs)).eqTrans (monoG_term c p D j s))
  simp only [pack4, packM, shift_pairT, shift_succ'']
  refine .impI ?_
  let sh : PTm k → PTm (k + 1) := Syn.shift
  have hps : (lt (var 0) (succ (sh j)) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ zero) (sh p) :=
    (Order.shift_one_le hp).wk
  have hcs : (lt (var 0) (succ (sh j)) :: Γ.map Fm.shift) ⊢[PRAAx] lt (sh c) (sh p) :=
    (Order.shift_lt hc).wk
  have hsh : Syn.shift (c * pw p s) = sh c * pw (sh p) (sh s) := by
    simp only [sh, Syn.shift, PTm.subst_mul, pw, subst_ap2]
  rw [hsh, inst2_dB]
  refine (conv_term _ _ _ _ _).eqTrans ((mono_term hps hcs).eqTrans ?_)
  exact congrMul (Common.congrEqb (fst_pair _ _).eqSymm (.eqRefl _))
    ((monoG_term _ _ _ _ _).eqSymm.eqTrans (congrInst2 monoG (.eqRefl _) (snd_pair _ _).eqSymm))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
