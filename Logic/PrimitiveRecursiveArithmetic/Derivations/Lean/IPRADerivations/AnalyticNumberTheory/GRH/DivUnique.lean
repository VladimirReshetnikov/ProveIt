import IPRADerivations.AnalyticNumberTheory.GRH.DivQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.WordDegree
import IPRADerivations.AnalyticNumberTheory.GRH.PolyAddLaws

/-!
# GRH in iPRA, step 32: uniqueness of division by a monic polynomial

If a dividend has a decomposition `A = R + B · F` with `F = D + X^e` monic, `R` of width `e`
and `B` of width `K`, then long division leaves the remainder `R` (`rem_eq_of_split`).
In particular, a multiple of the divisor leaves remainder `0` (`div_unique`).

The proof compares the quotient and remainder of long division, `Q` and `R₀`, with the
given decomposition. The word operations give `(B − Q) · F = R₀ − R` (`sub_mul_rem`).
By `lt_of_mul_monic`, multiplication by a monic word increases the degree by the degree
of the divisor, with the leading coefficient read by `top_conv`. Since `R₀ − R` has width
`e`, `zero_of_mul_monic_lt` gives `B − Q = 0` and consequently `R₀ = R`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Congruences and small facts -/

theorem four_congr (f : PR 4) {a a' b b' c c' d d' : PTm k} (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b')
    (hc : Γ ⊢[PRAAx] c ≐ c') (hd : Γ ⊢[PRAAx] d ≐ d') :
    Γ ⊢[PRAAx] app f (four a b c d) ≐ app f (four a' b' c' d') := by
  refine congrApp _ (fun i => ?_)
  rcases casesFour i with h | h | h | h <;> subst i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

theorem shf_topGap (p w N : PTm k) :
    Syn.shift (topGap p w N) = topGap (Syn.shift p) (Syn.shift w) (Syn.shift N) := by
  simp only [topGap, Search.mu, Syn.shift, subst_ap2, subst_pairT]

theorem shf_wdeg (p w N : PTm k) :
    Syn.shift (wdeg p w N) = wdeg (Syn.shift p) (Syn.shift w) (Syn.shift N) := by
  simp only [wdeg, sh_monus, shift_succ'', shf_topGap]

theorem deg_above_wdeg {p w N j : PTm k} (hg : Γ ⊢[PRAAx] lt (topGap p w N) N)
    (hj : Γ ⊢[PRAAx] lt (wdeg p w N) j) (hN : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] coef p w j ≐ zero :=
  deg_above (le_congr (Common.monus_succ_of_lt hg).eqSymm (.eqRefl _) hj) hN

/-- Above the degree, every coefficient vanishes. -/
theorem coef_above_wdeg {p u w j : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p)
    (hu : Γ ⊢[PRAAx] lt u (pw p w)) (hg : Γ ⊢[PRAAx] lt (topGap p u w) w)
    (hj : Γ ⊢[PRAAx] lt (wdeg p u w) j) : Γ ⊢[PRAAx] coef p u j ≐ zero :=
  .orE (lt_or_le j w)
    (deg_above_wdeg hg.wk hj.wk Prf.hyp0) (coef_high_zero hp.wk hu.wk Prf.hyp0)

/-- Every remainder of long division is a word of length `d + K`. -/
theorem remAt_lt (p d K D A : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) (hA : Γ ⊢[PRAAx] lt A (pw p (d + K)))
    (u : PTm k) : Γ ⊢[PRAAx] lt (remAt p d K D A u) (pw p (d + K)) := by
  refine .orE (zero_or_succ u) ?_ ?_
  · exact lt_congr ((remAt_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) Prf.hyp0).eqTrans
      (remAt_zero _ _ _ _ _)).eqSymm (.eqRefl _) hA.wk
  · exact lt_congr (remAt_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) Prf.hyp0).eqSymm
      (.eqRefl _) (remAt_succ_lt p d K D A (pred u) hp.wk)

/-! ## Widths of the compiled words -/

theorem shf_rem (x y : PTm k) : Syn.shift (rem x y) = rem (Syn.shift x) (Syn.shift y) := by
  simp only [Syn.shift, rem, subst_ap2]

theorem shf_padd (p N a b : PTm k) :
    Syn.shift (padd p N a b) = padd (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift b) :=
  shift_four addProg p N a b

theorem shf_pneg (p N a : PTm k) :
    Syn.shift (pneg p N a) = pneg (Syn.shift p) (Syn.shift N) (Syn.shift a) := by
  simp only [pneg, psmul, shift_four, sh_monus, shift_succ'', shf_zero]

/-- Below `w`, the coefficients of `X rem p^w` are those of `X`. -/
theorem coef_trunc {p X w i : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hi : Γ ⊢[PRAAx] lt i w) :
    Γ ⊢[PRAAx] coef p (rem X (pw p w)) i ≐ coef p X i := by
  have hW := Common.pos_of_one_le (pw_one_le hp w)
  have hX : Γ ⊢[PRAAx] X ≐ rem X (pw p w) + quo X (pw p w) * pw p w :=
    (Prf.andE₁ (div_mod_at (x := X) hW)).eqTrans ((add_comm _ _).eqTrans (congrAdd (.eqRefl _) (mul_comm _ _)))
  exact (Foundations.RuntimeWordAppend.digit_before p w (rem X (pw p w)) (quo X (pw p w)) i hp hi).eqSymm.eqTrans
    (coef_congr (.eqRefl _) hX.eqSymm (.eqRefl _))

/-- A word below `p^N` whose coefficients at `w ≤ j < N` vanish is below `p^w`. -/
theorem lt_of_high {p X w N : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hX : Γ ⊢[PRAAx] lt X (pw p N))
    (hwN : Γ ⊢[PRAAx] le w N)
    (hc : (le (Syn.shift w) (var 0) :: lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      coef (Syn.shift p) (Syn.shift X) (var 0) ≐ zero) :
    Γ ⊢[PRAAx] lt X (pw p w) := by
  have hW := Common.pos_of_one_le (pw_one_le hp w)
  have hr : Γ ⊢[PRAAx] lt (rem X (pw p w)) (pw p w) := Prf.andE₂ (div_mod_at (x := X) hW)
  have hrN : Γ ⊢[PRAAx] lt (rem X (pw p w)) (pw p N) := lt_of_lt_of_le hr (pw_le_pw_exp hp hwN)
  have he : Γ ⊢[PRAAx] X ≐ rem X (pw p w) := by
    refine word_ext hp hX hrN ?_
    rw [shf_rem, shf_pw]
    have hps : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ zero) (Syn.shift p) :=
      (Order.shift_one_le hp).wk
    refine .orE (lt_or_le (var 0) (Syn.shift w)) ?_ ?_
    · exact (coef_trunc hps.wk Prf.hyp0).eqSymm
    · have hrs : (le (Syn.shift w) (var 0) :: lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
          lt (rem (Syn.shift X) (pw (Syn.shift p) (Syn.shift w))) (pw (Syn.shift p) (Syn.shift w)) :=
        Prf.andE₂ (div_mod_at (Common.pos_of_one_le (pw_one_le hps.wk (Syn.shift w))))
      exact hc.eqTrans (coef_high_zero hps.wk hrs Prf.hyp0).eqSymm
  exact lt_congr he.eqSymm (.eqRefl _) hr

/-- Scalar multiples keep a word below `p^w`, `w ≤ N`. -/
theorem psmul_low {p N c a w : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (ha : Γ ⊢[PRAAx] lt a (pw p w))
    (hw : Γ ⊢[PRAAx] le w N) : Γ ⊢[PRAAx] lt (psmul p N c a) (pw p w) := by
  refine lt_of_high hp (psmul_lt _ _ _ _ hp) hw ?_
  rw [shift_four smulProg p N c a]
  have hps : (le (Syn.shift w) (var 0) :: lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (succ zero) (Syn.shift p) := (Order.shift_one_le hp).wk.wk
  exact (psmul_coef _ _ _ _ hps Prf.hyp1).eqTrans ((congrAp2 remF ((congrMul (.eqRefl _)
    (coef_high_zero hps (shift_lt_pw ha).wk.wk Prf.hyp0)).eqTrans (mul_zero _)) (.eqRefl _)).eqTrans (rem_zero_left hps))

theorem pneg_low {p N a w : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (ha : Γ ⊢[PRAAx] lt a (pw p w))
    (hw : Γ ⊢[PRAAx] le w N) : Γ ⊢[PRAAx] lt (pneg p N a) (pw p w) :=
  psmul_low hp ha hw

/-- Sums keep words below `p^w`, `w ≤ N`. -/
theorem padd_low {p N a b w : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (ha : Γ ⊢[PRAAx] lt a (pw p w))
    (hb : Γ ⊢[PRAAx] lt b (pw p w)) (hw : Γ ⊢[PRAAx] le w N) : Γ ⊢[PRAAx] lt (padd p N a b) (pw p w) := by
  refine lt_of_high hp (padd_lt _ _ _ _ hp) hw ?_
  rw [shf_padd]
  have hps : (le (Syn.shift w) (var 0) :: lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (succ zero) (Syn.shift p) := (Order.shift_one_le hp).wk.wk
  exact (padd_coef _ _ _ _ hps Prf.hyp1).eqTrans ((congrAp2 remF ((congrAdd
    (coef_high_zero hps (shift_lt_pw ha).wk.wk Prf.hyp0) (coef_high_zero hps (shift_lt_pw hb).wk.wk Prf.hyp0)).eqTrans (add_zero _))
    (.eqRefl _)).eqTrans (rem_zero_left hps))

/-- Every remainder of a dividend below `p^{d+K}` lies below `p^d`. -/
theorem rem_lt_low (p d K D A : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) (hA : Γ ⊢[PRAAx] lt A (pw p (d + K))) :
    Γ ⊢[PRAAx] lt (remAt p d K D A K) (pw p d) := by
  refine lt_of_high hp (remAt_lt p d K D A hp hA K) (le_add_right d K) ?_
  rw [shf_remAt]
  simp only [shf_add]
  have hps : (le (Syn.shift d) (var 0) :: lt (var 0) (Syn.shift d + Syn.shift K) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (succ zero) (Syn.shift p) := (Order.shift_one_le hp).wk.wk
  exact rem_final_zero (Syn.shift p) (Syn.shift d) (Syn.shift K) (Syn.shift D) (Syn.shift A) hps Prf.hyp0 Prf.hyp1

/-! ## Leading coefficients of products -/

theorem full_top {p e D : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hD : Γ ⊢[PRAAx] lt D (pw p e)) :
    Γ ⊢[PRAAx] coef p (fullWord p e D) e ≐ succ zero :=
  (full_coef hp2 hD e).eqTrans (monic_top _ _ _)

theorem full_above {p e D j : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hD : Γ ⊢[PRAAx] lt D (pw p e))
    (h : Γ ⊢[PRAAx] lt e j) : Γ ⊢[PRAAx] coef p (fullWord p e D) j ≐ zero :=
  (full_coef hp2 hD j).eqTrans (monic_high h)

/-- `0 · b = 0`. -/
theorem pmul_zero_left (p N b : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) :
    Γ ⊢[PRAAx] pmul p N zero b ≐ zero := by
  refine word_ext hp (pmul_lt _ _ _ _ hp) (zero_lt_pw hp N) ?_
  simp only [pmul, shift_four, shf_zero]
  have hps : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ zero) (Syn.shift p) :=
    (Order.shift_one_le hp).wk
  have hj : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  have hps' := Order.shift_one_le hps
  -- Every term of the convolution has the factor `coef(0, i) = 0`.
  have hc : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      conv (Syn.shift p) zero (Syn.shift b) (var 0) ≐ zero := by
    refine sum_zero_of_all _ _ (.allI ?_) _
    simp only [pack4, shift_pairT, shf_zero]
    exact (conv_term _ _ _ _ _).eqTrans ((congrMul (coef_zero_word hps' _) (.eqRefl _)).eqTrans (zero_mul _))
  refine (pmul_coef _ _ _ _ hps hj).eqTrans ((congrAp2 remF hc (.eqRefl _)).eqTrans ?_)
  exact (rem_zero_left hps).eqTrans (coef_zero_word hps _).eqSymm

/-! ## The top coefficient of a product with a monic polynomial -/

/-- `coef(fst y, snd y, i)`. -/
def cfB : PTm 2 := coef (fstT (var 1)) (sndT (var 1)) (var 0)

theorem cfB_at (i p u : PTm k) : Γ ⊢[PRAAx] inst2 cfB i (pairT p u) ≐ coef p u i := by
  simp only [inst2, cfB, coef, rem, quo, pw, subst_ap2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  exact coef_congr (fst_pair _ _) (snd_pair _ _) (.eqRefl _)

/-- Term `i` of `u · F` at `s + e` is `[s = i] u_i`, when `u` has no coefficient at `i > s`. -/
theorem top_term {p u e D s i : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hD : Γ ⊢[PRAAx] lt D (pw p e))
    (hz : (lt s i :: Γ) ⊢[PRAAx] coef p u i ≐ zero) :
    Γ ⊢[PRAAx] coef p u i * coef p (fullWord p e D) (monus (s + e) i) ≐ eqb s i * coef p u i := by
  refine .orE (eq_or_ne s i) ?_ ?_
  · have he : ((s ≐ i) :: Γ) ⊢[PRAAx] s ≐ i := Prf.hyp0
    have hm : ((s ≐ i) :: Γ) ⊢[PRAAx] monus (s + e) i ≐ e :=
      (congrMonus (congrAdd he (.eqRefl _)) (.eqRefl _)).eqTrans (add_monus' e i)
    refine (congrMul (.eqRefl _) ((coef_congr (.eqRefl _) (.eqRefl _) hm).eqTrans (full_top hp2.wk hD.wk))).eqTrans ?_
    exact (Common.mul_one_right _).eqTrans ((one_mul _).eqSymm.eqTrans (congrMul (eqb_of_eq he).eqSymm (.eqRefl _)))
  · have hne : ((neg (s ≐ i)) :: Γ) ⊢[PRAAx] neg (s ≐ i) := Prf.hyp0
    refine .eqTrans ?_ ((zero_mul _).eqSymm.eqTrans (congrMul (eqb_of_ne hne).eqSymm (.eqRefl _)))
    refine .orE (Order.lt_or_gt_of_ne hne) ?_ ?_
    · -- `s < i`: the coefficient of `u` vanishes.
      exact (congrMul (hz.weaken (List.cons_subset_cons _ (List.subset_cons_self _ _))) (.eqRefl _)).eqTrans
        (zero_mul _)
    · -- `i < s`: the index `(s + e) − i` lies above `e`.
      have hi : ((lt i s) :: (neg (s ≐ i)) :: Γ) ⊢[PRAAx] lt i s := Prf.hyp0
      have e₁ := eq_add_of_le (le_of_lt hi)
      have hm : ((lt i s) :: (neg (s ≐ i)) :: Γ) ⊢[PRAAx] monus (s + e) i ≐ monus s i + e :=
        Common.monus_of_eq (by ipra_lc natEq e₁)
      have h1 := Common.one_le_monus_of_lt i s hi
      have hlt : ((lt i s) :: (neg (s ≐ i)) :: Γ) ⊢[PRAAx] lt e (monus s i + e) := by
        show _ ⊢[PRAAx] le (succ e) (monus s i + e)
        ipra_le sl h1
      exact (congrMul (.eqRefl _) (full_above hp2.wk.wk hD.wk.wk (lt_congr (.eqRefl _) hm.eqSymm hlt))).eqTrans
        (mul_zero _)

/-- `(u · F)_{s+e} = u_s` over the naturals, for `u` with no coefficient strictly between `s` and `N`
and `s + e < N`. -/
theorem top_conv {p u e D s N : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hD : Γ ⊢[PRAAx] lt D (pw p e))
    (hsN : Γ ⊢[PRAAx] lt (s + e) N)
    (hz : Γ ⊢[PRAAx] Fm.all (lt (Syn.shift s) (var 0) ⟶
      (lt (var 0) (Syn.shift N) ⟶ (coef (Syn.shift p) (Syn.shift u) (var 0) ≐ zero)))) :
    Γ ⊢[PRAAx] conv p u (fullWord p e D) (s + e) ≐ coef p u s := by
  have hsNs := Order.shift_lt hsN
  rw [shf_add] at hsNs
  refine (sum_congr_bounded convB (dB cfB) (pack4 p u (fullWord p e D) (s + e)) (pairT s (pairT p u))
    (succ (s + e)) (.allI ?_)).eqTrans
      ((sum_delta cfB (Order.lt_succ_of_le (le_add_right s e))).eqTrans (cfB_at _ _ _))
  simp only [pack4, shift_pairT, shift_succ'', shf_add, shf_fullWord]
  refine .impI ?_
  rw [inst2_dB]
  have hi : (lt (var 0) (succ (Syn.shift s + Syn.shift e)) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) :=
    lt_of_le_of_lt (Order.le_of_lt_succ Prf.hyp0) hsNs.wk
  refine (conv_term _ _ _ _ _).eqTrans ((top_term (shift_two_le hp2).wk (shift_lt_pw hD).wk ?_).eqTrans ?_)
  · exact .impE (.impE hz.allOpen.wk.wk Prf.hyp0) hi.wk
  · exact congrMul (Common.congrEqb (fst_pair _ _).eqSymm (.eqRefl _))
      ((cfB_at _ _ _).eqSymm.eqTrans (congrInst2 cfB (.eqRefl _) (snd_pair _ _).eqSymm))

/-- Multiplication by a monic word copies the leading coefficient to the shifted index. -/
theorem pmul_monic_top {p u e D s N : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hD : Γ ⊢[PRAAx] lt D (pw p e)) (hsN : Γ ⊢[PRAAx] lt (s + e) N)
    (hz : Γ ⊢[PRAAx] Fm.all (lt (Syn.shift s) (var 0) ⟶
      (lt (var 0) (Syn.shift N) ⟶ (coef (Syn.shift p) (Syn.shift u) (var 0) ≐ zero)))) :
    Γ ⊢[PRAAx] coef p (pmul p N u (fullWord p e D)) (s + e) ≐ coef p u s := by
  have hp := le_trans le_one_two hp2
  exact (pmul_coef _ _ _ _ hp hsN).eqTrans
    ((congrAp2 remF (top_conv hp2 hD hsN hz) (.eqRefl _)).eqTrans (rem_rem' _ (Common.pos_of_one_le hp)))

/-- Multiplication by a monic word copies the coefficient at the scanned degree. -/
theorem pmul_monic_top_of_width {p u e D w N : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hD : Γ ⊢[PRAAx] lt D (pw p e)) (hu : Γ ⊢[PRAAx] lt u (pw p w))
    (hg : Γ ⊢[PRAAx] lt (topGap p u w) w) (hsN : Γ ⊢[PRAAx] lt (wdeg p u w + e) N) :
    Γ ⊢[PRAAx] coef p (pmul p N u (fullWord p e D)) (wdeg p u w + e) ≐ coef p u (wdeg p u w) := by
  have hgs := Order.shift_lt hg
  rw [shf_topGap] at hgs
  refine pmul_monic_top hp2 hD hsN (.allI ?_)
  rw [shf_wdeg]
  exact .impI (.impI (coef_above_wdeg (Order.shift_one_le (le_trans le_one_two hp2)).wk.wk
    (shift_lt_pw hu).wk.wk hgs.wk.wk Prf.hyp1))

/-- `Y < p^w`, `w + e ≤ N` and `Y · F < p^{e+v}` give `Y < p^v`, for the monic `F = D + X^e`. -/
theorem lt_of_mul_monic {p e D Y w v N : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hD : Γ ⊢[PRAAx] lt D (pw p e)) (hY : Γ ⊢[PRAAx] lt Y (pw p w)) (hvw : Γ ⊢[PRAAx] le v w)
    (hwN : Γ ⊢[PRAAx] le (w + e) N)
    (hYF : Γ ⊢[PRAAx] lt (pmul p N Y (fullWord p e D)) (pw p (e + v))) :
    Γ ⊢[PRAAx] lt Y (pw p v) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  refine .orE (lt_or_le (topGap p Y w) w) ?_ ?_
  · let Δ : List (Fm PTm k) := lt (topGap p Y w) w :: Γ
    have hg : Δ ⊢[PRAAx] lt (topGap p Y w) w := Prf.hyp0
    have hs : Δ ⊢[PRAAx] lt (wdeg p Y w) v := by
      refine .orE (lt_or_le (wdeg p Y w) v) Prf.hyp0 (.botE _ ?_)
      let C : List (Fm PTm k) := le v (wdeg p Y w) :: Δ
      have hsN : C ⊢[PRAAx] lt (wdeg p Y w + e) N :=
        le_trans (le_congr (succ_add _ _) (.eqRefl _) (add_le_add_right e (deg_lt hg.wk))) hwN.wk.wk
      have hc := pmul_monic_top_of_width hp2.wk.wk hD.wk.wk hY.wk.wk hg.wk hsN
      have hz := coef_high_zero (Γ := C) hp.wk.wk hYF.wk.wk
        (le_congr (add_comm v e) (.eqRefl _) (add_le_add_right e Prf.hyp0))
      exact .impE (deg_top hg.wk) (hc.eqSymm.eqTrans hz)
    refine lt_of_high hp.wk hY.wk hvw.wk ?_
    have hgs := Order.shift_lt hg
    have hss := Order.shift_lt hs
    rw [shf_topGap] at hgs
    rw [shf_wdeg] at hss
    exact coef_above_wdeg (Order.shift_one_le hp.wk).wk.wk (shift_lt_pw hY.wk).wk.wk hgs.wk.wk
      (lt_of_lt_of_le hss.wk.wk Prf.hyp0)
  · exact lt_congr (word_zero_of_gap hp.wk hY.wk Prf.hyp0).eqSymm (.eqRefl _) (zero_lt_pw hp.wk v)

/-- A product of a word with a degree-`e` monic word has width below `e` only if the word is zero. -/
theorem zero_of_mul_monic_lt {p e D Y w N : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hD : Γ ⊢[PRAAx] lt D (pw p e)) (hY : Γ ⊢[PRAAx] lt Y (pw p w))
    (hwN : Γ ⊢[PRAAx] le (w + e) N)
    (hYF : Γ ⊢[PRAAx] lt (pmul p N Y (fullWord p e D)) (pw p e)) : Γ ⊢[PRAAx] Y ≐ zero := by
  have h := lt_of_mul_monic hp2 hD hY (zero_le w) hwN
    (lt_congr (.eqRefl _) (congrAp2 powF (add_zero e).eqSymm (.eqRefl p)) hYF)
  exact le_antisymm (Order.le_of_lt_succ (lt_congr (.eqRefl _) (pw_zero p) h)) (zero_le _)

/-! ## Word algebra -/

/-- `R + X = A` gives `X = A − R`. -/
theorem sub_of_add {p N R X A : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hX : Γ ⊢[PRAAx] lt X (pw p N))
    (h : Γ ⊢[PRAAx] padd p N R X ≐ A) : Γ ⊢[PRAAx] X ≐ padd p N A (pneg p N R) := by
  refine (padd_zero_right _ _ hp hX).eqSymm.eqTrans ?_
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _) (padd_neg p N hp R).eqSymm).eqTrans ?_
  refine (padd_assoc _ _ hp _ _ _).eqSymm.eqTrans ?_
  exact four_congr addProg (.eqRefl _) (.eqRefl _) ((padd_comm _ _ hp _ _).eqTrans h) (.eqRefl _)

/-- `R₀ − R = 0` gives `R₀ = R`. -/
theorem eq_of_sub_zero {p N R₀ R : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p)
    (hR₀ : Γ ⊢[PRAAx] lt R₀ (pw p N)) (hR : Γ ⊢[PRAAx] lt R (pw p N))
    (h : Γ ⊢[PRAAx] padd p N R₀ (pneg p N R) ≐ zero) : Γ ⊢[PRAAx] R₀ ≐ R := by
  have hRz := (padd_comm p N hp _ _).eqTrans (padd_neg p N hp R)
  exact (sub_of_add hp hR₀ ((padd_comm p N hp _ _).eqTrans h)).eqTrans (sub_of_add hp hR hRz).eqSymm

/-- From `R₀ + Q · F = A` and `R + B · F = A`: `(B − Q) · F = R₀ − R`. -/
theorem sub_mul_rem (p N : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) {R₀ R Q B F A : PTm k}
    (h₁ : Γ ⊢[PRAAx] padd p N R₀ (pmul p N Q F) ≐ A) (h₂ : Γ ⊢[PRAAx] padd p N R (pmul p N B F) ≐ A)
    (hR₀ : Γ ⊢[PRAAx] lt R₀ (pw p N)) :
    Γ ⊢[PRAAx] pmul p N (padd p N B (pneg p N Q)) F ≐ padd p N R₀ (pneg p N R) := by
  have hn : Γ ⊢[PRAAx] pmul p N F (pneg p N Q) ≐ pneg p N (pmul p N Q F) :=
    (pmul_comm _ _ _ _ hp).eqTrans (pmul_psmul_left _ _ hp _ _ _)
  have hX : Γ ⊢[PRAAx] pmul p N F B ≐ padd p N A (pneg p N R) :=
    sub_of_add hp (pmul_lt _ _ _ _ hp)
      ((four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _) (pmul_comm _ _ _ _ hp)).eqTrans h₂)
  have hY : Γ ⊢[PRAAx] R₀ ≐ padd p N A (pneg p N (pmul p N Q F)) :=
    sub_of_add hp hR₀ ((padd_comm _ _ hp _ _).eqTrans h₁)
  refine (pmul_comm _ _ _ _ hp).eqTrans ((pmul_add_right _ _ _ _ _ hp).eqTrans ?_)
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) hX hn).eqTrans ?_
  refine (padd_assoc _ _ hp _ _ _).eqTrans ?_
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _) (padd_comm _ _ hp _ _)).eqTrans ?_
  refine (padd_assoc _ _ hp _ _ _).eqSymm.eqTrans ?_
  exact four_congr addProg (.eqRefl _) (.eqRefl _) hY.eqSymm (.eqRefl _)

private theorem padd_zero_left {p N A : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p)
    (hA : Γ ⊢[PRAAx] lt A (pw p N)) : Γ ⊢[PRAAx] padd p N zero A ≐ A :=
  (padd_comm p N hp _ _).eqTrans (padd_zero_right p N hp hA)

/-- From `R + Q · F = A` and `B · F = A`: `(B − Q) · F = R`. -/
theorem sub_mul_eq (p N : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) {R Q F A B : PTm k}
    (hA₁ : Γ ⊢[PRAAx] padd p N R (pmul p N Q F) ≐ A) (hA₂ : Γ ⊢[PRAAx] pmul p N B F ≐ A)
    (hR : Γ ⊢[PRAAx] lt R (pw p N)) :
    Γ ⊢[PRAAx] pmul p N (padd p N B (pneg p N Q)) F ≐ R := by
  have hB := (padd_zero_left hp (pmul_lt p N B F hp)).eqTrans hA₂
  have h0 := (padd_zero_left hp (pneg_lt p N hp zero)).eqSymm.eqTrans (padd_neg p N hp zero)
  exact (sub_mul_rem p N hp hA₁ hB hR).eqTrans
    ((four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _) h0).eqTrans (padd_zero_right p N hp hR))

/-! ## Uniqueness -/

/-- The difference `B − Q` of a cofactor and the quotient of long division. -/
abbrev dvU (p e K D A B : PTm k) : PTm k := padd p (e + K) B (pneg p (e + K) (divQuot p e K D A))

/-- The coefficient of a difference is zero when both input coefficients are zero. -/
theorem sub_coef_zero {p N B Q j : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hj : Γ ⊢[PRAAx] lt j N)
    (hB : Γ ⊢[PRAAx] coef p B j ≐ zero) (hQ : Γ ⊢[PRAAx] coef p Q j ≐ zero) :
    Γ ⊢[PRAAx] coef p (padd p N B (pneg p N Q)) j ≐ zero := by
  have hq : Γ ⊢[PRAAx] coef p (pneg p N Q) j ≐ zero :=
    (psmul_coef p N _ Q hp hj).eqTrans
    ((congrAp2 remF ((congrMul (.eqRefl _) hQ).eqTrans (mul_zero _)) (.eqRefl _)).eqTrans (rem_zero_left hp))
  exact (padd_coef _ _ _ _ hp hj).eqTrans
    ((congrAp2 remF ((congrAdd hB hq).eqTrans (add_zero _)) (.eqRefl _)).eqTrans (rem_zero_left hp))

/-- `B − Q` has no coefficient at or above `K`. -/
theorem sub_high {p N K B Q j : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hB : Γ ⊢[PRAAx] lt B (pw p K))
    (hQ : Γ ⊢[PRAAx] lt Q (pw p K)) (hj₁ : Γ ⊢[PRAAx] le K j) (hj₂ : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] coef p (padd p N B (pneg p N Q)) j ≐ zero :=
  sub_coef_zero hp hj₂ (coef_high_zero hp hB hj₁) (coef_high_zero hp hQ hj₁)

/-- The difference of a cofactor `B < p^K` and the quotient is below `p^K`. -/
theorem cof_sub_lt (p e K D A B : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) (hB : Γ ⊢[PRAAx] lt B (pw p K)) :
    Γ ⊢[PRAAx] lt (padd p (e + K) B (pneg p (e + K) (divQuot p e K D A))) (pw p K) :=
  have hw : Γ ⊢[PRAAx] le K (e + K) := le_add_left K e
  padd_low hp hB (pneg_low hp (quot_lt p e K D A hp) hw) hw

/-- A degree at or above `K` contradicts `sub_high`. -/
theorem high_contra {p N K B Q : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hB : Γ ⊢[PRAAx] lt B (pw p K))
    (hQ : Γ ⊢[PRAAx] lt Q (pw p K))
    (hgN : Γ ⊢[PRAAx] lt (topGap p (padd p N B (pneg p N Q)) N) N)
    (hKs : Γ ⊢[PRAAx] le K (wdeg p (padd p N B (pneg p N Q)) N)) : Γ ⊢[PRAAx] Fm.bot :=
  .impE (deg_top hgN) (sub_high hp hB hQ hKs (deg_lt hgN))

/-- A degree `s < K` puts the nonzero `U_s` at coefficient `s + e` of the remainder. -/
theorem top_contra {p e K D A B : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hD : Γ ⊢[PRAAx] lt D (pw p e))
    (hUF : Γ ⊢[PRAAx] pmul p (e + K) (dvU p e K D A B) (fullWord p e D) ≐ remAt p e K D A K)
    (hgN : Γ ⊢[PRAAx] lt (topGap p (dvU p e K D A B) (e + K)) (e + K))
    (hsK : Γ ⊢[PRAAx] lt (wdeg p (dvU p e K D A B) (e + K)) K) : Γ ⊢[PRAAx] Fm.bot := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hsN : Γ ⊢[PRAAx] lt (wdeg p (dvU p e K D A B) (e + K) + e) (e + K) :=
    le_congr (succ_add _ _) (add_comm _ _) (add_le_add_right e hsK)
  have hc₁ := pmul_monic_top_of_width hp2 hD (padd_lt _ _ _ _ hp) hgN hsN
  have hc₂ : Γ ⊢[PRAAx] coef p (pmul p (e + K) (dvU p e K D A B) (fullWord p e D))
      (wdeg p (dvU p e K D A B) (e + K) + e) ≐ zero :=
    (coef_congr (.eqRefl _) hUF (.eqRefl _)).eqTrans (rem_final_zero p e K D A hp (le_add_left e _) hsN)
  exact .impE (deg_top hgN) (hc₁.eqSymm.eqTrans hc₂)

/-! ## Uniqueness of the remainder -/

/-- `R₀ − R` has no coefficient from `e` on, for the remainder `R₀` and any `R < p^e`. -/
theorem rem_sub_low (p e K D A R : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) (hR : Γ ⊢[PRAAx] lt R (pw p e)) :
    Γ ⊢[PRAAx] lt (padd p (e + K) (remAt p e K D A K) (pneg p (e + K) R)) (pw p e) := by
  refine lt_of_high hp (padd_lt _ _ _ _ hp) (le_add_right e K) ?_
  rw [shf_padd, shf_pneg, shf_remAt]
  simp only [shf_add]
  have hps : (le (Syn.shift e) (var 0) :: lt (var 0) (Syn.shift e + Syn.shift K) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (succ zero) (Syn.shift p) := (Order.shift_one_le hp).wk.wk
  have hj : (le (Syn.shift e) (var 0) :: lt (var 0) (Syn.shift e + Syn.shift K) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (Syn.shift e + Syn.shift K) := Prf.hyp1
  exact sub_coef_zero hps hj (rem_final_zero _ _ _ _ _ hps Prf.hyp0 hj)
    (coef_high_zero hps (shift_lt_pw hR).wk.wk Prf.hyp0)

/-- The remainder is unique: `A = R + B · F` with `R < p^e` and `B < p^K` gives `R_K = R`. -/
theorem rem_eq_of_split (p e K D A B R : PTm k) (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hD : Γ ⊢[PRAAx] lt D (pw p e))
    (hA : Γ ⊢[PRAAx] lt A (pw p (e + K))) (hB : Γ ⊢[PRAAx] lt B (pw p K)) (hR : Γ ⊢[PRAAx] lt R (pw p e))
    (hAB : Γ ⊢[PRAAx] padd p (e + K) R (pmul p (e + K) B (fullWord p e D)) ≐ A) :
    Γ ⊢[PRAAx] remAt p e K D A K ≐ R := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hRN : Γ ⊢[PRAAx] lt R (pw p (e + K)) := lt_of_lt_of_le hR (pw_le_pw_exp hp (le_add_right e K))
  have hR₀ := remAt_lt p e K D A hp hA K
  -- `(B − Q) · F = R₀ − R`, which lies below `p^e`.
  have hUF := sub_mul_rem (p := p) (N := e + K) hp (long_division p e K D A hp2 hD hA) hAB hR₀
  have hU0 := zero_of_mul_monic_lt hp2 hD (cof_sub_lt p e K D A B hp hB)
    (le_congr (.eqRefl _) (add_comm K e) (le_refl _))
    (lt_congr hUF.eqSymm (.eqRefl _) (rem_sub_low p e K D A R hp hR))
  have hLz : Γ ⊢[PRAAx] padd p (e + K) (remAt p e K D A K) (pneg p (e + K) R) ≐ zero :=
    hUF.eqSymm.eqTrans ((four_congr mulProg (.eqRefl _) (.eqRefl _) hU0 (.eqRefl _)).eqTrans
      (pmul_zero_left _ _ _ hp))
  exact eq_of_sub_zero hp hR₀ hRN hLz

/-- Division of a multiple of the monic `F` leaves no remainder. -/
theorem div_unique (p e K D A B : PTm k) (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hD : Γ ⊢[PRAAx] lt D (pw p e))
    (hA : Γ ⊢[PRAAx] lt A (pw p (e + K))) (hB : Γ ⊢[PRAAx] lt B (pw p K))
    (hAB : Γ ⊢[PRAAx] pmul p (e + K) B (fullWord p e D) ≐ A) :
    Γ ⊢[PRAAx] remAt p e K D A K ≐ zero := by
  have hp := le_trans le_one_two hp2
  exact rem_eq_of_split p e K D A B zero hp2 hD hA hB (zero_lt_pw hp e)
    ((padd_zero_left hp (pmul_lt _ _ _ _ hp)).eqTrans hAB)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
