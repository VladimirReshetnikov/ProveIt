import IPRADerivations.AnalyticNumberTheory.GRH.DivQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.WordDegree
import IPRADerivations.AnalyticNumberTheory.GRH.PolyAddLaws

/-!
# GRH in iPRA, step 32: uniqueness of division by a monic polynomial

If the dividend is a multiple of the monic divisor, `A = B · F` with `F = D + X^e` and `B` of
length `K`, then long division leaves the remainder `R_K = 0` (`div_unique`).

The proof is the usual one, by degrees:

* `top_conv`: for a word `u` with no coefficients between `s` and `N`, the convolution
  `u · F` has coefficient `u_s` at `s + e` (the library's delta sum, `Core/Fubini.sum_delta`);
* with `U = B − Q`, the ring laws of `GRH/PolyLaws`, `GRH/PolyAssoc` and `GRH/PolyAddLaws` give
  `U · F = A − Q · F = R` (`sub_mul_eq`);
* if `U ≠ 0`, its degree `s` (`GRH/WordDegree`) is below `K`, and coefficient `s + e` of `R` would
  be `U_s ≠ 0`, although long division clears every coefficient from `e` on
  (`GRH/PolyDivide.rem_final_zero`). So `U = 0` and `R = U · F = 0`.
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

/-- Every remainder of long division is a word of length `d + K`. -/
theorem remAt_lt (p d K D A : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) (hA : Γ ⊢[PRAAx] lt A (pw p (d + K)))
    (u : PTm k) : Γ ⊢[PRAAx] lt (remAt p d K D A u) (pw p (d + K)) := by
  refine .orE (zero_or_succ u) ?_ ?_
  · exact lt_congr ((remAt_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) Prf.hyp0).eqTrans
      (remAt_zero _ _ _ _ _)).eqSymm (.eqRefl _) hA.wk
  · exact lt_congr (remAt_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) Prf.hyp0).eqSymm
      (.eqRefl _) (remAt_succ_lt p d K D A (pred u) hp.wk)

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

/-! ## `(B − Q) · F = R` -/

/-- From `R + Q · F = A` and `B · F = A`: `(B − Q) · F = R`. -/
theorem sub_mul_eq (p N : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) {R Q F A B : PTm k}
    (hA₁ : Γ ⊢[PRAAx] padd p N R (pmul p N Q F) ≐ A) (hA₂ : Γ ⊢[PRAAx] pmul p N B F ≐ A)
    (hR : Γ ⊢[PRAAx] lt R (pw p N)) :
    Γ ⊢[PRAAx] pmul p N (padd p N B (pneg p N Q)) F ≐ R := by
  have hn : Γ ⊢[PRAAx] pmul p N F (pneg p N Q) ≐ pneg p N (pmul p N Q F) :=
    (pmul_comm _ _ _ _ hp).eqTrans (pmul_psmul_left _ _ hp _ _ _)
  refine (pmul_comm _ _ _ _ hp).eqTrans ((pmul_add_right _ _ _ _ _ hp).eqTrans ?_)
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) ((pmul_comm _ _ _ _ hp).eqTrans hA₂) hn).eqTrans ?_
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) hA₁.eqSymm (.eqRefl _)).eqTrans ?_
  refine (padd_assoc _ _ hp _ _ _).eqTrans ?_
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _) (padd_neg _ _ hp _)).eqTrans ?_
  exact padd_zero_right _ _ hp hR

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
  -- Above the degree, below `e + K`, the coefficients of `U` vanish.
  have hz : Γ ⊢[PRAAx] Fm.all (lt (Syn.shift (wdeg p (dvU p e K D A B) (e + K))) (var 0) ⟶
      (lt (var 0) (Syn.shift (e + K)) ⟶
        (coef (Syn.shift p) (Syn.shift (dvU p e K D A B)) (var 0) ≐ zero))) := by
    have hGs := Order.shift_lt hgN
    rw [shf_topGap] at hGs
    refine .allI ?_
    rw [shf_wdeg]
    exact .impI (.impI (deg_above_wdeg hGs.wk.wk Prf.hyp1 Prf.hyp0))
  have hc₁ := pmul_monic_top hp2 hD hsN hz
  have hc₂ : Γ ⊢[PRAAx] coef p (pmul p (e + K) (dvU p e K D A B) (fullWord p e D))
      (wdeg p (dvU p e K D A B) (e + K) + e) ≐ zero :=
    (coef_congr (.eqRefl _) hUF (.eqRefl _)).eqTrans (rem_final_zero p e K D A hp (le_add_left e _) hsN)
  exact .impE (deg_top hgN) (hc₁.eqSymm.eqTrans hc₂)

/-- Division of a multiple of the monic `F` leaves no remainder. -/
theorem div_unique (p e K D A B : PTm k) (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hD : Γ ⊢[PRAAx] lt D (pw p e))
    (hA : Γ ⊢[PRAAx] lt A (pw p (e + K))) (hB : Γ ⊢[PRAAx] lt B (pw p K))
    (hAB : Γ ⊢[PRAAx] pmul p (e + K) B (fullWord p e D) ≐ A) :
    Γ ⊢[PRAAx] remAt p e K D A K ≐ zero := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hQ := quot_lt p e K D A hp
  have hR := remAt_lt p e K D A hp hA K
  have hUF : Γ ⊢[PRAAx] pmul p (e + K) (dvU p e K D A B) (fullWord p e D) ≐ remAt p e K D A K :=
    sub_mul_eq _ _ hp (long_division p e K D A hp2 hD hA) hAB hR
  refine .orE (lt_or_le (topGap p (dvU p e K D A B) (e + K)) (e + K)) ?_ ?_
  · refine .botE _ (.orE (lt_or_le (wdeg p (dvU p e K D A B) (e + K)) K) ?_ ?_)
    · exact top_contra hp2.wk.wk hD.wk.wk hUF.wk.wk Prf.hyp1 Prf.hyp0
    · exact high_contra hp.wk.wk hB.wk.wk hQ.wk.wk Prf.hyp1 Prf.hyp0
  · -- No nonzero coefficient: `B − Q = 0`, so `R = 0 · F = 0`.
    have hU0 : ((le (e + K) (topGap p (dvU p e K D A B) (e + K))) :: Γ) ⊢[PRAAx] dvU p e K D A B ≐ zero :=
      word_zero_of_gap hp.wk (padd_lt _ _ _ _ hp.wk) Prf.hyp0
    exact hUF.wk.eqSymm.eqTrans ((four_congr mulProg (.eqRefl _) (.eqRefl _) hU0 (.eqRefl _)).eqTrans
      (pmul_zero_left _ _ _ hp.wk))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
