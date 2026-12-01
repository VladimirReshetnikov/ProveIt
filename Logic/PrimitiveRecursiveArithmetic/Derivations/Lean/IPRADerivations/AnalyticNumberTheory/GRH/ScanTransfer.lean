import IPRADerivations.AnalyticNumberTheory.GRH.InverseSearch

/-!
# GRH in iPRA, step 39: passing a later label through a removed factor

Step (d) of the plan for `factorWordBound` scans the accepted irreducible labels and divides
each one out of a residual `R`. Its local step is the transfer of the report (formal chapter,
`frm:budget-peel`): if two distinct accepted irreducible labels `G = (g, b)` and `L = (e, a)`
both divide the residual `R = (r, Dr)`, then `L` divides the quotient `R / G`, read with the
packet's own quotient word (`divides_transfer`). With the Bézout rows `U · G + V · L = 1` of
step (c) (`GRH/InverseSearch.bezout_rows`) and `R = G · Q = L · W`,

    Q = (U · G + V · L) · Q = U · L · W + V · L · Q = L · (U · W + V · Q).

The cofactor `T = U · W + V · Q` is monic of degree `deg Q − e` (`GRH/InverseStep.cofactor_full`),
so the packet's divisor bit for `L` on `Q` is `1` (`GRH/PacketDivides.divides_of_word`).

The supporting facts:
* `conv_full_high`, `pmul_full_low`: a product of monic words of degrees `g` and `h` has no
  coefficient above `g + h`;
* `pmul_shrink`: a product below `p^M` is the same word at the widths `N ≥ M` and `M` (this moves
  the packet's factorizations, read at width `r + 1`, to a common width);
* `deg_le_of_mul`: a monic product `Y · F = W̃` forces `deg F ≤ deg W̃`;
* `bezV_lt`: the second Bézout row is below `p^{g+1}`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Products of monic words -/

/-- The convolution of monic words of degrees `g` and `h` vanishes above `g + h`. -/
theorem conv_full_high {p g A h B j : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hA : Γ ⊢[PRAAx] lt A (pw p g)) (hB : Γ ⊢[PRAAx] lt B (pw p h)) (hj : Γ ⊢[PRAAx] lt (g + h) j) :
    Γ ⊢[PRAAx] conv p (fullWord p g A) (fullWord p h B) j ≐ zero := by
  refine sum_zero_of_bounded convB (pack4 p (fullWord p g A) (fullWord p h B) j) (succ j) (.allI ?_)
  simp only [pack4, shift_pairT, shift_succ'', shf_fullWord]
  refine .impI ((conv_term _ _ _ _ _).eqTrans ?_)
  let Δ : List (Fm PTm (k + 1)) := lt (var 0) (succ (Syn.shift j)) :: Γ.map Fm.shift
  have hp2s : Δ ⊢[PRAAx] le (num 2) (Syn.shift p) := (shift_two_le hp2).wk
  have hAs : Δ ⊢[PRAAx] lt (Syn.shift A) (pw (Syn.shift p) (Syn.shift g)) := (shift_lt_pw hA).wk
  have hBs : Δ ⊢[PRAAx] lt (Syn.shift B) (pw (Syn.shift p) (Syn.shift h)) := (shift_lt_pw hB).wk
  have hjs := Order.shift_lt hj
  rw [shf_add] at hjs
  refine .orE (lt_or_le (Syn.shift g) (var 0)) ?_ ?_
  · -- `g < i`: the coefficient of the first word vanishes.
    exact (congrMul (full_above hp2s.wk hAs.wk Prf.hyp0) (.eqRefl _)).eqTrans (zero_mul _)
  · -- `i ≤ g`: then `j − i > h` and the coefficient of the second word vanishes.
    let Δ' : List (Fm PTm (k + 1)) := le (var 0) (Syn.shift g) :: Δ
    have hi : Δ' ⊢[PRAAx] le (var 0) (Syn.shift g) := Prf.hyp0
    have e₁ := eq_add_of_le (hjs.wk.wk : Δ' ⊢[PRAAx] lt (Syn.shift g + Syn.shift h) (Syn.shift j))
    have e₂ := eq_add_of_le hi
    have hm : Δ' ⊢[PRAAx] monus (Syn.shift j) (var 0) ≐
        succ (Syn.shift h) + (monus (Syn.shift g) (var 0) +
          monus (Syn.shift j) (succ (Syn.shift g + Syn.shift h))) :=
      Common.monus_of_eq (by ipra_lc natEq e₁ + natEq e₂)
    have hv : Δ' ⊢[PRAAx] lt (Syn.shift h) (monus (Syn.shift j) (var 0)) :=
      le_congr (.eqRefl _) hm.eqSymm (le_add_right _ _)
    exact (congrMul (.eqRefl _) (full_above hp2s.wk hBs.wk hv)).eqTrans (mul_zero _)

/-- A product of monic words of degrees `g`, `h` with `g + h ≤ d < N` is below `p^{d+1}`. -/
theorem pmul_full_low {p N g A h B d : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hA : Γ ⊢[PRAAx] lt A (pw p g)) (hB : Γ ⊢[PRAAx] lt B (pw p h)) (hd : Γ ⊢[PRAAx] le (g + h) d)
    (hdN : Γ ⊢[PRAAx] lt d N) :
    Γ ⊢[PRAAx] lt (pmul p N (fullWord p g A) (fullWord p h B)) (pw p (succ d)) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  refine lt_of_high hp (pmul_lt _ _ _ _ hp) hdN ?_
  rw [shf_pmul, shf_fullWord, shf_fullWord, shift_succ'']
  let Δ : List (Fm PTm (k + 1)) :=
    le (succ (Syn.shift d)) (var 0) :: lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hps : Δ ⊢[PRAAx] le (succ zero) (Syn.shift p) := (Order.shift_one_le hp).wk.wk
  have hp2s : Δ ⊢[PRAAx] le (num 2) (Syn.shift p) := (shift_two_le hp2).wk.wk
  have hds := Order.shift_le hd
  rw [shf_add] at hds
  have hj : Δ ⊢[PRAAx] lt (Syn.shift g + Syn.shift h) (var 0) :=
    lt_of_le_of_lt hds.wk.wk (Prf.hyp0 : Δ ⊢[PRAAx] lt (Syn.shift d) (var 0))
  exact (pmul_coef _ _ _ _ hps Prf.hyp1).eqTrans
    ((congrAp2 remF (conv_full_high hp2s (shift_lt_pw hA).wk.wk (shift_lt_pw hB).wk.wk hj) (.eqRefl _)).eqTrans
      (rem_zero_left hps))

/-- A product below `p^M`, `M ≤ N`, is the same word at the widths `N` and `M`. -/
theorem pmul_shrink {p N M a b : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hMN : Γ ⊢[PRAAx] le M N)
    (hX : Γ ⊢[PRAAx] lt (pmul p N a b) (pw p M)) : Γ ⊢[PRAAx] pmul p N a b ≐ pmul p M a b := by
  refine word_ext hp hX (pmul_lt _ _ _ _ hp) ?_
  simp only [pmul, shift_four]
  have hps : (lt (var 0) (Syn.shift M) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ zero) (Syn.shift p) :=
    (Order.shift_one_le hp).wk
  have hjN : (lt (var 0) (Syn.shift M) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) :=
    lt_of_lt_of_le Prf.hyp0 (Order.shift_le hMN).wk
  exact (pmul_coef _ _ _ _ hps hjN).eqTrans (pmul_coef _ _ _ _ hps Prf.hyp0).eqSymm

/-- `Y · F = W̃` with `F = Dd + X^e`, `W̃ = Wd + X^d` monic, `Y < p^w`, `w + e ≤ N`, `d < N`, forces
`e ≤ d`. -/
theorem deg_le_of_mul {p N e Dd Y w d Wd : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hDd : Γ ⊢[PRAAx] lt Dd (pw p e)) (hY : Γ ⊢[PRAAx] lt Y (pw p w)) (hwN : Γ ⊢[PRAAx] le (w + e) N)
    (hWd : Γ ⊢[PRAAx] lt Wd (pw p d))
    (hYF : Γ ⊢[PRAAx] pmul p N Y (fullWord p e Dd) ≐ fullWord p d Wd) :
    Γ ⊢[PRAAx] le e d := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  refine .orE (lt_or_le d e) ?_ Prf.hyp0
  refine .botE _ ?_
  let Δ : List (Fm PTm k) := lt d e :: Γ
  have hde : Δ ⊢[PRAAx] le (succ d) (e + zero) := le_congr (.eqRefl _) (add_zero e).eqSymm Prf.hyp0
  have hlt : Δ ⊢[PRAAx] lt (pmul p N Y (fullWord p e Dd)) (pw p (e + zero)) :=
    lt_congr hYF.wk.eqSymm (.eqRefl _) (lt_of_lt_of_le (full_lt hp2.wk hWd.wk) (pw_le_pw_exp hp.wk hde))
  -- So `Y < p^0`, `Y = 0`, and `W̃ = 0`, against its top coefficient `1`.
  have hY1 := lt_of_mul_monic hp2.wk hDd.wk hY.wk (zero_le w) hwN.wk hlt
  have hY0 : Δ ⊢[PRAAx] Y ≐ zero :=
    le_antisymm (Order.le_of_lt_succ (lt_congr (.eqRefl _) (pw_zero p) hY1)) (zero_le _)
  have hW0 : Δ ⊢[PRAAx] fullWord p d Wd ≐ zero :=
    hYF.wk.eqSymm.eqTrans ((four_congr mulProg (.eqRefl _) (.eqRefl _) hY0 (.eqRefl _)).eqTrans
      (pmul_zero_left _ _ _ hp.wk))
  exact succ_ne_zero' _ ((full_top hp2.wk hWd.wk).eqSymm.eqTrans
    ((coef_congr (.eqRefl _) hW0 (.eqRefl _)).eqTrans (coef_zero_word hp.wk _)))

/-! ## The size of the second Bézout row -/

theorem bezV_lt {p N e Dh g Dg : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hDh : Γ ⊢[PRAAx] lt Dh (pw p e))
    (hDg : Γ ⊢[PRAAx] lt Dg (pw p g)) (hU : Γ ⊢[PRAAx] lt (bezU p N e Dh g Dg) (pw p e))
    (hN : Γ ⊢[PRAAx] le (e + succ g) N) :
    Γ ⊢[PRAAx] lt (bezV p N e Dh g Dg) (pw p (succ g)) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have heN : Γ ⊢[PRAAx] le e N := le_trans (le_add_right e (succ g)) hN
  have hgN : Γ ⊢[PRAAx] le (succ g) N := le_trans (le_add_left (succ g) e) hN
  have hUG : Γ ⊢[PRAAx] lt (pmul p N (bezU p N e Dh g Dg) (fullWord p g Dg)) (pw p (e + succ g)) :=
    pmul_low hp hU (full_lt hp2 hDg) hN
  exact pneg_low hp (qmod_small hp2 hDh heN hN hUG) hgN

/-! ## The transfer -/

/-- Distinct accepted irreducible labels `G = (g, b)` and `L = (e, a)` dividing `R = (r, Dr)` at a
prime `p`: then `L` divides the packet's quotient `R / G`. Any `N ≥ 3(r + 1)` serves as the
working width. -/
theorem divides_transfer {p N e a g b r Dr : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p))
    (ha : Γ ⊢[PRAAx] lt a (pw p e)) (hb : Γ ⊢[PRAAx] lt b (pw p g)) (hDr : Γ ⊢[PRAAx] lt Dr (pw p r))
    (he1 : Γ ⊢[PRAAx] le (succ zero) e)
    (hirrL : Γ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p e a)))
    (hirrG : Γ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p g b)))
    (hdist : Γ ⊢[PRAAx] neg ((e ≐ g) ⋏ (a ≐ b)))
    (hdivG : Γ ⊢[PRAAx] app PacketPolynomial.divides (five p g b r Dr) ≐ succ zero)
    (hdivL : Γ ⊢[PRAAx] app PacketPolynomial.divides (five p e a r Dr) ≐ succ zero)
    (hN : Γ ⊢[PRAAx] le (succ r + succ r + succ r) N) :
    Γ ⊢[PRAAx] app PacketPolynomial.divides (five p e a (monus r g) (quotWord (five p g b r Dr))) ≐
      succ zero := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  -- The two factorizations of `R̃`, at width `r + 1`.
  have wG := word_of_divides hp2 hb hDr hdivG
  have wL := word_of_divides hp2 ha hDr hdivL
  have hgr : Γ ⊢[PRAAx] le g r := Prf.andE₁ wG
  have her : Γ ⊢[PRAAx] le e r := Prf.andE₁ wL
  have hQ : Γ ⊢[PRAAx] lt (quotWord (five p g b r Dr)) (pw p (monus r g)) := Prf.andE₁ (Prf.andE₂ wG)
  have hW : Γ ⊢[PRAAx] lt (quotWord (five p e a r Dr)) (pw p (monus r e)) := Prf.andE₁ (Prf.andE₂ wL)
  have hGQ₁ := Prf.andE₂ (Prf.andE₂ wG)
  have hLW₁ := Prf.andE₂ (Prf.andE₂ wL)
  -- Widths.
  have hSN : Γ ⊢[PRAAx] le (succ r) N := by ipra_le sl hN + 2 * 𝔞 r + 2
  have hrN : Γ ⊢[PRAAx] lt r N := hSN
  have hSS : Γ ⊢[PRAAx] le (succ r + succ r) N := by ipra_le sl hN + 𝔞 r + 1
  have hNb : Γ ⊢[PRAAx] le (e + succ e + succ g) N := by ipra_le sl hN + 2 * sl her + sl hgr + 1
  have hwN : Γ ⊢[PRAAx] le (succ r + succ r + e) N := by ipra_le sl hN + sl her + 1
  have hdN : Γ ⊢[PRAAx] lt (monus r g) N := lt_of_le_of_lt (Common.monus_le_self r g) hrN
  have hrS : Γ ⊢[PRAAx] le r (succ r) := le_succ_self r
  -- Monic words and their sizes.
  have hQS : Γ ⊢[PRAAx] lt (fullWord p (monus r g) (quotWord (five p g b r Dr))) (pw p (succ r)) :=
    lt_of_lt_of_le (full_lt hp2 hQ) (pw_le_pw_exp hp (Order.succ_le_succ (Common.monus_le_self r g)))
  have hWS : Γ ⊢[PRAAx] lt (fullWord p (monus r e) (quotWord (five p e a r Dr))) (pw p (succ r)) :=
    lt_of_lt_of_le (full_lt hp2 hW) (pw_le_pw_exp hp (Order.succ_le_succ (Common.monus_le_self r e)))
  have hQN : Γ ⊢[PRAAx] lt (fullWord p (monus r g) (quotWord (five p g b r Dr))) (pw p N) :=
    lt_of_lt_of_le hQS (pw_le_pw_exp hp hSN)
  -- The factorizations at width `N`.
  have hgd : Γ ⊢[PRAAx] le (g + monus r g) r := le_congr (.eqRefl _) (eq_add_of_le hgr).eqSymm (le_refl _)
  have hed' : Γ ⊢[PRAAx] le (e + monus r e) r := le_congr (.eqRefl _) (eq_add_of_le her).eqSymm (le_refl _)
  have hGQ : Γ ⊢[PRAAx] pmul p N (fullWord p g b) (fullWord p (monus r g) (quotWord (five p g b r Dr))) ≐
      fullWord p r Dr :=
    (pmul_shrink hp hSN (pmul_full_low hp2 hb hQ hgd hrN)).eqTrans hGQ₁
  have hLW : Γ ⊢[PRAAx] pmul p N (fullWord p e a) (fullWord p (monus r e) (quotWord (five p e a r Dr))) ≐
      fullWord p r Dr :=
    (pmul_shrink hp hSN (pmul_full_low hp2 ha hW hed' hrN)).eqTrans hLW₁
  -- The Bézout rows for `L` and `G`.
  obtain ⟨hB, hU⟩ := bezout_rows hp2 hpc ha hb hNb he1 hirrL hirrG hdist
  have heg : Γ ⊢[PRAAx] le (e + succ g) N := by ipra_le sl hNb + 𝔞 e + 1
  have hV := bezV_lt hp2 ha hb hU heg
  have hUS : Γ ⊢[PRAAx] lt (bezU p N e a g b) (pw p (succ r)) :=
    lt_of_lt_of_le hU (pw_le_pw_exp hp (le_trans her hrS))
  have hVS : Γ ⊢[PRAAx] lt (bezV p N e a g b) (pw p (succ r)) :=
    lt_of_lt_of_le hV (pw_le_pw_exp hp (Order.succ_le_succ hgr))
  -- `Q = L · T` with `T = U · W + V · Q`.
  have hLT : Γ ⊢[PRAAx] pmul p N (fullWord p e a)
      (padd p N (pmul p N (bezU p N e a g b) (fullWord p (monus r e) (quotWord (five p e a r Dr))))
        (pmul p N (bezV p N e a g b) (fullWord p (monus r g) (quotWord (five p g b r Dr))))) ≐
      fullWord p (monus r g) (quotWord (five p g b r Dr)) := by
    have c₁ := (pmul_one_left p N _ hp2 hQN).eqSymm
    have c₂ := four_congr mulProg (.eqRefl p) (.eqRefl N) hB.eqSymm
      (.eqRefl (fullWord p (monus r g) (quotWord (five p g b r Dr))))
    have c₃ := pmul_add_left p N hp (pmul p N (bezU p N e a g b) (fullWord p g b))
      (pmul p N (bezV p N e a g b) (fullWord p e a)) (fullWord p (monus r g) (quotWord (five p g b r Dr)))
    have c₄ : Γ ⊢[PRAAx] pmul p N (pmul p N (bezU p N e a g b) (fullWord p g b))
        (fullWord p (monus r g) (quotWord (five p g b r Dr))) ≐
        pmul p N (fullWord p e a) (pmul p N (bezU p N e a g b)
          (fullWord p (monus r e) (quotWord (five p e a r Dr)))) :=
      (pmul_assoc _ _ _ _ _ hp).eqTrans
        ((four_congr mulProg (.eqRefl _) (.eqRefl _) (.eqRefl _) (hGQ.eqTrans hLW.eqSymm)).eqTrans
          ((pmul_assoc _ _ _ _ _ hp).eqSymm.eqTrans
            ((four_congr mulProg (.eqRefl _) (.eqRefl _) (pmul_comm _ _ _ _ hp) (.eqRefl _)).eqTrans
              (pmul_assoc _ _ _ _ _ hp))))
    have c₅ : Γ ⊢[PRAAx] pmul p N (pmul p N (bezV p N e a g b) (fullWord p e a))
        (fullWord p (monus r g) (quotWord (five p g b r Dr))) ≐
        pmul p N (fullWord p e a) (pmul p N (bezV p N e a g b)
          (fullWord p (monus r g) (quotWord (five p g b r Dr)))) :=
      (four_congr mulProg (.eqRefl _) (.eqRefl _) (pmul_comm _ _ _ _ hp) (.eqRefl _)).eqTrans
        (pmul_assoc _ _ _ _ _ hp)
    have c₆ := (pmul_add_right p N (fullWord p e a)
      (pmul p N (bezU p N e a g b) (fullWord p (monus r e) (quotWord (five p e a r Dr))))
      (pmul p N (bezV p N e a g b) (fullWord p (monus r g) (quotWord (five p g b r Dr)))) hp).eqSymm
    exact (c₁.eqTrans (c₂.eqTrans (c₃.eqTrans
      ((four_congr addProg (.eqRefl _) (.eqRefl _) c₄ c₅).eqTrans c₆)))).eqSymm
  -- The cofactor is below `p^{2(r+1)}`.
  have hT : Γ ⊢[PRAAx] lt
      (padd p N (pmul p N (bezU p N e a g b) (fullWord p (monus r e) (quotWord (five p e a r Dr))))
        (pmul p N (bezV p N e a g b) (fullWord p (monus r g) (quotWord (five p g b r Dr)))))
      (pw p (succ r + succ r)) :=
    padd_low hp (pmul_low hp hUS hWS hSS) (pmul_low hp hVS hQS hSS) hSS
  have hTL := (pmul_comm _ _ _ _ hp).eqTrans hLT
  -- `e ≤ deg Q`, and the cofactor is monic of degree `deg Q − e`.
  have hed := deg_le_of_mul hp2 ha hT hwN hQ hTL
  have hvw : Γ ⊢[PRAAx] le (succ (monus (monus r g) e)) (succ r + succ r) :=
    le_trans (Order.succ_le_succ (le_trans (Common.monus_le_self _ _) (Common.monus_le_self r g)))
      (le_add_right (succ r) (succ r))
  have hTfull := cofactor_full hp2 ha hQ hed hdN hT hwN hvw hTL
  exact divides_of_word hp2 ha (rem_pw_lt hp) hQ hed hdN
    ((four_congr mulProg (.eqRefl _) (.eqRefl _) (.eqRefl _) hTfull.eqSymm).eqTrans hLT)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
