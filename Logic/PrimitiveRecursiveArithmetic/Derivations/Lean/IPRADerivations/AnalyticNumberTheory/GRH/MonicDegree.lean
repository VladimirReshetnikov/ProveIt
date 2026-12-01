import IPRADerivations.AnalyticNumberTheory.GRH.DivUnique

/-!
# GRH in iPRA, step 35: degrees of products with a monic polynomial

Step (c) of the plan for `factorWordBound` follows the bounded inverse search of the report
(formal chapter, `frm:bezout-supplier`): the residues `A_n` of `U_n · G` modulo the monic `H`
are scanned for the value `1`. Its least-degree argument needs the degree arithmetic of words,
which this module supplies:

* `coef_trunc`, `lt_of_high`: a word below `p^N` whose coefficients from `w` on vanish is below
  `p^w` (it equals its truncation `X rem p^w`);
* `lt_of_mul_monic`: for a monic `F = D + X^e` and `Y < p^w` with `w + e ≤ N`, a product
  `Y · F < p^{e+v}` forces `Y < p^v` (the top coefficient of `Y · F` is the top coefficient of `Y`,
  `GRH/DivUnique.top_conv`);
* `rem_eq_of_split`: the remainder of long division is the only remainder, `A = R + B · F` with
  `R < p^e` and `B < p^K` gives `R_K = R` (the case `R = 0` is `GRH/DivUnique.div_unique`);
  `rem_of_low` is the case `B = 0`;
* `quot_small`: a dividend below `p^{e+v}` has a quotient below `p^v`.

The ring identities are the word laws of `GRH/PolyRing`, `GRH/PolyLaws` and `GRH/PolyAddLaws`,
collected in `sub_of_add` (`R + X = A` gives `X = A − R`) and `sub_mul_rem`.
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

/-! ## Shifts -/

theorem shf_rem (x y : PTm k) : Syn.shift (rem x y) = rem (Syn.shift x) (Syn.shift y) := by
  simp only [Syn.shift, rem, subst_ap2]

theorem shf_padd (p N a b : PTm k) :
    Syn.shift (padd p N a b) = padd (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift b) :=
  shift_four addProg p N a b

theorem shf_pneg (p N a : PTm k) :
    Syn.shift (pneg p N a) = pneg (Syn.shift p) (Syn.shift N) (Syn.shift a) := by
  simp only [pneg, psmul, shift_four, sh_monus, shift_succ'', shf_zero]

theorem shf_pmul (p N a b : PTm k) :
    Syn.shift (pmul p N a b) = pmul (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift b) :=
  shift_four mulProg p N a b

/-! ## Truncation -/

/-- Below `w`, the coefficients of `X rem p^w` are those of `X`. -/
theorem coef_trunc {p X w i : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hi : Γ ⊢[PRAAx] lt i w) :
    Γ ⊢[PRAAx] coef p (rem X (pw p w)) i ≐ coef p X i := by
  have hW := Common.pos_of_one_le (pw_one_le hp w)
  have d := Prf.andE₁ (div_mod_at (x := X) hW)
  have hs := Foundations.RuntimeWordAppend.higher_place (Γ := Γ) p w i hi
  -- `X = (X rem p^w) + p^i · (p · (q · p^{w−i−1}))` with `q = X quo p^w`.
  have e : Γ ⊢[PRAAx] X ≐
      rem X (pw p w) + pw p i * (p * (quo X (pw p w) * pw p (monus w (succ i)))) := by
    ipra_lc natEq d + 𝔞 (quo X (pw p w)) * natEq hs
  have hP := Common.pos_of_one_le (pw_one_le hp i)
  have q := (congrAp2 quoF e (.eqRefl (pw p i))).eqTrans (Prf.andE₁ (Division.div_mod_add_mul hP))
  exact ((congrAp2 remF q (.eqRefl p)).eqTrans
    (Prf.andE₂ (Division.div_mod_add_mul (Common.pos_of_one_le hp)))).eqSymm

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

/-! ## The degree of a product with a monic polynomial -/

/-- `Y < p^w`, `w + e ≤ N` and `Y · F < p^{e+v}` give `Y < p^v`, for the monic `F = D + X^e`. -/
theorem lt_of_mul_monic {p e D Y w v N : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hD : Γ ⊢[PRAAx] lt D (pw p e)) (hY : Γ ⊢[PRAAx] lt Y (pw p w)) (hvw : Γ ⊢[PRAAx] le v w)
    (hwN : Γ ⊢[PRAAx] le (w + e) N)
    (hYF : Γ ⊢[PRAAx] lt (pmul p N Y (fullWord p e D)) (pw p (e + v))) :
    Γ ⊢[PRAAx] lt Y (pw p v) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  refine .orE (lt_or_le (topGap p Y w) w) ?_ ?_
  · -- `Y ≠ 0`, of degree `s = wdeg(p, Y, w) < w`.
    refine .orE (lt_or_le (wdeg p Y w) v) ?_ ?_
    · -- `s < v`: the coefficients from `v` on vanish.
      let Δ : List (Fm PTm k) := lt (wdeg p Y w) v :: lt (topGap p Y w) w :: Γ
      have hg : Δ ⊢[PRAAx] lt (topGap p Y w) w := Prf.hyp1
      have hs : Δ ⊢[PRAAx] lt (wdeg p Y w) v := Prf.hyp0
      refine lt_of_high hp.wk.wk hY.wk.wk hvw.wk.wk ?_
      have hgs := Order.shift_lt hg
      rw [shf_topGap] at hgs
      have hss := Order.shift_lt hs
      simp only [sh_monus, shift_succ'', shf_topGap] at hss
      exact deg_above (le_congr (Common.monus_succ_of_lt hgs.wk.wk).eqSymm (.eqRefl _)
        (lt_of_lt_of_le hss.wk.wk Prf.hyp0)) Prf.hyp1
    · -- `v ≤ s`: coefficient `s + e` of `Y · F` is `Y_s ≠ 0`, but it lies at or above `e + v`.
      let Δ : List (Fm PTm k) := le v (wdeg p Y w) :: lt (topGap p Y w) w :: Γ
      refine .botE _ ?_
      have hg : Δ ⊢[PRAAx] lt (topGap p Y w) w := Prf.hyp1
      have hvs : Δ ⊢[PRAAx] le v (wdeg p Y w) := Prf.hyp0
      have hp2Δ : Δ ⊢[PRAAx] le (num 2) p := hp2.wk.wk
      have hpΔ : Δ ⊢[PRAAx] le (succ zero) p := hp.wk.wk
      have hM := Common.pos_of_one_le hpΔ
      have hsw : Δ ⊢[PRAAx] lt (wdeg p Y w) w := deg_lt hg
      have hwNΔ : Δ ⊢[PRAAx] le (w + e) N := hwN.wk.wk
      have hsN : Δ ⊢[PRAAx] lt (wdeg p Y w + e) N := by
        show Δ ⊢[PRAAx] le (succ (wdeg p Y w + e)) N
        ipra_le sl hsw + sl hwNΔ
      -- Strictly above the degree and below `N` the coefficients of `Y` vanish: below `w` by the
      -- scan, from `w` on because `Y < p^w`.
      have hz : Δ ⊢[PRAAx] Fm.all (lt (Syn.shift (wdeg p Y w)) (var 0) ⟶
          (lt (var 0) (Syn.shift N) ⟶ (coef (Syn.shift p) (Syn.shift Y) (var 0) ≐ zero))) := by
        have hgs := Order.shift_lt hg
        rw [shf_topGap] at hgs
        have hYs := Order.shift_lt (hY.wk.wk : Δ ⊢[PRAAx] lt Y (pw p w))
        rw [shf_pw] at hYs
        have hps := Order.shift_one_le hpΔ
        refine .allI ?_
        simp only [sh_monus, shift_succ'', shf_topGap]
        refine .impI (.impI ?_)
        refine .orE (lt_or_le (var 0) (Syn.shift w)) ?_ ?_
        · exact deg_above (le_congr (Common.monus_succ_of_lt hgs.wk.wk.wk).eqSymm (.eqRefl _) hyp2)
            Prf.hyp0
        · exact coef_high_zero hps.wk.wk.wk hYs.wk.wk.wk Prf.hyp0
      have hc₁ : Δ ⊢[PRAAx] coef p (pmul p N Y (fullWord p e D)) (wdeg p Y w + e) ≐
          coef p Y (wdeg p Y w) :=
        (pmul_coef _ _ _ _ hpΔ hsN).eqTrans ((congrAp2 remF (top_conv hp2Δ hD.wk.wk hsN hz) (.eqRefl _)).eqTrans
          (rem_rem' _ hM))
      have hc₂ : Δ ⊢[PRAAx] coef p (pmul p N Y (fullWord p e D)) (wdeg p Y w + e) ≐ zero :=
        coef_high_zero hpΔ hYF.wk.wk (by ipra_le sl hvs)
      exact .impE (deg_top hg) (hc₁.eqSymm.eqTrans hc₂)
  · -- No nonzero coefficient below `w`: `Y = 0`.
    have hY0 : (le w (topGap p Y w) :: Γ) ⊢[PRAAx] Y ≐ zero := word_zero_of_gap hp.wk hY.wk Prf.hyp0
    exact lt_congr hY0.eqSymm (.eqRefl _) (zero_lt_pw hp.wk v)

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
  refine (padd_zero_right _ _ hp hR₀).eqSymm.eqTrans ?_
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _)
    ((padd_comm p N hp _ _).eqTrans (padd_neg p N hp R)).eqSymm).eqTrans ?_
  refine (padd_assoc _ _ hp _ _ _).eqSymm.eqTrans ?_
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) h (.eqRefl _)).eqTrans ?_
  exact (padd_comm _ _ hp _ _).eqTrans (padd_zero_right _ _ hp hR)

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
  have hRs := Order.shift_lt hR
  rw [shf_pw] at hRs
  have h0 := rem_final_zero (Syn.shift p) (Syn.shift e) (Syn.shift K) (Syn.shift D) (Syn.shift A) hps Prf.hyp0 hj
  have h1 : (le (Syn.shift e) (var 0) :: lt (var 0) (Syn.shift e + Syn.shift K) :: Γ.map Fm.shift) ⊢[PRAAx]
      coef (Syn.shift p) (pneg (Syn.shift p) (Syn.shift e + Syn.shift K) (Syn.shift R)) (var 0) ≐ zero :=
    (psmul_coef _ _ _ _ hps hj).eqTrans ((congrAp2 remF ((congrMul (.eqRefl _)
      (coef_high_zero hps hRs.wk.wk Prf.hyp0)).eqTrans (mul_zero _)) (.eqRefl _)).eqTrans (rem_zero_left hps))
  exact (padd_coef _ _ _ _ hps hj).eqTrans
    ((congrAp2 remF ((congrAdd h0 h1).eqTrans (add_zero _)) (.eqRefl _)).eqTrans (rem_zero_left hps))

/-- The difference of a cofactor `B < p^K` and the quotient is below `p^K`. -/
theorem cof_sub_lt (p e K D A B : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) (hB : Γ ⊢[PRAAx] lt B (pw p K)) :
    Γ ⊢[PRAAx] lt (padd p (e + K) B (pneg p (e + K) (divQuot p e K D A))) (pw p K) := by
  refine lt_of_high hp (padd_lt _ _ _ _ hp) (le_add_left K e) ?_
  rw [shf_padd, shf_pneg, shf_divQuot]
  simp only [shf_add]
  have hps : (le (Syn.shift K) (var 0) :: lt (var 0) (Syn.shift e + Syn.shift K) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (succ zero) (Syn.shift p) := (Order.shift_one_le hp).wk.wk
  have hBs := Order.shift_lt hB
  rw [shf_pw] at hBs
  have hQs := Order.shift_lt (quot_lt p e K D A hp)
  rw [shf_pw, shf_divQuot] at hQs
  exact sub_high hps hBs.wk.wk hQs.wk.wk Prf.hyp0 Prf.hyp1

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
  have hL := rem_sub_low p e K D A R hp hR
  have hLe : Γ ⊢[PRAAx] lt (pmul p (e + K) (padd p (e + K) B (pneg p (e + K) (divQuot p e K D A)))
      (fullWord p e D)) (pw p (e + zero)) :=
    lt_congr hUF.eqSymm (congrAp2 powF (add_zero e).eqSymm (.eqRefl p)) hL
  -- So `B − Q < p^0`, that is `B − Q = 0`.
  have hU1 := lt_of_mul_monic hp2 hD (cof_sub_lt p e K D A B hp hB) (zero_le K)
    (le_congr (.eqRefl _) (add_comm K e) (le_refl _)) hLe
  have hU0 : Γ ⊢[PRAAx] padd p (e + K) B (pneg p (e + K) (divQuot p e K D A)) ≐ zero :=
    le_antisymm (Order.le_of_lt_succ (lt_congr (.eqRefl _) (pw_zero p) hU1)) (zero_le _)
  have hLz : Γ ⊢[PRAAx] padd p (e + K) (remAt p e K D A K) (pneg p (e + K) R) ≐ zero :=
    hUF.eqSymm.eqTrans ((four_congr mulProg (.eqRefl _) (.eqRefl _) hU0 (.eqRefl _)).eqTrans
      (pmul_zero_left _ _ _ hp))
  exact eq_of_sub_zero hp hR₀ hRN hLz

/-- A word below `p^e` is its own remainder. -/
theorem rem_of_low (p e K D R : PTm k) (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hD : Γ ⊢[PRAAx] lt D (pw p e))
    (hR : Γ ⊢[PRAAx] lt R (pw p e)) : Γ ⊢[PRAAx] remAt p e K D R K ≐ R := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hRN : Γ ⊢[PRAAx] lt R (pw p (e + K)) := lt_of_lt_of_le hR (pw_le_pw_exp hp (le_add_right e K))
  refine rem_eq_of_split p e K D R zero R hp2 hD hRN (zero_lt_pw hp K) hR ?_
  exact (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _) (pmul_zero_left _ _ _ hp)).eqTrans
    (padd_zero_right _ _ hp hRN)

/-! ## The size of the quotient -/

/-- A dividend below `p^{e+v}`, `v ≤ K`, has its quotient below `p^v`. -/
theorem quot_small (p e K D A v : PTm k) (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hD : Γ ⊢[PRAAx] lt D (pw p e))
    (hv : Γ ⊢[PRAAx] le v K) (hA : Γ ⊢[PRAAx] lt A (pw p (e + v))) :
    Γ ⊢[PRAAx] lt (divQuot p e K D A) (pw p v) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hev : Γ ⊢[PRAAx] le (e + v) (e + K) := by ipra_le sl hv
  have hAN : Γ ⊢[PRAAx] lt A (pw p (e + K)) := lt_of_lt_of_le hA (pw_le_pw_exp hp hev)
  have hQF : Γ ⊢[PRAAx] pmul p (e + K) (divQuot p e K D A) (fullWord p e D) ≐
      padd p (e + K) A (pneg p (e + K) (remAt p e K D A K)) :=
    sub_of_add hp (pmul_lt _ _ _ _ hp) (long_division p e K D A hp2 hD hAN)
  -- `A − R₀` has no coefficient from `e + v` on.
  have hS : Γ ⊢[PRAAx] lt (padd p (e + K) A (pneg p (e + K) (remAt p e K D A K))) (pw p (e + v)) := by
    refine lt_of_high hp (padd_lt _ _ _ _ hp) hev ?_
    rw [shf_padd, shf_pneg, shf_remAt]
    simp only [shf_add]
    let Δ : List (Fm PTm (k + 1)) :=
      le (Syn.shift e + Syn.shift v) (var 0) :: lt (var 0) (Syn.shift e + Syn.shift K) :: Γ.map Fm.shift
    have hps : Δ ⊢[PRAAx] le (succ zero) (Syn.shift p) := (Order.shift_one_le hp).wk.wk
    have hj : Δ ⊢[PRAAx] lt (var 0) (Syn.shift e + Syn.shift K) := Prf.hyp1
    have hjv : Δ ⊢[PRAAx] le (Syn.shift e + Syn.shift v) (var 0) := Prf.hyp0
    have hje : Δ ⊢[PRAAx] le (Syn.shift e) (var 0) := le_trans (le_add_right _ _) hjv
    have hAs := Order.shift_lt hA
    rw [shf_pw, shf_add] at hAs
    have h0 : Δ ⊢[PRAAx] coef (Syn.shift p) (Syn.shift A) (var 0) ≐ zero := coef_high_zero hps hAs.wk.wk hjv
    have h1 : Δ ⊢[PRAAx] coef (Syn.shift p) (pneg (Syn.shift p) (Syn.shift e + Syn.shift K)
        (remAt (Syn.shift p) (Syn.shift e) (Syn.shift K) (Syn.shift D) (Syn.shift A) (Syn.shift K))) (var 0) ≐ zero :=
      (psmul_coef _ _ _ _ hps hj).eqTrans ((congrAp2 remF ((congrMul (.eqRefl _)
        (rem_final_zero _ _ _ _ _ hps hje hj)).eqTrans (mul_zero _)) (.eqRefl _)).eqTrans (rem_zero_left hps))
    exact (padd_coef _ _ _ _ hps hj).eqTrans
      ((congrAp2 remF ((congrAdd h0 h1).eqTrans (add_zero _)) (.eqRefl _)).eqTrans (rem_zero_left hps))
  exact lt_of_mul_monic hp2 hD (quot_lt p e K D A hp) hv (le_congr (.eqRefl _) (add_comm K e) (le_refl _))
    (lt_congr hQF.eqSymm (.eqRefl _) hS)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
