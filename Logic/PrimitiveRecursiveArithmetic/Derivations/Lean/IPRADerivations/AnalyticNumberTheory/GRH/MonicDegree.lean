import IPRADerivations.AnalyticNumberTheory.GRH.DivUnique

/-!
# GRH in iPRA, step 35: remainder and quotient bounds for monic division

Step (c) of the plan for `factorWordBound` follows the bounded inverse search of the report
(formal chapter, `frm:bezout-supplier`): the residues `A_n` of `U_n · G` modulo the monic `H`
are scanned for the value `1`. Its least-degree argument needs the degree arithmetic of words,
which this module supplies:

* `DivUnique.lt_of_mul_monic` bounds a word by the width of its product with a monic divisor;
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

theorem shf_pmul (p N a b : PTm k) :
    Syn.shift (pmul p N a b) = pmul (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift b) :=
  shift_four mulProg p N a b

/-! ## Widths of sums, scalar multiples, and remainders -/

/-- Scalar multiples keep a word below `p^w`, `w ≤ N`. -/
theorem psmul_low {p N c a w : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (ha : Γ ⊢[PRAAx] lt a (pw p w))
    (hw : Γ ⊢[PRAAx] le w N) : Γ ⊢[PRAAx] lt (psmul p N c a) (pw p w) := by
  refine lt_of_high hp (psmul_lt _ _ _ _ hp) hw ?_
  have e : Syn.shift (psmul p N c a) = psmul (Syn.shift p) (Syn.shift N) (Syn.shift c) (Syn.shift a) :=
    shift_four smulProg p N c a
  rw [e]
  have hps : (le (Syn.shift w) (var 0) :: lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (succ zero) (Syn.shift p) := (Order.shift_one_le hp).wk.wk
  have has := Order.shift_lt ha
  rw [shf_pw] at has
  exact (psmul_coef _ _ _ _ hps Prf.hyp1).eqTrans ((congrAp2 remF ((congrMul (.eqRefl _)
    (coef_high_zero hps has.wk.wk Prf.hyp0)).eqTrans (mul_zero _)) (.eqRefl _)).eqTrans (rem_zero_left hps))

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
  have has := Order.shift_lt ha
  rw [shf_pw] at has
  have hbs := Order.shift_lt hb
  rw [shf_pw] at hbs
  exact (padd_coef _ _ _ _ hps Prf.hyp1).eqTrans ((congrAp2 remF ((congrAdd
    (coef_high_zero hps has.wk.wk Prf.hyp0) (coef_high_zero hps hbs.wk.wk Prf.hyp0)).eqTrans (add_zero _))
    (.eqRefl _)).eqTrans (rem_zero_left hps))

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
  have hev := add_le_add_left e hv
  have hAN : Γ ⊢[PRAAx] lt A (pw p (e + K)) := lt_of_lt_of_le hA (pw_le_pw_exp hp hev)
  have hQF : Γ ⊢[PRAAx] pmul p (e + K) (divQuot p e K D A) (fullWord p e D) ≐
      padd p (e + K) A (pneg p (e + K) (remAt p e K D A K)) :=
    sub_of_add hp (pmul_lt _ _ _ _ hp) (long_division p e K D A hp2 hD hAN)
  have hRv := lt_of_lt_of_le (rem_lt_low p e K D A hp hAN) (pw_le_pw_exp hp (le_add_right e v))
  have hS := padd_low hp hA (pneg_low hp hRv hev) hev
  exact lt_of_mul_monic hp2 hD (quot_lt p e K D A hp) hv (le_congr (.eqRefl _) (add_comm K e) (le_refl _))
    (lt_congr hQF.eqSymm (.eqRefl _) hS)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
