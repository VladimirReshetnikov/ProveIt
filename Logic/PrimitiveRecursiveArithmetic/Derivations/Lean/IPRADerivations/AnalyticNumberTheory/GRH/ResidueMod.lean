import IPRADerivations.AnalyticNumberTheory.GRH.MonicDegree

/-!
# GRH in iPRA, step 36: residues modulo a monic polynomial at one working width

The bounded inverse search of step (c) works with words of one fixed width `N` and with
residues modulo a monic `F = D + X^d`, `d ≤ N`. This module supplies:

* degree bounds for the operations: `conv_high_zero` and `pmul_low` (`a < p^u`, `b < p^v`,
  `u + v ≤ N` give `a · b < p^{u+v}`), and `padd_low`, `psmul_low`, `pneg_low`;
* long division at the working width, `rmod` and `qmod` (the remainder and quotient of
  `GRH/DivQuotient` with `K = N ∸ d`, transported along `d + (N ∸ d) = N`): `msplit`, `rmod_lt`,
  `qmod_lt`, `qmod_small`, `rmod_eq_of_split`, `rmod_low`;
* the residue map is additive and linear (`red_add`, `red_smul`), kills multiples of `F`
  (`red_mul_zero`), and may reduce a factor first (`red_mul`, under a degree bound that keeps
  the cofactor below `p^{N ∸ d}`).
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

/-! ## Degree bounds for the operations -/

/-- The convolution of `a < p^u` and `b < p^v` vanishes from `u + v` on. -/
theorem conv_high_zero {p a b u v j : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p)
    (ha : Γ ⊢[PRAAx] lt a (pw p u)) (hb : Γ ⊢[PRAAx] lt b (pw p v)) (hj : Γ ⊢[PRAAx] le (u + v) j) :
    Γ ⊢[PRAAx] conv p a b j ≐ zero := by
  refine sum_zero_of_bounded convB (pack4 p a b j) (succ j) (.allI ?_)
  simp only [pack4, shift_pairT, shift_succ'']
  refine .impI ((conv_term _ _ _ _ _).eqTrans ?_)
  let Δ : List (Fm PTm (k + 1)) := lt (var 0) (succ (Syn.shift j)) :: Γ.map Fm.shift
  have hps : Δ ⊢[PRAAx] le (succ zero) (Syn.shift p) := (Order.shift_one_le hp).wk
  have has := Order.shift_lt ha
  rw [shf_pw] at has
  have hbs := Order.shift_lt hb
  rw [shf_pw] at hbs
  have hjs := Order.shift_le hj
  rw [shf_add] at hjs
  refine .orE (lt_or_le (var 0) (Syn.shift u)) ?_ ?_
  · -- `i < u`: then `j − i ≥ v` and the coefficient of `b` vanishes.
    let Δ' : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift u) :: Δ
    have hi : Δ' ⊢[PRAAx] lt (var 0) (Syn.shift u) := Prf.hyp0
    have e₁ := eq_add_of_le (hjs.wk.wk : Δ' ⊢[PRAAx] le (Syn.shift u + Syn.shift v) (Syn.shift j))
    have e₂ := eq_add_of_le (le_of_lt hi)
    have hm : Δ' ⊢[PRAAx] monus (Syn.shift j) (var 0) ≐
        Syn.shift v + (monus (Syn.shift u) (var 0) + monus (Syn.shift j) (Syn.shift u + Syn.shift v)) :=
      Common.monus_of_eq (by ipra_lc natEq e₁ + natEq e₂)
    have hv : Δ' ⊢[PRAAx] le (Syn.shift v) (monus (Syn.shift j) (var 0)) :=
      le_congr (.eqRefl _) hm.eqSymm (le_add_right _ _)
    exact (congrMul (.eqRefl _) (coef_high_zero hps.wk hbs.wk.wk hv)).eqTrans (mul_zero _)
  · -- `u ≤ i`: the coefficient of `a` vanishes.
    exact (congrMul (coef_high_zero hps.wk has.wk.wk Prf.hyp0) (.eqRefl _)).eqTrans (zero_mul _)

/-- `a < p^u`, `b < p^v` and `u + v ≤ N` give `a · b < p^{u+v}`. -/
theorem pmul_low {p N a b u v : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p)
    (ha : Γ ⊢[PRAAx] lt a (pw p u)) (hb : Γ ⊢[PRAAx] lt b (pw p v)) (huv : Γ ⊢[PRAAx] le (u + v) N) :
    Γ ⊢[PRAAx] lt (pmul p N a b) (pw p (u + v)) := by
  refine lt_of_high hp (pmul_lt _ _ _ _ hp) huv ?_
  rw [shf_pmul]
  have hps : (le (Syn.shift (u + v)) (var 0) :: lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (succ zero) (Syn.shift p) := (Order.shift_one_le hp).wk.wk
  have has := Order.shift_lt ha
  rw [shf_pw] at has
  have hbs := Order.shift_lt hb
  rw [shf_pw] at hbs
  have hj : (le (Syn.shift (u + v)) (var 0) :: lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (Syn.shift u + Syn.shift v) (var 0) := by
    rw [← shf_add]; exact Prf.hyp0
  exact (pmul_coef _ _ _ _ hps Prf.hyp1).eqTrans
    ((congrAp2 remF (conv_high_zero hps has.wk.wk hbs.wk.wk hj) (.eqRefl _)).eqTrans (rem_zero_left hps))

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

/-- `(a + b) + (c + d) = (a + c) + (b + d)`. -/
theorem padd_swap (p N : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) (a b c d : PTm k) :
    Γ ⊢[PRAAx] padd p N (padd p N a b) (padd p N c d) ≐ padd p N (padd p N a c) (padd p N b d) := by
  refine (padd_assoc _ _ hp _ _ _).eqTrans ?_
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _) (padd_assoc _ _ hp _ _ _).eqSymm).eqTrans ?_
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (four_congr addProg (.eqRefl _) (.eqRefl _) (padd_comm _ _ hp _ _) (.eqRefl _))).eqTrans ?_
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _) (padd_assoc _ _ hp _ _ _)).eqTrans ?_
  exact (padd_assoc _ _ hp _ _ _).eqSymm

/-- `(a + b) · y = a · y + b · y`. -/
theorem pmul_add_left (p N : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) (a b y : PTm k) :
    Γ ⊢[PRAAx] pmul p N (padd p N a b) y ≐ padd p N (pmul p N a y) (pmul p N b y) :=
  (pmul_comm _ _ _ _ hp).eqTrans ((pmul_add_right _ _ _ _ _ hp).eqTrans
    (four_congr addProg (.eqRefl _) (.eqRefl _) (pmul_comm _ _ _ _ hp) (pmul_comm _ _ _ _ hp)))

/-- `(q · F) · y = (q · y) · F`. -/
theorem pmul_right_comm (p N : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) (q F y : PTm k) :
    Γ ⊢[PRAAx] pmul p N (pmul p N q F) y ≐ pmul p N (pmul p N q y) F :=
  (pmul_assoc _ _ _ _ _ hp).eqTrans ((four_congr mulProg (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (pmul_comm _ _ _ _ hp)).eqTrans (pmul_assoc _ _ _ _ _ hp).eqSymm)

/-! ## Long division at the working width -/

/-- The remainder of `A` modulo the monic `(d, D)`, at width `N`. -/
abbrev rmod (p N d D A : PTm k) : PTm k := remAt p d (monus N d) D A (monus N d)
/-- The quotient of `A` by the monic `(d, D)`, at width `N`. -/
abbrev qmod (p N d D A : PTm k) : PTm k := divQuot p d (monus N d) D A

theorem width_eq {d N : PTm k} (hdN : Γ ⊢[PRAAx] le d N) : Γ ⊢[PRAAx] d + monus N d ≐ N :=
  (eq_add_of_le hdN).eqSymm

/-- Every remainder of a dividend below `p^{d+K}` lies below `p^d`. -/
theorem rem_lt_low (p d K D A : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) (hA : Γ ⊢[PRAAx] lt A (pw p (d + K))) :
    Γ ⊢[PRAAx] lt (remAt p d K D A K) (pw p d) := by
  refine lt_of_high hp (remAt_lt p d K D A hp hA K) (le_add_right d K) ?_
  rw [shf_remAt]
  simp only [shf_add]
  have hps : (le (Syn.shift d) (var 0) :: lt (var 0) (Syn.shift d + Syn.shift K) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (succ zero) (Syn.shift p) := (Order.shift_one_le hp).wk.wk
  exact rem_final_zero (Syn.shift p) (Syn.shift d) (Syn.shift K) (Syn.shift D) (Syn.shift A) hps Prf.hyp0 Prf.hyp1

section
variable {p N d D : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hD : Γ ⊢[PRAAx] lt D (pw p d))
  (hdN : Γ ⊢[PRAAx] le d N)
include hp2 hD hdN

theorem pw_width (A : PTm k) (hA : Γ ⊢[PRAAx] lt A (pw p N)) : Γ ⊢[PRAAx] lt A (pw p (d + monus N d)) :=
  lt_congr (.eqRefl _) (congrAp2 powF (width_eq hdN).eqSymm (.eqRefl p)) hA

/-- `A = rmod A + qmod A · F` at width `N`. -/
theorem msplit (A : PTm k) (hA : Γ ⊢[PRAAx] lt A (pw p N)) :
    Γ ⊢[PRAAx] padd p N (rmod p N d D A) (pmul p N (qmod p N d D A) (fullWord p d D)) ≐ A :=
  (four_congr addProg (.eqRefl _) (width_eq hdN).eqSymm (.eqRefl _)
    (four_congr mulProg (.eqRefl _) (width_eq hdN).eqSymm (.eqRefl _) (.eqRefl _))).eqTrans
    (long_division p d (monus N d) D A hp2 hD (pw_width hp2 hD hdN A hA))

theorem rmod_lt (A : PTm k) (hA : Γ ⊢[PRAAx] lt A (pw p N)) : Γ ⊢[PRAAx] lt (rmod p N d D A) (pw p d) :=
  rem_lt_low p d (monus N d) D A (le_trans le_one_two hp2) (pw_width hp2 hD hdN A hA)

theorem qmod_lt (A : PTm k) : Γ ⊢[PRAAx] lt (qmod p N d D A) (pw p (monus N d)) :=
  quot_lt p d (monus N d) D A (le_trans le_one_two hp2)

/-- `d + v ≤ N` and `A < p^{d+v}` give `qmod A < p^v`. -/
theorem qmod_small {v A : PTm k} (hv : Γ ⊢[PRAAx] le (d + v) N) (hA : Γ ⊢[PRAAx] lt A (pw p (d + v))) :
    Γ ⊢[PRAAx] lt (qmod p N d D A) (pw p v) := by
  have e := eq_add_of_le hv
  have hm : Γ ⊢[PRAAx] monus N d ≐ v + monus N (d + v) := Common.monus_of_eq (by ipra_lc natEq e)
  exact quot_small p d (monus N d) D A v hp2 hD (le_congr (.eqRefl _) hm.eqSymm (le_add_right _ _)) hA

/-- `A = R + B · F` at width `N`, `R < p^d`, `B < p^{N ∸ d}`, gives `rmod A = R`. -/
theorem rmod_eq_of_split {A B R : PTm k} (hA : Γ ⊢[PRAAx] lt A (pw p N))
    (hB : Γ ⊢[PRAAx] lt B (pw p (monus N d))) (hR : Γ ⊢[PRAAx] lt R (pw p d))
    (h : Γ ⊢[PRAAx] padd p N R (pmul p N B (fullWord p d D)) ≐ A) : Γ ⊢[PRAAx] rmod p N d D A ≐ R :=
  rem_eq_of_split p d (monus N d) D A B R hp2 hD (pw_width hp2 hD hdN A hA) hB hR
    ((four_congr addProg (.eqRefl _) (width_eq hdN) (.eqRefl _)
      (four_congr mulProg (.eqRefl _) (width_eq hdN) (.eqRefl _) (.eqRefl _))).eqTrans h)

theorem rmod_low {R : PTm k} (hR : Γ ⊢[PRAAx] lt R (pw p d)) : Γ ⊢[PRAAx] rmod p N d D R ≐ R :=
  rem_of_low p d (monus N d) D R hp2 hD hR

/-! ## The residue map -/

theorem rmod_ltN (A : PTm k) (hA : Γ ⊢[PRAAx] lt A (pw p N)) : Γ ⊢[PRAAx] lt (rmod p N d D A) (pw p N) :=
  lt_of_lt_of_le (rmod_lt hp2 hD hdN A hA) (pw_le_pw_exp (le_trans le_one_two hp2) hdN)

/-- Multiples `Z · F` with `Z < p^{N ∸ d}` have residue `0`. -/
theorem red_mul_zero {Z : PTm k} (hZ : Γ ⊢[PRAAx] lt Z (pw p (monus N d))) :
    Γ ⊢[PRAAx] rmod p N d D (pmul p N Z (fullWord p d D)) ≐ zero := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  refine rmod_eq_of_split hp2 hD hdN (pmul_lt _ _ _ _ hp) hZ (zero_lt_pw hp d) ?_
  exact (padd_comm _ _ hp _ _).eqTrans (padd_zero_right _ _ hp (pmul_lt _ _ _ _ hp))

/-- The residue of a sum is the sum of the residues. -/
theorem red_add {X Y : PTm k} (hX : Γ ⊢[PRAAx] lt X (pw p N)) (hY : Γ ⊢[PRAAx] lt Y (pw p N)) :
    Γ ⊢[PRAAx] rmod p N d D (padd p N X Y) ≐ padd p N (rmod p N d D X) (rmod p N d D Y) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hK : Γ ⊢[PRAAx] le (monus N d) N := Common.monus_le_self N d
  refine rmod_eq_of_split hp2 hD hdN (padd_lt _ _ _ _ hp)
    (padd_low hp (qmod_lt hp2 hD hdN X) (qmod_lt hp2 hD hdN Y) hK)
    (padd_low hp (rmod_lt hp2 hD hdN X hX) (rmod_lt hp2 hD hdN Y hY) hdN) ?_
  -- `(rX + rY) + (qX + qY) F = (rX + qX F) + (rY + qY F) = X + Y`.
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _) (pmul_add_left _ _ hp _ _ _)).eqTrans ?_
  refine (padd_swap _ _ hp _ _ _ _).eqTrans ?_
  exact four_congr addProg (.eqRefl _) (.eqRefl _) (msplit hp2 hD hdN X hX) (msplit hp2 hD hdN Y hY)

/-- The residue of a scalar multiple is the scalar multiple of the residue. -/
theorem red_smul (c : PTm k) {X : PTm k} (hX : Γ ⊢[PRAAx] lt X (pw p N)) :
    Γ ⊢[PRAAx] rmod p N d D (psmul p N c X) ≐ psmul p N c (rmod p N d D X) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hK : Γ ⊢[PRAAx] le (monus N d) N := Common.monus_le_self N d
  refine rmod_eq_of_split hp2 hD hdN (psmul_lt _ _ _ _ hp) (psmul_low (c := c) hp (qmod_lt hp2 hD hdN X) hK)
    (psmul_low hp (rmod_lt hp2 hD hdN X hX) hdN) ?_
  -- `c rX + (c qX) F = c (rX + qX F) = c X`.
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _) (pmul_psmul_left _ _ hp _ _ _)).eqTrans ?_
  refine (psmul_padd _ _ hp _ _ _).eqSymm.eqTrans ?_
  exact four_congr smulProg (.eqRefl _) (.eqRefl _) (.eqRefl _) (msplit hp2 hD hdN X hX)

/-- A factor may be reduced first: `X < p^{d+u}`, `Y < p^v`, `d + u + v ≤ N` give
`rmod (X · Y) = rmod (rmod X · Y)`. -/
theorem red_mul {X Y u v : PTm k} (hX : Γ ⊢[PRAAx] lt X (pw p (d + u))) (hY : Γ ⊢[PRAAx] lt Y (pw p v))
    (huv : Γ ⊢[PRAAx] le (d + u + v) N) :
    Γ ⊢[PRAAx] rmod p N d D (pmul p N X Y) ≐ rmod p N d D (pmul p N (rmod p N d D X) Y) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hdu : Γ ⊢[PRAAx] le (d + u) N := le_trans (le_add_right _ _) huv
  have hXN : Γ ⊢[PRAAx] lt X (pw p N) := lt_of_lt_of_le hX (pw_le_pw_exp hp hdu)
  have hq : Γ ⊢[PRAAx] lt (qmod p N d D X) (pw p u) := qmod_small hp2 hD hdN hdu hX
  -- `qX · Y < p^{u+v} ≤ p^{N ∸ d}`.
  have hu : Γ ⊢[PRAAx] le (u + v) N := le_trans (le_congr (.eqRefl _) (add_assoc d u v).eqSymm (le_add_left (u + v) d)) huv
  have hqY : Γ ⊢[PRAAx] lt (pmul p N (qmod p N d D X) Y) (pw p (monus N d)) := by
    have e := eq_add_of_le huv
    have hm : Γ ⊢[PRAAx] monus N d ≐ (u + v) + monus N (d + u + v) := Common.monus_of_eq (by ipra_lc natEq e)
    exact lt_of_lt_of_le (pmul_low hp hq hY hu)
      (pw_le_pw_exp hp (le_congr (.eqRefl _) hm.eqSymm (le_add_right _ _)))
  -- `X · Y = rX · Y + (qX · Y) · F`.
  have hXY : Γ ⊢[PRAAx] pmul p N X Y ≐
      padd p N (pmul p N (rmod p N d D X) Y) (pmul p N (pmul p N (qmod p N d D X) Y) (fullWord p d D)) :=
    (four_congr mulProg (.eqRefl _) (.eqRefl _) (msplit hp2 hD hdN X hXN).eqSymm (.eqRefl _)).eqTrans
      ((pmul_add_left _ _ hp _ _ _).eqTrans
        (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _) (pmul_right_comm _ _ hp _ _ _)))
  refine (remAt_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) hXY (.eqRefl _)).eqTrans ?_
  refine (red_add hp2 hD hdN (pmul_lt _ _ _ _ hp) (pmul_lt _ _ _ _ hp)).eqTrans ?_
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _) (red_mul_zero hp2 hD hdN hqY)).eqTrans ?_
  exact padd_zero_right _ _ hp (rmod_ltN hp2 hD hdN _ (pmul_lt _ _ _ _ hp))

end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
