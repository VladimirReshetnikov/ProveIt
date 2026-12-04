import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.PolyAssoc
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.PolyMonomial

/-!
# GRH in iPRA, step 31: the additive group of coefficient words, and scalars

Step (c) of the plan for `factorWordBound` (Euclid's lemma for polynomials modulo `p`) computes
remainders `f − q·r` and rescales them. This module completes the ring laws of `GRH/Arithmetic/Polynomials/PolyOps` for
the sum and for scalar multiples, all by `GRH/Arithmetic/Polynomials/PolyRing.word_ext` and remainder arithmetic
(`GRH/Arithmetic/Residue/ModArith`):

* `padd_comm`, `padd_assoc`, `padd_zero_right`: words below `p^N` form a commutative monoid;
* `pneg` (`(p − 1) · a`) with `padd_neg`: `a + (−a) = 0`;
* `psmul_padd`: `c · (a + b) = c · a + c · b`;
* `pmul_psmul_left`: `(c · a) · b = c · (a · b)`, with the constant factored out of the
  convolution by `Foundations/EigenvalueBound.sum_scale`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

theorem shf_zero : Syn.shift (zero : PTm k) = zero := by simp [Syn.shift]

/-- `0 mod p = 0`. -/
theorem rem_zero_left {p : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) : Γ ⊢[PRAAx] rem zero p ≐ zero :=
  Prf.andE₂ (Division.div_mod_of_lt (Common.pos_of_one_le hp) hp)

theorem zero_lt_pw {p : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (N : PTm k) :
    Γ ⊢[PRAAx] lt zero (pw p N) :=
  pw_one_le hp N

/-- A zero coefficient stays zero under scalar multiplication. -/
theorem psmul_coef_zero {p N c a j : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p)
    (hj : Γ ⊢[PRAAx] lt j N) (ha : Γ ⊢[PRAAx] coef p a j ≐ zero) :
    Γ ⊢[PRAAx] coef p (psmul p N c a) j ≐ zero :=
  (psmul_coef p N c a hp hj).eqTrans
    ((congrAp2 remF (mul_eq_zero_of_right ha) (.eqRefl _)).eqTrans (rem_zero_left hp))

/-- A coefficient that is zero in both inputs is zero in their sum. -/
theorem padd_coef_zero {p N a b j : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p)
    (hj : Γ ⊢[PRAAx] lt j N) (ha : Γ ⊢[PRAAx] coef p a j ≐ zero) (hb : Γ ⊢[PRAAx] coef p b j ≐ zero) :
    Γ ⊢[PRAAx] coef p (padd p N a b) j ≐ zero :=
  (padd_coef p N a b hp hj).eqTrans
    ((congrAp2 remF ((add_eq_of_right_zero hb).eqTrans ha) (.eqRefl _)).eqTrans (rem_zero_left hp))

/-! ## The sum -/

section
variable (p N : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p)
include hp

theorem padd_comm (a b : PTm k) : Γ ⊢[PRAAx] padd p N a b ≐ padd p N b a := by
  refine word_ext hp (padd_lt _ _ _ _ hp) (padd_lt _ _ _ _ hp) ?_
  simp only [padd, shift_four]
  have hps : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ zero) (Syn.shift p) :=
    (Order.shift_one_le hp).wk
  have hj : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  exact (padd_coef _ _ _ _ hps hj).eqTrans
    ((congrAp2 remF (add_comm _ _) (.eqRefl _)).eqTrans (padd_coef _ _ _ _ hps hj).eqSymm)

theorem padd_assoc (a b c : PTm k) :
    Γ ⊢[PRAAx] padd p N (padd p N a b) c ≐ padd p N a (padd p N b c) := by
  refine word_ext hp (padd_lt _ _ _ _ hp) (padd_lt _ _ _ _ hp) ?_
  simp only [padd, shift_four]
  have hps : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ zero) (Syn.shift p) :=
    (Order.shift_one_le hp).wk
  have hj : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  have hM := Common.pos_of_one_le hps
  -- Both sides are `(a_j + b_j + c_j) mod p`.
  refine (padd_coef _ _ _ _ hps hj).eqTrans ?_
  refine (rem_add_congr hM (rem_eq_of_eq_rem hM (padd_coef _ _ _ _ hps hj))
    (.eqRefl _)).eqTrans ?_
  refine (congrAp2 remF (add_assoc _ _ _) (.eqRefl _)).eqTrans ?_
  refine .eqTrans ?_ (padd_coef _ _ _ _ hps hj).eqSymm
  exact rem_add_congr hM (.eqRefl _)
    (rem_eq_of_eq_rem hM (padd_coef _ _ _ _ hps hj)).eqSymm

theorem padd_zero_right {a : PTm k} (ha : Γ ⊢[PRAAx] lt a (pw p N)) : Γ ⊢[PRAAx] padd p N a zero ≐ a := by
  refine word_ext hp (padd_lt _ _ _ _ hp) ha ?_
  simp only [padd, shift_four, shf_zero]
  have hps : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ zero) (Syn.shift p) :=
    (Order.shift_one_le hp).wk
  have hj : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  have hM := Common.pos_of_one_le hps
  refine (padd_coef _ _ _ _ hps hj).eqTrans ?_
  refine (congrAp2 remF ((congrAdd (.eqRefl _) (coef_zero_word hps _)).eqTrans (add_zero _)) (.eqRefl _)).eqTrans ?_
  exact rem_rem' _ hM

/-! ## Negation -/

/-- `−a = (p − 1) · a`. -/
abbrev pneg (a : PTm k) : PTm k := psmul p N (monus p (succ zero)) a

theorem pneg_lt (a : PTm k) : Γ ⊢[PRAAx] lt (pneg p N a) (pw p N) := psmul_lt _ _ _ _ hp

theorem padd_neg (a : PTm k) : Γ ⊢[PRAAx] padd p N a (pneg p N a) ≐ zero := by
  refine word_ext hp (padd_lt _ _ _ _ hp) (zero_lt_pw hp N) ?_
  simp only [pneg, padd, psmul, shift_four, shf_zero, sh_monus, shift_succ'']
  have hps : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ zero) (Syn.shift p) :=
    (Order.shift_one_le hp).wk
  have hj : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  have hM := Common.pos_of_one_le hps
  have e := eq_add_of_le hps
  refine (padd_coef _ _ _ _ hps hj).eqTrans ?_
  -- `a_j + ((p − 1) a_j mod p) ≡ a_j + (p − 1) a_j = 0 + p a_j ≡ 0`.
  refine (rem_add_congr hM (.eqRefl _)
    (rem_eq_of_eq_rem hM (psmul_coef _ _ _ _ hps hj))).eqTrans ?_
  let a₀ := coef (Syn.shift p) (Syn.shift a) (var 0)
  have hr : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      a₀ + monus (Syn.shift p) (succ zero) * a₀ ≐ Syn.shift p * a₀ :=
    (congrAdd (one_mul a₀).eqSymm (.eqRefl _)).eqTrans
      ((add_mul _ _ _).eqSymm.eqTrans (congrMul e.eqSymm (.eqRefl _)))
  refine (congrAp2 remF (hr.eqTrans (zero_add _).eqSymm) (.eqRefl _)).eqTrans
    ((rem_add_mul' hM).eqTrans ((rem_zero_left hps).eqTrans ?_))
  exact (coef_zero_word hps _).eqSymm

end

/-! ## Scalars -/

section
variable (p N : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p)
include hp

theorem psmul_padd (c a b : PTm k) :
    Γ ⊢[PRAAx] psmul p N c (padd p N a b) ≐ padd p N (psmul p N c a) (psmul p N c b) := by
  refine word_ext hp (psmul_lt _ _ _ _ hp) (padd_lt _ _ _ _ hp) ?_
  simp only [padd, psmul, shift_four]
  have hps : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ zero) (Syn.shift p) :=
    (Order.shift_one_le hp).wk
  have hj : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  have hM := Common.pos_of_one_le hps
  -- Both sides are `c (a_j + b_j) mod p`.
  refine (psmul_coef _ _ _ _ hps hj).eqTrans ?_
  refine (rem_mul_congr hM (.eqRefl _)
    (rem_eq_of_eq_rem hM (padd_coef _ _ _ _ hps hj))).eqTrans ?_
  refine (congrAp2 remF (mul_add _ _ _) (.eqRefl _)).eqTrans ?_
  refine .eqTrans ?_ (padd_coef _ _ _ _ hps hj).eqSymm
  exact rem_add_congr hM
    (rem_eq_of_eq_rem hM (psmul_coef _ _ _ _ hps hj)).eqSymm
    (rem_eq_of_eq_rem hM (psmul_coef _ _ _ _ hps hj)).eqSymm

/-- `conv(c · a, b, j) ≡ c · conv(a, b, j)` modulo `p`, for `j < N`. -/
theorem conv_psmul_left (c a b : PTm k) {j : PTm k} (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rem (conv p (psmul p N c a) b j) p ≐ rem (c * conv p a b j) p := by
  refine (rem_conv_eq_sum (Foundations.EigenvalueBound.mB convB) _ _ _ _ _ hp
    ?_).eqTrans (congrAp2 remF (Foundations.EigenvalueBound.sum_scale convB _ _ _) (.eqRefl _))
  simp only [pack4, psmul, shift_pairT, shift_four]
  have hps : (lt (var 0) (succ (Syn.shift j)) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ zero) (Syn.shift p) :=
    (Order.shift_one_le hp).wk
  have hiN : (lt (var 0) (succ (Syn.shift j)) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) :=
    lt_of_le_of_lt (Order.le_of_lt_succ Prf.hyp0) (Order.shift_lt hj).wk
  have hMs := Common.pos_of_one_le hps
  refine .eqTrans ?_ (congrAp2 remF (Foundations.EigenvalueBound.mB_at convB _ _ _).eqSymm (.eqRefl _))
  refine .eqTrans ?_ (congrAp2 remF (congrMul (.eqRefl _) (conv_term _ _ _ _ _).eqSymm) (.eqRefl _))
  refine (rem_mul_congr hMs (rem_eq_of_eq_rem hMs (psmul_coef _ _ _ _ hps hiN))
    (.eqRefl _)).eqTrans ?_
  exact congrAp2 remF (mul_assoc _ _ _) (.eqRefl _)

/-- `(c · a) · b = c · (a · b)`. -/
theorem pmul_psmul_left (c a b : PTm k) :
    Γ ⊢[PRAAx] pmul p N (psmul p N c a) b ≐ psmul p N c (pmul p N a b) := by
  refine word_ext hp (pmul_lt _ _ _ _ hp) (psmul_lt _ _ _ _ hp) ?_
  simp only [pmul, psmul, shift_four]
  have hps : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ zero) (Syn.shift p) :=
    (Order.shift_one_le hp).wk
  have hj : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  have hM := Common.pos_of_one_le hps
  refine (pmul_coef _ _ _ _ hps hj).eqTrans ((conv_psmul_left _ _ hps _ _ _ hj).eqTrans ?_)
  refine .eqTrans ?_ (psmul_coef _ _ _ _ hps hj).eqSymm
  exact rem_mul_congr hM (.eqRefl _)
    (rem_eq_of_eq_rem hM (pmul_coef _ _ _ _ hps hj)).eqSymm

end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
