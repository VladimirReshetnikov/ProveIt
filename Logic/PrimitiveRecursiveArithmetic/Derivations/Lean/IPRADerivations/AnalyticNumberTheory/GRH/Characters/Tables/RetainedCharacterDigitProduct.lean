import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelExponentPacketValidity
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.ModArith

/-! Exact arithmetic of the raw verifier's digit product. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterDigitProduct

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_mul)
open RawCharacterVerifier (nonzeroT digitMulT)
open ChangedLevelExponentPacketValidity (digitMul_units digitMul_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem zero_bit {a : PTm n} (h : Γ ⊢[PRAAx] a ≐ zero) : Γ ⊢[PRAAx] nonzeroT a ≐ zero :=
  Common.eqb_compl_zero_of_eq h

theorem successor_bit {a e : PTm n} (h : Γ ⊢[PRAAx] a ≐ succ e) : Γ ⊢[PRAAx] nonzeroT a ≐ one :=
  Common.eqb_compl_one_of_ne (.impI (succ_ne_zero (h.wk.eqSymm.eqTrans Prf.hyp0)))

theorem zero_of_zero_bit {a : PTm n} (h : Γ ⊢[PRAAx] nonzeroT a ≐ zero) : Γ ⊢[PRAAx] a ≐ zero :=
  Common.eq_of_eqb_compl_zero h

theorem digit_product_one (m : PTm n) : Γ ⊢[PRAAx] digitMulT m one one ≐ one :=
  (digitMul_units m one one (successor_bit (.eqRefl one)) (successor_bit (.eqRefl one))).eqTrans
    (congrSucc ((congrAp2 remF ((congrAdd (monus_self one) (monus_self one)).eqTrans (add_zero zero))
      (.eqRefl m)).eqTrans (rem_zero m)))

theorem digit_product_comm (m a b : PTm n) :
    Γ ⊢[PRAAx] digitMulT m a b ≐ digitMulT m b a :=
  congrMul (mul_comm _ _) (congrAdd (.eqRefl _) (congrAp2 remF (add_comm _ _) (.eqRefl _)))

theorem digit_product_zero_left (m a b : PTm n) (ha : Γ ⊢[PRAAx] nonzeroT a ≐ zero) :
    Γ ⊢[PRAAx] digitMulT m a b ≐ zero :=
  (digit_product_comm m a b).eqTrans (digitMul_zero_right m b a ha)

theorem subst_nonzeroT {k : ℕ} (σ : Fin n → PTm k) (a : PTm n) :
    Syn.subst σ (nonzeroT a) = nonzeroT (Syn.subst σ a) := by
  simp only [nonzeroT,PTm.subst_monus,subst_eqb,PTm.subst_succ,PTm.subst_zero]

theorem subst_digitMulT {k : ℕ} (σ : Fin n → PTm k) (h a b : PTm n) :
    Syn.subst σ (digitMulT h a b) = digitMulT (Syn.subst σ h) (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [digitMulT,PTm.subst_mul,PTm.subst_add,PTm.subst_monus,subst_ap2,
    PTm.subst_succ,PTm.subst_zero,subst_nonzeroT]

theorem digit_product_congr (m : PTm n) {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] digitMulT m a b ≐ digitMulT m a' b' := by
  ipra_congr (digitMulT (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl m,ha,hb] using [subst_digitMulT]

theorem unit_product_bit (m a b : PTm n)
    (ha : Γ ⊢[PRAAx] nonzeroT a ≐ one) (hb : Γ ⊢[PRAAx] nonzeroT b ≐ one) :
    Γ ⊢[PRAAx] nonzeroT (digitMulT m a b) ≐ one :=
  successor_bit (digitMul_units m a b ha hb)

theorem digit_product_bound (m a b : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) :
    Γ ⊢[PRAAx] lt (digitMulT m a b) (succ m) := by
  refine .orE (eq_or_ne a zero) ?_ ?_
  · exact lt_congr (digit_product_zero_left m a b (zero_bit Prf.hyp0)).eqSymm (.eqRefl _) (zero_lt_succ m)
  · let Δ := neg (a ≐ zero) :: Γ
    have ha : Δ ⊢[PRAAx] nonzeroT a ≐ one := Common.eqb_compl_one_of_ne Prf.hyp0
    refine .orE (eq_or_ne b zero) ?_ ?_
    · exact lt_congr (digitMul_zero_right m a b (zero_bit Prf.hyp0)).eqSymm (.eqRefl _) (zero_lt_succ m)
    · exact lt_congr (digitMul_units m a b ha.wk (Common.eqb_compl_one_of_ne Prf.hyp0)).eqSymm (.eqRefl _)
        (Common.succ_le_succ (rem_lt' hm.wk.wk _))

private theorem decoded (m a b : PTm n)
    (ha : Γ ⊢[PRAAx] nonzeroT a ≐ one) (hb : Γ ⊢[PRAAx] nonzeroT b ≐ one) :
    Γ ⊢[PRAAx] monus (digitMulT m a b) one ≐ rem (monus a one+monus b one) m :=
  (congrMonus (digitMul_units m a b ha hb) (.eqRefl one)).eqTrans
    ((succ_monus_succ _ zero).eqTrans (monus_zero _))

private theorem grouped (m a b c d : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (ha : Γ ⊢[PRAAx] nonzeroT a ≐ one) (hb : Γ ⊢[PRAAx] nonzeroT b ≐ one)
    (hc : Γ ⊢[PRAAx] nonzeroT c ≐ one) (hd : Γ ⊢[PRAAx] nonzeroT d ≐ one) :
    Γ ⊢[PRAAx] digitMulT m (digitMulT m a b) (digitMulT m c d) ≐
      succ (rem ((monus a one+monus b one)+(monus c one+monus d one)) m) :=
  (digitMul_units m _ _ (unit_product_bit m a b ha hb) (unit_product_bit m c d hc hd)).eqTrans
    (congrSucc ((congrAp2 remF (congrAdd (decoded m a b ha hb) (decoded m c d hc hd)) (.eqRefl m)).eqTrans
      (rem_add_rems (monus a one+monus b one) (monus c one+monus d one) hm).eqSymm))

/-- The unit digit of a product of two character laws is multiplicative. -/
theorem digit_product_interchange (m a b c d : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (ha : Γ ⊢[PRAAx] nonzeroT a ≐ one) (hb : Γ ⊢[PRAAx] nonzeroT b ≐ one)
    (hc : Γ ⊢[PRAAx] nonzeroT c ≐ one) (hd : Γ ⊢[PRAAx] nonzeroT d ≐ one) :
    Γ ⊢[PRAAx] digitMulT m (digitMulT m a b) (digitMulT m c d) ≐
      digitMulT m (digitMulT m a c) (digitMulT m b d) :=
  (grouped m a b c d hm ha hb hc hd).eqTrans
    ((congrSucc (congrAp2 remF (by ipra_ring) (.eqRefl m))).eqTrans
      (grouped m a c b d hm ha hc hb hd).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterDigitProduct
