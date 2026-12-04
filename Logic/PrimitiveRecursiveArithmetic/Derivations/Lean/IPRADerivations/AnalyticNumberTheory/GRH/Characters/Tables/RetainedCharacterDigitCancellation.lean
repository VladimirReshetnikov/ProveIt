import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterDigitProduct

/-! Right cancellation on the positive digits of the original verifier. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterDigitCancellation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_mul)
open RawCharacterVerifier (nonzeroT digitMulT)
open ChangedLevelExponentPacketValidity (digitMul_units)
open RetainedCharacterDigitProduct (zero_bit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem digit_positive (a : PTm n) (ha : Γ ⊢[PRAAx] nonzeroT a ≐ one) : Γ ⊢[PRAAx] le one a := by
  change Γ ⊢[PRAAx] lt zero a
  refine Order.lt_of_le_of_ne (zero_le a) (.impI ?_)
  exact succ_ne_zero (ha.wk.eqSymm.eqTrans (zero_bit (Prf.eqSymm Prf.hyp0)))

private theorem as_succ (a : PTm n) (ha : Γ ⊢[PRAAx] nonzeroT a ≐ one) :
    Γ ⊢[PRAAx] a ≐ succ (monus a one) :=
  (eq_add_of_le (digit_positive a ha)).eqTrans ((add_comm _ _).eqTrans (succ_eq_add_one _).eqSymm)

private theorem exponent_lt (m a : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (ha : Γ ⊢[PRAAx] lt a (succ m)) : Γ ⊢[PRAAx] lt (monus a one) m := by
  have he := Order.le_of_lt_succ ha
  have b := Order.monus_le_of_le_add
    (le_congr (.eqRefl _) ((hm.eqTrans (succ_eq_add_one _)).eqTrans (add_comm _ _)) he)
  exact lt_congr (.eqRefl _) hm.eqSymm (Order.lt_succ_of_le b)

private theorem rem_add_cancel_right (m x y z : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hx : Γ ⊢[PRAAx] lt x m) (hy : Γ ⊢[PRAAx] lt y m) (hz : Γ ⊢[PRAAx] le z m)
    (h : Γ ⊢[PRAAx] rem (x+z) m ≐ rem (y+z) m) : Γ ⊢[PRAAx] x ≐ y := by
  let w := monus m z
  have zw : Γ ⊢[PRAAx] z+w ≐ m := (eq_add_of_le hz).eqSymm
  have step (a : PTm n) (ha : Γ ⊢[PRAAx] lt a m) : Γ ⊢[PRAAx] rem ((a+z)+w) m ≐ a := by
    have sum := (add_assoc a z w).eqTrans ((congrAdd (.eqRefl a) zw).eqTrans
      ((add_comm a m).eqTrans (congrAdd (Common.mul_one_right m).eqSymm (.eqRefl a))))
    exact (congrAp2 remF sum (.eqRefl m)).eqTrans ((rem_add_mul hm one a).eqTrans (rem_small hm ha))
  exact (step x hx).eqSymm.eqTrans ((rem_add_congr hm h (.eqRefl (rem w m))).eqTrans (step y hy))

/-- The literal digit product by a fixed nonzero unit digit is injective
on nonzero digits in the original radix range. -/
theorem digit_cancel_right (m a b c : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (ra : Γ ⊢[PRAAx] lt a (succ m)) (rb : Γ ⊢[PRAAx] lt b (succ m)) (rc : Γ ⊢[PRAAx] lt c (succ m))
    (ha : Γ ⊢[PRAAx] nonzeroT a ≐ one) (hb : Γ ⊢[PRAAx] nonzeroT b ≐ one)
    (hc : Γ ⊢[PRAAx] nonzeroT c ≐ one)
    (h : Γ ⊢[PRAAx] digitMulT m a c ≐ digitMulT m b c) : Γ ⊢[PRAAx] a ≐ b := by
  have h' := succ_inj ((digitMul_units m a c ha hc).eqSymm.eqTrans (h.eqTrans (digitMul_units m b c hb hc)))
  have cancel := rem_add_cancel_right m (monus a one) (monus b one) (monus c one) hm
    (exponent_lt m a hm ra) (exponent_lt m b hm rb) (le_of_lt (exponent_lt m c hm rc)) h'
  exact (as_succ a ha).eqTrans ((congrSucc cancel).eqTrans (as_succ b hb).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterDigitCancellation
