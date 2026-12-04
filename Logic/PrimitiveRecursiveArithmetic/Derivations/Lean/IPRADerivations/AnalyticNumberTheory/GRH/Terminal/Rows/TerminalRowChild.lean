import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowMultiplicity
import IPRADerivations.Core.BlockSum

/-!
# Radix children of terminal row selections

The extension block indexed by a word `v` consists of the words `v*b+r`
for `r < b`. This adds the new row at the least significant position.
It leaves the other selected rows in their original order.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowChild

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalRowMultiplicity (digitRows digit_rows_at subst_digitRows)
open TerminalRowOrdering (rowProduct row_product_cons)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The new lowest coefficient in the extension block is exactly the block offset. -/
theorem child_coef_zero (v : PTm n) {b r : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] coef b (v * b + r) zero ≐ r := by
  let a := v * b + r
  have qOne : Γ ⊢[PRAAx] quo a one ≐ a :=
    Division.quo_eq_mul (.eqRefl _) (one_mul a).eqSymm
  have q := (congrAp2 quoF (.eqRefl a) (pw_zero b)).eqTrans qOne
  exact (congrAp2 remF q (.eqRefl b)).eqTrans
    (BlockSum.qr_block (i := v) (Common.pos_of_one_le hb) hr).andE₂

/-- Every successor coefficient of the child is the corresponding coefficient of the parent. -/
theorem child_coef_succ (v i : PTm n) {b r : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] coef b (v * b + r) (succ i) ≐ coef b v i := by
  let a := v * b + r
  let d := pw b i
  have bPos := Common.pos_of_one_le hb
  have dPos := Common.pos_of_one_le (pw_one_le hb i)
  have power : Γ ⊢[PRAAx] pw b (succ i) ≐ b * d := (pw_succ b i).eqTrans (mul_comm d b)
  have quotient := (congrAp2 quoF (.eqRefl a) power).eqTrans
    (Division.div_mod_mul (x := a) bPos dPos).andE₁
  exact congrAp2 remF (quotient.eqTrans (congrAp2 quoF
    (BlockSum.qr_block (i := v) bPos hr).andE₁ (.eqRefl d))) (.eqRefl b)

/-- The child code fits the extended length whenever its parent fits. -/
theorem child_word_bound {b N v r : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hv : Γ ⊢[PRAAx] lt v (pw b N))
    (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] lt (v * b + r) (pw b (succ N)) := by
  have pos := Common.pos_of_one_le hb
  have hq := lt_congr (BlockSum.qr_block (i := v) pos hr).andE₁.eqSymm (.eqRefl _) hv
  exact lt_congr (.eqRefl _) ((pw_succ b N).eqTrans (mul_comm _ _)).eqSymm
    (Division.lt_mul_of_quo_lt pos hq)

/-- The first decoded row of a child is the newly selected row. -/
theorem child_rows_zero (N v : PTm n) {b r : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] entry (digitRows b (succ N) (v * b + r)) zero ≐ r :=
  (digit_rows_at b (v * b + r) (Order.lt_succ_of_le (zero_le N))).eqTrans (child_coef_zero v hb hr)

/-- Every later decoded row of a child is a decoded row of its parent. -/
theorem child_rows_succ (N v : PTm n) {b r i : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] lt r b) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (digitRows b (succ N) (v * b + r)) (succ i) ≐
      entry (digitRows b N v) i :=
  (digit_rows_at b (v * b + r) (Order.succ_le_succ hi)).eqTrans
    ((child_coef_succ v i hb hr).eqTrans (digit_rows_at b v hi).eqSymm)

/-- The weight of a radix child is the new row weight times its parent product. -/
theorem child_row_product (w : PTm 2) (N v x : PTm n) {b r : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] rowProduct w (digitRows b (succ N) (v * b + r)) (succ N) x ≐
      inst2 w r x * rowProduct w (digitRows b N v) N x := by
  refine row_product_cons _ _ _ _ _ _ (child_rows_zero N v hb hr) (.allI (.impI ?_))
  simpa only [Syn.shift, subst_digitRows, PTm.subst_mul, PTm.subst_add, ConciseIPRA.PTm.subst_succ]
    using child_rows_succ (Syn.shift N) (Syn.shift v) (Order.shift_one_le hb).wk
      (Order.shift_lt hr).wk Prf.hyp0

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowChild
