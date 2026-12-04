import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PowerCleared

/-! # Cleared root count at the report radii

The ratio of the outer and selected disk radii is 15/14. The
inequality below gives the exact factor eleven in the report's root
count by multiplying out the rational comparison.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskRootCountArithmetic

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem eleven_block :
    Γ ⊢[PRAAx] le (two*pw (num 14) (num 11)) (pw (num 15) (num 11)) := by
  have h : Γ ⊢[PRAAx] le (two*num (14^11)) (num (15^11)) :=
    le_of_eq_add (d := num (15^11-2*14^11)) (by ipra_ring)
  exact le_congr (congrMul (.eqRefl _) (pw_numeral 14 11).eqSymm) (pw_numeral 15 11).eqSymm h

private theorem blocks (β : PTm n) :
    Γ ⊢[PRAAx] le (pw two β*pw (num 14) (num 11*β)) (pw (num 15) (num 11*β)) := by
  have left := (pw_mul_bases (Γ := Γ) two (pw (num 14) (num 11)) β).eqTrans
    (congrMul (.eqRefl _) (pw_pow (num 14) (num 11) β))
  exact le_congr left (pw_pow (num 15) (num 11) β) (pw_le_pw β eleven_block)

private theorem excess_with_block (N β K : PTm n) (hK : Γ ⊢[PRAAx] le one K)
    (hblock : Γ ⊢[PRAAx] le (K*(pw two β*pw (num 14) (num 11*β))) (pw (num 15) (num 11*β)))
    (h : Γ ⊢[PRAAx] lt (num 11*β) N) :
    Γ ⊢[PRAAx] lt (K*(pw two β*pw (num 14) N)) (pw (num 15) N) := by
  let p := num 11*β
  let d := monus N p
  let C := K*(pw two β*pw (num 14) p)
  have dpos : Γ ⊢[PRAAx] le one d := Common.one_le_monus_of_lt p N h
  have deq := Common.pos_of_one_le dpos
  have base : Γ ⊢[PRAAx] lt (num 14) (num 15) := le_refl _
  have strict : Γ ⊢[PRAAx] lt (pw (num 14) d) (pw (num 15) d) :=
    lt_congr (congrAp2 powF deq.eqSymm (.eqRefl _)) (congrAp2 powF deq.eqSymm (.eqRefl _))
      (AnalyticNumberTheory.PowerCleared.pw_lt_pw (pred d) base)
  have positive : Γ ⊢[PRAAx] le one C := Common.one_le_mul _ _ hK
    (Common.one_le_mul _ _ (pw_one_le Common.one_le_two β) (pw_one_le (Common.one_le_succ (num 13)) p))
  have hN : Γ ⊢[PRAAx] N ≐ p+d := eq_add_of_le (le_of_lt h)
  have shift (b : PTm n) : Γ ⊢[PRAAx] pw b N ≐ pw b p*pw b d :=
    (congrAp2 powF hN (.eqRefl _)).eqTrans (pw_add b p d)
  have left : Γ ⊢[PRAAx] K*(pw two β*pw (num 14) N) ≐ C*pw (num 14) d :=
    (congrMul (.eqRefl K) (congrMul (.eqRefl _) (shift (num 14)))).eqTrans (by unfold C; ipra_ring)
  exact lt_congr left.eqSymm (shift (num 15)).eqSymm
    (lt_of_lt_of_le (Order.mul_lt_mul_left positive strict)
      (mul_le_mul_right (pw (num 15) d) hblock))

private theorem excess (N β : PTm n) (h : Γ ⊢[PRAAx] lt (num 11*β) N) :
    Γ ⊢[PRAAx] lt (pw two β*pw (num 14) N) (pw (num 15) N) :=
  lt_congr (one_mul _) (.eqRefl _)
    (excess_with_block N β one (le_refl _) (le_congr (one_mul _).eqSymm (.eqRefl _) (blocks β)) h)

/-- The cleared center comparison yields the exact counted-disk root
budget, without a logarithm in the object derivation. -/
theorem count_of_cleared_center (N β : PTm n)
    (h : Γ ⊢[PRAAx] le (pw (num 15) N) (pw two β*pw (num 14) N)) :
    Γ ⊢[PRAAx] le N (num 11*β) :=
  .orE (lt_or_le (num 11*β) N)
    (le_lt_absurd _ h.wk (excess N β Prf.hyp0)) Prf.hyp0

private theorem eleven_block_with_slack :
    Γ ⊢[PRAAx] le (num 17*(two*pw (num 14) (num 11))) (num 16*pw (num 15) (num 11)) := by
  have h : Γ ⊢[PRAAx] le (num 17*(two*num (14^11))) (num 16*num (15^11)) :=
    le_of_eq_add (d := num (16*15^11-17*2*14^11)) (by ipra_ring)
  exact le_congr (congrMul (.eqRefl _) (congrMul (.eqRefl _) (pw_numeral 14 11).eqSymm))
    (congrMul (.eqRefl _) (pw_numeral 15 11).eqSymm) h

private theorem slack_power (β : PTm n) (hβ : Γ ⊢[PRAAx] le (num 36) β) :
    Γ ⊢[PRAAx] le (num 8*pw (num 16) β) (pw (num 17) β) := by
  let d := monus β (num 36)
  have split : Γ ⊢[PRAAx] β ≐ num 36+d := eq_add_of_le hβ
  have e (b : PTm n) : Γ ⊢[PRAAx] pw b β ≐ pw b (num 36)*pw b d :=
    (congrAp2 powF split (.eqRefl _)).eqTrans (pw_add b (num 36) d)
  have fixed : Γ ⊢[PRAAx] le (num 8*pw (num 16) (num 36)) (pw (num 17) (num 36)) := by
    have base : Γ ⊢[PRAAx] le (num 8*num (16^36)) (num (17^36)) :=
      le_of_eq_add (d := num (17^36-8*16^36)) (by ipra_ring)
    exact le_congr (congrMul (.eqRefl _) (pw_numeral 16 36).eqSymm) (pw_numeral 17 36).eqSymm base
  have pair := AnalyticNumberTheory.PhiLower.le_mul_mono fixed (pw_le_pw d (le_succ_self (num 16)))
  exact le_congr ((mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (e (num 16)).eqSymm))
    (e (num 17)).eqSymm pair

private theorem blocks_with_slack (β : PTm n) (hβ : Γ ⊢[PRAAx] le (num 36) β) :
    Γ ⊢[PRAAx] le (num 8*(pw two β*pw (num 14) (num 11*β))) (pw (num 15) (num 11*β)) := by
  let W := pw two β*pw (num 14) (num 11*β)
  let B := pw (num 15) (num 11*β)
  let A := pw (num 16) β
  have split : Γ ⊢[PRAAx] pw (two*pw (num 14) (num 11)) β ≐ W :=
    (pw_mul_bases two (pw (num 14) (num 11)) β).eqTrans (congrMul (.eqRefl _) (pw_pow (num 14) (num 11) β))
  have eL : Γ ⊢[PRAAx] pw (num 17*(two*pw (num 14) (num 11))) β ≐ pw (num 17) β*W :=
    (pw_mul_bases _ _ _).eqTrans (congrMul (.eqRefl _) split)
  have eR : Γ ⊢[PRAAx] pw (num 16*pw (num 15) (num 11)) β ≐ A*B :=
    (pw_mul_bases _ _ _).eqTrans (congrMul (.eqRefl _) (pw_pow (num 15) (num 11) β))
  have paid := le_congr eL eR (pw_le_pw β eleven_block_with_slack)
  have grow : Γ ⊢[PRAAx] le ((num 8*A)*W) (A*B) :=
    le_trans (mul_le_mul_right W (slack_power β hβ)) paid
  have rearrange : Γ ⊢[PRAAx] (num 8*A)*W ≐ A*(num 8*W) := by ipra_ring
  exact Common.mul_cancel_le (c := A) (pw_one_le (Common.one_le_succ (num 15)) β)
    (le_congr rearrange (.eqRefl _) grow)

/-- For report-sized exponents, the same eleven-root count absorbs
eight extra units of center comparison. -/
theorem count_of_cleared_center_with_reserve (N β : PTm n)
    (hβ : Γ ⊢[PRAAx] le (num 36) β)
    (h : Γ ⊢[PRAAx] le (pw (num 15) N) (num 8*(pw two β*pw (num 14) N))) :
    Γ ⊢[PRAAx] le N (num 11*β) :=
  .orE (lt_or_le (num 11*β) N)
    (le_lt_absurd _ h.wk (excess_with_block N β (num 8) (Common.one_le_succ (num 7))
      (blocks_with_slack β hβ).wk Prf.hyp0)) Prf.hyp0

theorem count_of_cleared_center_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (le (pw (num 15) (var 0)) (pw two (var 1)*pw (num 14) (var 0)) ⟶
      le (var 0) (num 11*var 1)) :=
  closeUniv 2 (.impI (count_of_cleared_center _ _ Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskRootCountArithmetic
