import IPRADerivations.AnalyticNumberTheory.PowerCleared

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

private theorem excess (N β : PTm n) (h : Γ ⊢[PRAAx] lt (num 11*β) N) :
    Γ ⊢[PRAAx] lt (pw two β*pw (num 14) N) (pw (num 15) N) := by
  let p := num 11*β
  let d := monus N p
  let C := pw two β*pw (num 14) p
  have dpos : Γ ⊢[PRAAx] le one d := Common.one_le_monus_of_lt p N h
  have deq := Common.pos_of_one_le dpos
  have base : Γ ⊢[PRAAx] lt (num 14) (num 15) := le_refl _
  have strict : Γ ⊢[PRAAx] lt (pw (num 14) d) (pw (num 15) d) :=
    lt_congr (congrAp2 powF deq.eqSymm (.eqRefl _)) (congrAp2 powF deq.eqSymm (.eqRefl _))
      (AnalyticNumberTheory.PowerCleared.pw_lt_pw (pred d) base)
  have positive : Γ ⊢[PRAAx] le one C := Common.one_le_mul _ _
    (pw_one_le Common.one_le_two β) (pw_one_le (Common.one_le_succ (num 13)) p)
  have hN : Γ ⊢[PRAAx] N ≐ p+d := eq_add_of_le (le_of_lt h)
  have shift (b : PTm n) : Γ ⊢[PRAAx] pw b N ≐ pw b p*pw b d :=
    (congrAp2 powF hN (.eqRefl _)).eqTrans (pw_add b p d)
  have left : Γ ⊢[PRAAx] pw two β*pw (num 14) N ≐ C*pw (num 14) d :=
    (congrMul (.eqRefl _) (shift (num 14))).eqTrans (mul_assoc _ _ _).eqSymm
  exact lt_congr left.eqSymm (shift (num 15)).eqSymm
    (lt_of_lt_of_le (Order.mul_lt_mul_left positive strict)
      (mul_le_mul_right (pw (num 15) d) (blocks β)))

/-- The cleared center comparison yields the exact counted-disk root
budget, without a logarithm in the object derivation. -/
theorem count_of_cleared_center (N β : PTm n)
    (h : Γ ⊢[PRAAx] le (pw (num 15) N) (pw two β*pw (num 14) N)) :
    Γ ⊢[PRAAx] le N (num 11*β) :=
  .orE (lt_or_le (num 11*β) N)
    (le_lt_absurd _ h.wk (excess N β Prf.hyp0)) Prf.hyp0

theorem count_of_cleared_center_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (le (pw (num 15) (var 0)) (pw two (var 1)*pw (num 14) (var 0)) ⟶
      le (var 0) (num 11*var 1)) :=
  closeUniv 2 (.impI (count_of_cleared_center _ _ Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskRootCountArithmetic
