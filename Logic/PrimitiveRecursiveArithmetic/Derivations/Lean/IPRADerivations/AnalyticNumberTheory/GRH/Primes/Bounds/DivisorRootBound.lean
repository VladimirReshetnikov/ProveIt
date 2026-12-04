import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.DivisorSums.TauParity
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.DivisorSums.DivisorSwap
import IPRADerivations.AnalyticNumberTheory.Sieve.Counting.SievePrimes

/-!
# Divisor pairs and the integer square root

Every positive divisor of `m ≥ 1` has either itself or its cofactor at most
`isqrt m`. The divisor involution exchanges the two counts. This bounds the
library's exact divisor count `TauParity.tau m` by `2 * isqrt m` in iPRA.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.ConvolutionAssoc (dv)
open LeanProofs.IPRA.AnalyticNumberTheory.DirichletLeibniz (cvB cv_at)
open LeanProofs.IPRA.AnalyticNumberTheory.DivisorSwap (SB TB inst2_SB inst2_TB div_swap)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePrimes (lowB inst2_lowB count_below)
open LeanProofs.IPRA.AnalyticNumberTheory.TauParity (tau)
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)
open scoped Fm

variable {k : Nat} {Γ : List (Fm PTm k)}

private abbrev smallBit (d m : PTm k) : PTm k := sg (monus (succ (isqrt m)) d)

private abbrev smallB : PTm 3 := smallBit (var 0) (var 2)

private theorem inst3_smallB (d q m : PTm k) : inst3 smallB d q m = smallBit d m := by
  simp [smallB, smallBit, inst3, isqrt]

private theorem tau_term (d m : PTm k) :
    Γ ⊢[PRAAx] inst2 (cvB (succ zero) (succ zero)) d (pairT m zero) ≐ dv d m := by
  refine (cv_at (succ zero) (succ zero) d m zero).eqTrans ?_
  simp only [inst2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact (congrMul (.eqRefl _) (one_mul _)).eqTrans (Common.mul_one_right _)

private theorem small_divisor_at (d m : PTm k) :
    inst2 (SB smallB) d m = dv d m * smallBit d m := by
  rw [inst2_SB, inst3_smallB]

private theorem small_cofactor_at (d m : PTm k) :
    inst2 (TB smallB) d m = dv d m * smallBit (quo m d) m := by
  rw [inst2_TB, inst3_smallB]

private theorem one_factor_small {d m : PTm k} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (hm : Γ ⊢[PRAAx] dvd d m) : Γ ⊢[PRAAx] le d (isqrt m) ⋎ le (quo m d) (isqrt m) := by
  let h := isqrt m
  let q := quo m d
  have balance : Γ ⊢[PRAAx] m ≐ d * q := DiophantineNumberTheory.Coprime.eq_of_dvd' hd hm
  have step := (succ_eq_add_one (Γ := Γ) h).eqSymm
  have ceiling := lt_congr (.eqRefl _) (congrMul step step) (lt_isqrt_succ_sq m)
  refine .orE (lt_or_le h d) ?_ (.orI₁ Prf.hyp0)
  refine .orE (lt_or_le h q) ?_ (.orI₂ Prf.hyp0)
  have product : (lt h q :: lt h d :: Γ) ⊢[PRAAx] le (succ h * succ h) (d * q) :=
    Common.mul_le_mul Prf.hyp1 Prf.hyp0
  exact le_lt_absurd _ (le_congr (.eqRefl _) balance.wk.wk.eqSymm product) ceiling.wk.wk

private theorem small_bit_one {d m : PTm k} (h : Γ ⊢[PRAAx] le d (isqrt m)) :
    Γ ⊢[PRAAx] smallBit d m ≐ succ zero :=
  AnalyticNumberTheory.Totatives.sg_lt (Order.lt_succ_of_le h)

private theorem small_mask_cover (d m : PTm k) :
    Γ ⊢[PRAAx] le (dv d m) (dv d m * smallBit d m + dv d m * smallBit (quo m d) m) := by
  refine AnalyticNumberTheory.DivisorCases.divisor_orE (d := d) (N := m) (Common.le_of_eq_zero Prf.hyp0) ?_
  refine .orE (one_factor_small Prf.hyp1 Prf.hyp0) ?_ ?_
  · exact le_congr (.eqRefl _) (congrAdd
      ((congrMul (.eqRefl _) (small_bit_one Prf.hyp0)).eqTrans (Common.mul_one_right _)).eqSymm (.eqRefl _))
      (le_add_right _ _)
  · exact le_congr (.eqRefl _) (congrAdd (.eqRefl _)
      ((congrMul (.eqRefl _) (small_bit_one Prf.hyp0)).eqTrans (Common.mul_one_right _)).eqSymm)
      (le_add_left _ _)

private abbrev smallDivisors (m : PTm k) : PTm k := ap2 (sumF (SB smallB)) (succ m) m
private abbrev smallCofactors (m : PTm k) : PTm k := ap2 (sumF (TB smallB)) (succ m) m

private theorem tau_le_mask_sum (m : PTm k) : Γ ⊢[PRAAx] le (tau m) (smallDivisors m + smallCofactors m) := by
  refine le_congr (.eqRefl _) (sum_add (SB smallB) (TB smallB) (succ m) m)
    (sum_le_params (cvB (succ zero) (succ zero)) (addBody (SB smallB) (TB smallB))
      (pairT m zero) m (succ m) (.allI (.impI ?_)))
  rw [shift_pairT, show Syn.shift (zero : PTm k) = zero by simp [Syn.shift], inst2_addBody,
    small_divisor_at, small_cofactor_at]
  exact le_congr (tau_term _ _).eqSymm (.eqRefl _) (small_mask_cover _ _)

private theorem small_divisor_count_le (m : PTm k) : Γ ⊢[PRAAx] le (smallDivisors m) (isqrt m) := by
  have first : Γ ⊢[PRAAx] inst2 (SB smallB) zero m ≐ zero := by
    rw [small_divisor_at]
    exact mul_eq_zero_of_left (mul_eq_zero_of_left sg_zero)
  have drop_first := (sum_shift (SB smallB) m m).eqTrans ((congrAdd first (.eqRefl _)).eqTrans (zero_add _))
  refine le_congr drop_first.eqSymm (.eqRefl _) (le_trans ?_ (count_below m (isqrt m)))
  refine sum_le_params (shiftBody (SB smallB)) lowB m (isqrt m) m (.allI (.impI ?_))
  rw [inst2_shiftBody, small_divisor_at, inst2_lowB,
    show Syn.shift (isqrt m) = isqrt (Syn.shift m) by simp [isqrt, Syn.shift]]
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  have divisor_bit_le : Δ ⊢[PRAAx] le (dv (succ (var 0)) (Syn.shift m)) (succ zero) :=
    le_congr (.eqRefl _) (one_mul _) (Common.mul_le_mul (Common.sg_le_one _) (Common.eqb_le_one _ _))
  exact le_congr (.eqRefl _) ((one_mul _).eqTrans (Common.congrSg (succ_monus_succ _ _)))
    (mul_le_mul_right _ divisor_bit_le)

/-- The exact divisor count of a positive integer is at most twice its integer square root. -/
theorem tau_le_twice_isqrt {m : PTm k} (hm : Γ ⊢[PRAAx] le (succ zero) m) :
    Γ ⊢[PRAAx] le (tau m) (num 2 * isqrt m) := by
  have equal := div_swap smallB (Common.pos_of_one_le hm)
  have small := small_divisor_count_le (Γ := Γ) m
  exact le_trans (le_congr (.eqRefl _) (congrAdd (.eqRefl _) equal.eqSymm) (tau_le_mask_sum m))
    (le_congr (.eqRefl _) ((succ_mul (succ zero) (isqrt m)).eqTrans
      (congrAdd (one_mul _) (.eqRefl _))).eqSymm (Common.add_le_add small small))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
