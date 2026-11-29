import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-! The single-edge identity used in the raw-substitution weight proof.
All weights are multiplied by the common denominator q * P^ell.
The cyclic-index observation is also in ProveIt, TwistingData.lean:350. -/

namespace FrobeniusWeight

private theorem cyclicPredecessor {N : ℕ} [NeZero N] (s i : ZMod N) :
    1 + (s - 1 - i).val = if s = i then N else (s - i).val := by
  zify
  simp [sub_right_comm, ZMod.cast_sub_one, sub_eq_zero]

/-- Exact potential difference on the entry whose copy is j = s - d.
The formula works in every commutative ring before introducing denominators. -/
theorem correctedEntry {R : Type*} [CommRing R] {N : ℕ} [NeZero N]
    (P row col : R) (j i : ZMod N) (d : ℕ) :
    P ^ (d + 1 + (j - 1 - i).val) * row - P ^ (d + (j - i).val) * col =
      P ^ d * (if j = i then P ^ N * row - col
               else P ^ (j - i).val * (row - col)) := by
  rw [Nat.add_assoc, cyclicPredecessor]
  by_cases h : j = i
  · subst j
    simp [pow_add]
    ring
  · simp [h, pow_add]
    ring

#print axioms correctedEntry
end FrobeniusWeight
