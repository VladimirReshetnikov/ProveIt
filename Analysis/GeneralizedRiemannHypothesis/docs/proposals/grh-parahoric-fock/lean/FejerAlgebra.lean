import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range

/-! Finite identities used by the circle average for weighted Fock norms.
The analytic comparison and convergence theorem are proved in the paper. -/

namespace FockApproximation

open Finset

/-- The surviving positive mode k is indexed by j with j+k ≤ n. -/
theorem surviving_indices (n k : ℕ) :
    (range (n + 1)).filter (fun j => j + k ≤ n) = range (n + 1 - k) := by
  ext j
  simp only [mem_filter, mem_range]
  omega

theorem surviving_count (n k : ℕ) :
    ((range (n + 1)).filter (fun j => j + k ≤ n)).card = n + 1 - k := by
  rw [surviving_indices, card_range]

/-- Before normalization, integration of the degree-k character leaves just
the pairs (i,j) such that k+i=j. This is the actual multiplier calculation. -/
theorem mode_coefficient (n k : ℕ) :
    (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        if j = k + i then (1 : ℕ) else 0) = n + 1 - k := by
  calc
    _ = ∑ i ∈ range (n + 1), if i + k ≤ n then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      rw [sum_ite_eq']
      simp [mem_range, Nat.add_comm, Nat.lt_succ_iff]
    _ = _ := by simpa [sum_boole] using surviving_count n k

section GeometricSum
variable {R : Type*} [CommRing R]

/-- The finite geometric-sum identity, valid even at z=1. -/
theorem telescope (z : R) (d : ℕ) :
    (1 - z) * (∑ j ∈ range d, z ^ j) = 1 - z ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- The undivided identity bounding the Fejér kernel away from 1.
Specialize w to the complex conjugate of z and d to n+1. -/
theorem fejer_product (z w : R) (d : ℕ) :
    ((1 - z) * (1 - w)) * ((∑ j ∈ range d, z ^ j) * (∑ j ∈ range d, w ^ j))
      = (1 - z ^ d) * (1 - w ^ d) := by
  rw [← telescope z d, ← telescope w d]
  ring

end GeometricSum
end FockApproximation

#print axioms FockApproximation.mode_coefficient
#print axioms FockApproximation.fejer_product
