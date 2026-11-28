import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Sum all distinct encodings of a subspace before enlarging to the ambient
tuple space. This directly replaces the one-encoding inequality in the source. -/
namespace TraceLattice

open scoped ENNReal
open ENNReal

theorem orbit_sum_le {S O X : Type*} [Fintype O] (encode : S × O → X)
    (hinj : Function.Injective encode) (mass : S → ℝ≥0∞) (weight : X → ℝ≥0∞)
    (hweight : ∀ p : S × O, mass p.1 ≤ weight (encode p)) :
    (Fintype.card O : ℝ≥0∞) * (∑' s, mass s) ≤ ∑' x, weight x := by
  calc
    _ = ∑' s : S, ∑' _ : O, mass s := by
      simp [tsum_fintype, Finset.sum_const, nsmul_eq_mul, ENNReal.tsum_mul_left]
    _ = ∑' p : S × O, mass p.1 := (ENNReal.tsum_prod' (f := fun p : S × O => mass p.1)).symm
    _ ≤ ∑' p : S × O, weight (encode p) := ENNReal.tsum_le_tsum hweight
    _ ≤ ∑' x, weight x := ENNReal.tsum_comp_le_tsum_of_injective hinj weight

#print axioms orbit_sum_le
end TraceLattice
