import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.Ring

namespace FiniteKatz
open PowerSeries Finset

/-- A fixed jet after substitution is a finite row applied to the input
coefficients. The parameter may lie in a larger coefficient ring. -/
theorem jet_row {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (y : PowerSeries K) (hy : y.constantCoeff = 0) (n : ℕ)
    (G : PowerSeries R) :
    (n.factorial : K) * coeff n (G.subst y) =
      ∑ k ∈ range (n+1), coeff k G • ((n.factorial : K) * coeff n (y^k)) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hy),
    finsum_eq_sum_of_support_subset _ (s := range (n+1)) ?_, mul_sum]
  · exact sum_congr rfl fun k _ ↦ by simp [Algebra.smul_def]; ring
  · intro k hk
    by_contra! h
    have hk' : n < k := by simpa using h
    have hz : coeff n (y^k) = 0 :=
      coeff_of_lt_order n ((ENat.natCast_lt_natCast.mpr hk').trans_le
        (le_order_pow_of_constantCoeff_eq_zero k hy))
    exact hk (by simp [hz])

/-- All n-jets lie in an R-submodule exactly when the first n+1 monomials
have jets in that submodule. Taking R to be a valuation ring and the
submodule to be a principal fractional ideal gives the row-content test. -/
theorem all_jets_mem_iff {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (y : PowerSeries K) (hy : y.constantCoeff = 0) (n : ℕ) (L : Submodule R K) :
    (∀ G : PowerSeries R, (n.factorial : K) * coeff n (G.subst y) ∈ L) ↔
      ∀ k ≤ n, (n.factorial : K) * coeff n (y^k) ∈ L := by
  constructor
  · intro h k _
    have hG := h ((X : PowerSeries R)^k)
    rw [subst_pow (R := R) (HasSubst.of_constantCoeff_zero' hy),
      subst_X (R := R) (HasSubst.of_constantCoeff_zero' hy)] at hG
    exact hG
  · intro h G
    rw [jet_row y hy]
    exact L.sum_mem fun k hk ↦ L.smul_mem _ (h k (by simpa [Nat.lt_succ_iff] using hk))

#print axioms jet_row
#print axioms all_jets_mem_iff
end FiniteKatz
