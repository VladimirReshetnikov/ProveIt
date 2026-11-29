import FilteredFactor
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

namespace GRHReview

open MvPolynomial Polynomial Matrix Finset Fintype

variable {k N : Type*} [Field k] [Fintype N] [DecidableEq N] {n : ℕ}

/-- An isolated replay of the exact coefficient-degree step in
`HasNoSmallRelations.inv_scalar_on_blocks`. The determinant calculation
providing `h_total` and all other parts of the source proof remain unchanged. -/
theorem killingPolynomial_monomial_degree
    (y : Matrix N N (MvPolynomial (Fin n) k))
    {p q : (MvPolynomial (Fin n) k)[X]} (hq : y.charpoly = p * q)
    (h_total : ((optionEquivLeft k (Fin n)).symm y.charpoly).totalDegree ≤ card N)
    {α : Fin n →₀ ℕ} (hα : (p.coeff 0).coeff α ≠ 0) :
    ∑ i, α i ≤ p.natDegree := by
  calc
    ∑ i, α i ≤ (p.coeff 0).totalDegree := by
      simpa [α.sum_fintype] using le_totalDegree (mem_support_iff.mpr hα)
    _ ≤ p.natDegree := coeff_zero_totalDegree_le_of_dvd y.charpoly_monic.ne_zero
      ⟨q, hq⟩ (by simpa [flatten, y.charpoly_natDegree_eq_dim] using h_total)

#print axioms killingPolynomial_monomial_degree

end GRHReview
