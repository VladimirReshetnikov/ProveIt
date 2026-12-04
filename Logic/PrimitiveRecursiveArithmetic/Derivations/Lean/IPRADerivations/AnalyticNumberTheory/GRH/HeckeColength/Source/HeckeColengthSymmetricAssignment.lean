import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Symmetric-power coefficients from ordered factor assignments

Sum the original matrix-entry products over ordered choices of an
output row for each linear factor. A choice contributes at the
requested monomial exactly when it has the required row histogram.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSymmetricAssignment

open scoped BigOperators
open MvPolynomial

set_option autoImplicit false

variable {K : Type*} [CommRing K] {n d : ℕ}

/-- The exponent of a row is its occurrence count in the chosen
list of output rows. -/
def rowHistogram (f : Fin n → Fin d) (r : Fin d) : ℕ :=
  ∑ i : Fin n, if f i = r then 1 else 0

private theorem prod_factor_monomials (A : Fin d → Fin d → K) (columns rows : Fin n → Fin d)
    (s : Finset (Fin n)) :
    (∏ i ∈ s, C (A (rows i) (columns i)) * X (R := K) (rows i)) =
      monomial (∑ i ∈ s, Finsupp.single (rows i) 1) (∏ i ∈ s, A (rows i) (columns i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s fresh ih =>
    rw [Finset.prod_insert fresh, ih, Finset.sum_insert fresh, Finset.prod_insert fresh,
      C_mul_X_eq_monomial, monomial_mul]

/-- The coefficient of the product of the literal linear factors is
the sum of the literal products passing the row-histogram test. -/
theorem coefficient_eq_assignment_sum (A : Fin d → Fin d → K) (columns : Fin n → Fin d)
    (α : Fin d →₀ ℕ) :
    coeff α (∏ i : Fin n, ∑ r : Fin d, C (A r (columns i)) * X r) =
      ∑ rows : Fin n → Fin d, if ∀ r, rowHistogram rows r = α r then ∏ i, A (rows i) (columns i) else 0 := by
  classical
  rw [Fintype.prod_sum, coeff_sum]
  refine Finset.sum_congr rfl fun rows _ => ?_
  rw [prod_factor_monomials, coeff_monomial]
  have h : (∑ i : Fin n, Finsupp.single (rows i) (1 : ℕ)) = α ↔ ∀ r, rowHistogram rows r = α r := by
    rw [Finsupp.ext_iff]
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, rowHistogram]
  simp only [h]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSymmetricAssignment
