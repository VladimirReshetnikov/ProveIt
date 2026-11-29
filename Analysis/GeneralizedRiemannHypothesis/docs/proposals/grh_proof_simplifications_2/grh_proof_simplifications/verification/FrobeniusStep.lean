import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Div

/-! One first-order calculation in a truncated curvilinear group law.
Use polynomials in S over k[T]. Congruence modulo (T^d,S^d) is expressed below
by divisibility of the coefficients in S by T^d at every degree less than d. -/

namespace Curvilinear

open Polynomial

variable {k : Type*} [Field k]

/-- By the chain rule, the coefficient of S in H(F(T,S)) is H'(T) times [S]F. -/
theorem linearCoeff_of_composition (H : k[X]) (F : (k[X])[X])
    (horigin : F.eval 0 = X) :
    ((H.map C).comp F).coeff 1 = F.coeff 1 * H.derivative := by
  have readOne (Q : (k[X])[X]) : Q.derivative.eval 0 = Q.coeff 1 := by
    simp [← coeff_zero_eq_eval_zero, coeff_derivative]
  rw [← readOne, derivative_comp, eval_mul, readOne, eval_comp, horigin,
      derivative_map, eval_map, eval₂_C_X]

/-- A tangent-vanishing primitive polynomial in k[T]/T^d is a polynomial in T^p.
The group law and the polynomial are represented by ordinary polynomials, using
the actual two-variable truncated congruence. -/
theorem expand_of_primitive_zero_tangent {p d : ℕ} [Fact p.Prime] [CharP k p]
    (hd : 1 < d) (H : k[X]) (F : (k[X])[X]) (hdeg : H.natDegree < d)
    (horigin : F.eval 0 = X) (hunit : (F.coeff 1).coeff 0 ≠ 0) (ht : H.coeff 1 = 0)
    (hprimitive : ∀ j < d, X ^ d ∣
      (((H.map C).comp F - C H - H.map C).coeff j)) :
    expand k p (contract p H) = H := by
  refine expand_contract p ?_ (Fact.out : p.Prime).ne_zero
  have hcoeff := hprimitive 1 hd
  have hmul : X ^ d ∣ F.coeff 1 * H.derivative := by
    simpa [linearCoeff_of_composition H F horigin, coeff_C, ht] using hcoeff
  have hx : ¬X ∣ F.coeff 1 := fun h => hunit (X_dvd_iff.mp h)
  have hdiv := prime_X.pow_dvd_of_dvd_mul_left d hx hmul
  by_contra hne
  have hle := natDegree_le_of_dvd hdiv hne
  rw [natDegree_X_pow] at hle
  have hsmall := natDegree_derivative_le H
  omega

end Curvilinear

#print axioms Curvilinear.linearCoeff_of_composition
#print axioms Curvilinear.expand_of_primitive_zero_tangent
