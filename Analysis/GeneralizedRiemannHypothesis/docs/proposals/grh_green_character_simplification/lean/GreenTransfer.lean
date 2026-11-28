import Mathlib.Algebra.Polynomial.Roots

/-! Transfer the source project's scalar q-binomial theorem to marked coefficients.
Take s to be its subspaces, d their dimensions and w their respective signs
times q to the corresponding triangular powers.  The input identity is over
the source's complex numbers; the output can use any commutative target ring
receiving those coefficients, including the complex dual numbers. -/
namespace GreenTransfer

open Finset Polynomial

theorem lift_factored_sum {K R I : Type*} [Field K] [Infinite K] [CommRing R]
    (f : K →+* R) (s : Finset I) (d : I → ℕ) (w : I → K) (Q : K) (n : ℕ)
    (source : ∀ u : K, ∑ i ∈ s, w i * u^(d i) =
      ∏ j ∈ range n, (1-Q^j*u)) (z : R) :
    ∑ i ∈ s, f (w i) * z^(d i) = ∏ j ∈ range n, (1-(f Q)^j*z) := by
  have pol : (∑ i ∈ s, C (w i) * X^(d i)) =
      ∏ j ∈ range n, (1 - C (Q^j) * X) := by
    apply Polynomial.funext
    intro u
    simpa [eval_finsetSum, eval_prod] using source u
  have e := congrArg (eval₂ f z) pol
  simpa [eval₂_finsetSum, eval₂_finsetProd, eval₂_mul, eval₂_pow] using e

#print axioms lift_factored_sum
end GreenTransfer
