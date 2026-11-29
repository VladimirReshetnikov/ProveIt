import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap

namespace SphericalMoments

open Module Polynomial
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The scalar moments against an adjoint-cyclic vector detect every vector. -/
theorem eq_zero_of_moments (U A : End ℂ V) (x y : V)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hermitian : ∀ v w, B v w = star (B w v))
    (nondeg : ∀ v ≠ (0 : V), B v v ≠ 0)
    (adj : ∀ v w, B (A v) w = B v (U w))
    (spanA : Submodule.span ℂ (Set.range fun j : ℕ => (A ^ j) x) = ⊤)
    (moments : ∀ j : ℕ, B x ((U ^ j) y) = 0) : y = 0 := by
  have move (j : ℕ) (v : V) : B ((A ^ j) x) v = B x ((U ^ j) v) := by
    induction j generalizing v with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' A, Module.End.mul_apply, adj, ih, pow_succ U, Module.End.mul_apply]
  have vanishes (j : ℕ) : B y ((A ^ j) x) = 0 := by
    rw [hermitian, move, moments, star_zero]
  have sub : Submodule.span ℂ (Set.range fun j : ℕ => (A ^ j) x) ≤ LinearMap.ker (B y) :=
    Submodule.span_le.mpr (by rintro v ⟨j, rfl⟩; exact vanishes j)
  rw [spanA] at sub
  by_contra hy
  exact nondeg y hy (sub (Submodule.mem_top (x := y)))

/-- For any test polynomial, a scalar-moment recurrence detects precisely whether
the polynomial annihilates the input vector. -/
theorem polynomial_annihilates_iff (U A : End ℂ V) (x : V)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hermitian : ∀ v w, B v w = star (B w v))
    (nondeg : ∀ v ≠ (0 : V), B v v ≠ 0)
    (adj : ∀ v w, B (A v) w = B v (U w))
    (spanA : Submodule.span ℂ (Set.range fun j : ℕ => (A ^ j) x) = ⊤)
    (F : Polynomial ℂ) :
    (aeval U F) x = 0 ↔ ∀ j : ℕ, B x ((U ^ j) ((aeval U F) x)) = 0 := by
  constructor
  · intro h j
    simp [h]
  · exact eq_zero_of_moments U A x _ B hermitian nondeg adj spanA

end SphericalMoments

#print axioms SphericalMoments.polynomial_annihilates_iff
