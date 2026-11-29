import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! Two finite-dimensional linear algebra steps in the spherical Hecke argument.
The cyclicity and pairing facts below also apply in infinite dimension. -/
namespace SphericalDefect

open Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A left eigenfunctional is detected by any cyclic vector. -/
theorem leftEigen_detected (U : End ℂ V) (x : V)
    (cyclic : Submodule.span ℂ (Set.range fun j : ℕ => (U ^ j) x) = ⊤)
    (L : V →ₗ[ℂ] ℂ) (hL : L ≠ 0) (c : ℂ) (hUL : ∀ z, L (U z) = c * L z) :
    L x ≠ 0 := by
  intro hx
  have vanishes (j : ℕ) : L ((U ^ j) x) = 0 := by
    induction j with
    | zero => simpa using hx
    | succ j ih => simp [pow_succ', hUL, ih]
  have hker : Submodule.span ℂ (Set.range fun j : ℕ => (U ^ j) x) ≤ LinearMap.ker L :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact vanishes j)
  rw [cyclic] at hker
  apply hL
  ext y
  exact hker (Submodule.mem_top (x := y))

/-- Suppose U - C is a nonzero multiple of the rank-one map
z ↦ B(x,C z) x. A C-eigenvector v for a nonzero eigenvalue gives an adjoint
U-eigenvector, encoded by the left eigenfunctional B(v,-).
Then that eigenvalue has no left eigenfunctional for U. -/
theorem noCommonEigenvalue
    (U C : End ℂ V) (x : V)
    (cyclic : Submodule.span ℂ (Set.range fun j : ℕ => (U ^ j) x) = ⊤)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hermitian : ∀ y z, B y z = star (B z y))
    (nondeg : ∀ v ≠ (0 : V), B v v ≠ 0)
    (a : ℂ) (ha : a ≠ 0)
    (defect : ∀ z, U z - C z = (a * B x (C z)) • x)
    (c : ℂ) (hc : c ≠ 0) (v : V) (hv : v ≠ 0) (eigen : C v = c • v)
    (d : ℂ) (adjointEigen : ∀ z, B v (U z) = d * B v z) :
    ¬ ∃ L : V →ₗ[ℂ] ℂ, L ≠ 0 ∧ ∀ z, L (U z) = c * L z := by
  rintro ⟨L, hL, hUL⟩
  have hLx := leftEigen_detected U x cyclic L hL c hUL
  have hBv : B v ≠ 0 := by
    intro h
    exact nondeg v hv (by simp [h])
  have hBx := leftEigen_detected U x cyclic (B v) hBv d adjointEigen
  have hxv : B x v ≠ 0 := by simpa [hermitian x v] using hBx
  have h := congrArg L (defect v)
  simp [eigen, hUL, smul_eq_mul, ha, hc, hxv, hLx] at h

/-- Every adjoint eigenvalue on the cyclic space is strictly outside the
circle of squared radius α when UU' - αI is a positive rank-one form at x. -/
theorem strictRadius
    (U U' : End ℂ V) (x : V)
    (cyclic : Submodule.span ℂ (Set.range fun j : ℕ => (U ^ j) x) = ⊤)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hermitian : ∀ y z, B y z = star (B z y))
    (positive : ∀ v ≠ (0 : V), 0 < (B v v).re)
    (adj : ∀ y z, B y (U z) = B (U' y) z)
    (α κ : ℝ) (hκ : 0 < κ)
    (gram : ∀ z, U (U' z) = (α : ℂ) • z + ((κ : ℂ) * B x z) • x)
    (c : ℂ) (y : V) (hy : y ≠ 0) (eigen : U' y = c • y) :
    α < ‖c‖ ^ 2 := by
  have hBy : B y ≠ 0 := by
    intro h
    have := positive y hy
    simp [h] at this
  have hLS (z : V) : B y (U z) = star c * B y z := by
    simp [adj, eigen, smul_eq_mul]
  have hyx := leftEigen_detected U x cyclic (B y) hBy (star c) hLS
  have heq := adj y (U' y)
  rw [gram, eigen] at heq
  simp [smul_eq_mul] at heq
  have hprod : B x y * B y x = (‖B y x‖ ^ 2 : ℝ) := by
    rw [hermitian x y, mul_comm]
    simpa using Complex.mul_conj' (B y x)
  have hcprod : c * (starRingEnd ℂ) c = (‖c‖ ^ 2 : ℝ) := by
    simpa using Complex.mul_conj' c
  have eqr : α * (B y y).re + κ * ‖B y x‖ ^ 2 = ‖c‖ ^ 2 * (B y y).re := by
    rw [mul_assoc (κ : ℂ), hprod, ← mul_assoc, hcprod] at heq
    simpa [← Complex.ofReal_pow] using congrArg Complex.re heq
  have hxpos : 0 < κ * ‖B y x‖ ^ 2 := mul_pos hκ (sq_pos_of_pos (norm_pos_iff.mpr hyx))
  exact lt_of_mul_lt_mul_right (a := (B y y).re) (by linarith [eqr]) (le_of_lt (positive y hy))

end SphericalDefect
#print axioms SphericalDefect.noCommonEigenvalue

#print axioms SphericalDefect.strictRadius
