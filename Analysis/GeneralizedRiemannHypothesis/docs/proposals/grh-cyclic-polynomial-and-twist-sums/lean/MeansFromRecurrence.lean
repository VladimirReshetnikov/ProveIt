import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! Recover the spherical-mean coefficients from the current pair of Hecke
recurrences. All differences below are cross multiplied. -/
open Module
namespace SphericalDefect

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Apply with h = q^j, w = q^(N-1-j), and β = α*q^N.
This extracts the action of UU' on each generator T_(j+1) and its
spherical mean from the two adjacent recurrences. -/
theorem recoverMean (U U' : End F V) (L : V →ₗ[F] F)
    (x y yNext : V) (q h w t α β : F)
    (hq : q ≠ 0) (hh : h ≠ 0) (hα : α ≠ 0) (scale : β = α * q * h * w)
    (normalized : L x = 1)
    (endpoint : U (U' x) = β • x)
    (meanAdjoint : ∀ z, L (U (U' z)) = β * L z)
    (forward : U y = h • (t • x - yNext))
    (backward : U' ((t / q) • x - h • yNext) = α • y) :
    U (U' yNext) = α • (yNext + ((w - 1) * t) • x) ∧
      (q * h * w - 1) * L yNext = (w - 1) * t := by
  have mapped := congrArg U backward
  simp only [map_sub, map_smul, endpoint, forward] at mapped
  have gram : U (U' yNext) = α • (yNext + ((w - 1) * t) • x) := by
    rw [scale] at mapped
    linear_combination (norm := match_scalars <;> field_simp [hq, hh] <;> ring) (-h⁻¹) • mapped
  refine ⟨gram, ?_⟩
  have paired := congrArg L gram
  simp only [meanAdjoint, map_add, map_smul, smul_eq_mul, normalized, mul_one, scale] at paired
  apply (mul_left_cancel₀ hα)
  linear_combination paired

end SphericalDefect

#print axioms SphericalDefect.recoverMean
