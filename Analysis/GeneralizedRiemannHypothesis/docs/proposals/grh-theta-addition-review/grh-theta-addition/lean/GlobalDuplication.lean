import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace GlobalDuplication
/-- Homogeneous unsquared duplication, including at the poles of the affine coordinate. -/
theorem entire_duplication (s t g : ℂ → ℂ) (a : ℂ)
    (hs : Differentiable ℂ s) (ht : Differentiable ℂ t) (h0 : s 0 = 0) (h1 : deriv s 0 = 1)
    (hadd : ∀ z w, s (z+w) * s (z-w) = s z^2 * t w^2 - t z^2 * s w^2)
    (hg : ∀ z, g z = s z * (deriv s z * t z - s z * (deriv t z + a / 2 * t z))) (z : ℂ) :
    s (2*z) = 2 * t z * g z + a * t z^2 * s z^2 := by
  have hd := congrArg (fun f : ℂ → ℂ ↦ deriv f z) (funext (hadd z))
  have h : -s (z+z) = s z^2 * (2*t z*deriv t z) - t z^2 * (2*s z*deriv s z) := by
    simpa (disch := fun_prop) [deriv_fun_mul, deriv_fun_sub, deriv_fun_pow,
      deriv_comp_const_sub, h0, h1] using hd
  rw [two_mul, hg]
  linear_combination -h

/-- Squaring the entire formula uses just the homogeneous Weierstrass relation. -/
theorem squared_from_cubic {R : Type*} [CommRing R] (s t g a v : R)
    (hv : v = 2*t*g + a*t^2*s^2) (hc : g^2 + a*s^2*t*g = s^6 + s^2*t^4) :
    v^2 = t^2*s^2*(4*t^4 + a^2*t^2*s^2 + 4*s^4) := by
  rw [hv]
  linear_combination 4*t^2*hc

#print axioms entire_duplication
#print axioms squared_from_cubic
end GlobalDuplication
