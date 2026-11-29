import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebra in the translated coordinate of the normalized CM curve. -/
namespace NormalizedCM

/-- The nonzero translated half-periods are reciprocal.
Here the Weierstrass cubic has been divided by its root at the origin of
the translated coordinate. Both remaining roots satisfy the same quadratic. -/
theorem reciprocal_roots {f h e : ℂ} (hne : f ≠ h)
    (hf : f^2 + 3*e*f + 1 = 0) (hh : h^2 + 3*e*h + 1 = 0) :
    f*h = 1 ∧ f+h = -3*e := by
  have hs : f+h+3*e = 0 := mul_left_cancel₀ (sub_ne_zero.mpr hne)
    (b := f+h+3*e) (c := 0) (by linear_combination hf - hh)
  exact ⟨by linear_combination f*hs - hf, by linear_combination hs⟩

/-- In the coordinate w=f² the off-centre curvatures and the discriminant
are functions of w alone. The distinguished curvature is 2. -/
theorem curve_parameters {f h e g k l a : ℂ}
    (hi : f*h=1) (hs : f+h = -3*e) (hg : g=12*e^2-4)
    (hk : k=6*(e+f)^2-g/2) (hl : l=6*(e+h)^2-g/2)
    (ha : a^2=12*e) :
    k=2*(f^2-1) ∧ l=2*(h^2-1) ∧ 3*g=4*(f^2+h^2-1) ∧
    f^2*(a^4-64)=16*(f^2-1)^2 := by
  grind

/-- Eliminate the isogeny scale from the two coset-sum formulas. -/
theorem isogeny_parameter {w v A : ℂ} (hw : w ≠ 0) (hv : v ≠ 0)
    (h₁ : A * (v⁻¹-1) = w⁻¹)
    (h₂ : A * (v+v⁻¹-1) = w+w⁻¹-1+15*(w-1)) :
    v^2 = 16*w*(w-1)*(1-v) := by
  field_simp [hw, hv] at h₁ h₂
  apply mul_left_cancel₀ hv
  linear_combination -(v^2-v+1) * h₁ + (1-v) * h₂

#print axioms reciprocal_roots
#print axioms curve_parameters
#print axioms isogeny_parameter
end NormalizedCM
