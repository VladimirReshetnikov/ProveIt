import Mathlib.Algebra.Module.LinearMap.Basic

/-! Changing the incoming enumeration changes the integral map by a determinant
sign. Here p is the permutation taking the first frame to the second and τ
is inverse transpose. Its fixed-point condition τ p = p holds for permutation
matrices. Group variables stand for either one GL or the direct product. -/
namespace FlagDuality

variable {K G V W : Type*} [CommRing K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem frameChange
    (χ : G →* Kˣ) (τ : G →* G) (p : G) (hfix : τ p = p)
    (a : G → V) (b : G → W) (J : V →ₗ[K] W)
    (hJ : ∀ g, J (a g) = (χ g : K) • b (τ g)) (g : G) :
    ((↑((χ p)⁻¹) : K) • J) (a (g * p)) = (χ g : K) • b (τ g * p) := by
  rw [LinearMap.smul_apply, hJ, χ.map_mul, τ.map_mul, hfix, Units.val_mul, smul_smul]
  congr 1
  rw [mul_left_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

end FlagDuality

#print axioms FlagDuality.frameChange
