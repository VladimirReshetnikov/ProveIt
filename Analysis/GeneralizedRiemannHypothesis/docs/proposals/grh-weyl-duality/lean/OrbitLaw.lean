import Mathlib.LinearAlgebra.Span.Basic

/-! A determinant-twisted rule on a spanning orbit suffices for equivariance.
Swapping the two designated frames in the reverse rule gives an exact inverse. -/

namespace OrbitLaw

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Intertwining follows by evaluating both maps on the translate indexed by h. -/
theorem intertwines (r : G →* Module.End k V) (s : G →* Module.End k W)
    (q : G →* G) (d : G →* kˣ) (v : V) (w : W) (J : V →ₗ[k] W)
    (hext : ∀ f g : V →ₗ[k] W, (∀ h, f (r h v) = g (r h v)) → f = g)
    (hrule : ∀ h, J (r h v) = (d h : k) • s (q h) w) (g : G) :
    J.comp (r g) = (d g : k) • (s (q g)).comp J := by
  apply hext
  intro h
  change J (r g (r h v)) = (d g : k) • s (q g) (J (r h v))
  rw [← Module.End.mul_apply, ← map_mul, hrule, hrule, map_mul, map_mul, map_mul]
  simp [smul_smul]

/-- Reverse the frame as well as the diagram. The two determinant twists cancel. -/
theorem reverse_comp (r : G →* Module.End k V) (s : G →* Module.End k W)
    (q : G → G) (d : G → kˣ) (v : V) (w : W) (J : V →ₗ[k] W) (K : W →ₗ[k] V)
    (hext : ∀ f g : V →ₗ[k] V, (∀ h, f (r h v) = g (r h v)) → f = g)
    (hq : Function.Involutive q) (hd : ∀ g, d (q g) = (d g)⁻¹)
    (hJ : ∀ g, J (r g v) = (d g : k) • s (q g) w)
    (hK : ∀ g, K (s g w) = (d g : k) • r (q g) v) :
    K.comp J = LinearMap.id := by
  apply hext
  intro h
  change K (J (r h v)) = r h v
  rw [hJ, map_smul, hK, hq h, hd, smul_smul]
  simp

end OrbitLaw

#print axioms OrbitLaw.intertwines
#print axioms OrbitLaw.reverse_comp
