import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.Complex.Basic

/-! Two linear models differing along one line. If both actions descend to a
quotient retaining that line, the actions coincide on the discarded kernel. -/
namespace SphericalModels

variable {K E W : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup W] [Module K W]

theorem kerAgreement
    (A D : E →ₗ[K] E) (U C : W →ₗ[K] W) (π : E →ₗ[K] W) (e : E)
    (he : π e ≠ 0)
    (hA : ∀ v, π (A v) = U (π v)) (hD : ∀ v, π (D v) = C (π v))
    (rankOne : ∀ v, ∃ a : K, A v - D v = a • e) (v : E) (hv : v ∈ LinearMap.ker π) :
    A v ∈ LinearMap.ker π ∧ D v ∈ LinearMap.ker π ∧ A v = D v := by
  have hv0 : π v = 0 := hv
  have hAv : π (A v) = 0 := by simp [hA, hv0]
  have hDv : π (D v) = 0 := by simp [hD, hv0]
  obtain ⟨a, ha⟩ := rankOne v
  have hz : a • π e = 0 := by rw [← map_smul, ← ha, map_sub, hAv, hDv, sub_self]
  obtain rfl := (smul_eq_zero.mp hz).resolve_right he
  exact ⟨hAv, hDv, sub_eq_zero.mp (by simpa using ha)⟩

end SphericalModels

#print axioms SphericalModels.kerAgreement
