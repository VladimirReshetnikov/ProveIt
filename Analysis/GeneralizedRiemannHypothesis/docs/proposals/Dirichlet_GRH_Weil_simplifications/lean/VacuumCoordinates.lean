import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! Finite coordinate lemmas for an algebraic Hermitian pairing.
The ambient topology plays no role. The adelic model uses an L¹ norm. -/

namespace VacuumCoordinates
open scoped BigOperators ComplexConjugate
open Finset

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Equality in finite Bessel, for a definite Hermitian form. -/
theorem saturated_column {I : Type*} [Fintype I] [DecidableEq I]
    (B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (hermitian : ∀ x y, B x y = conj (B y x))
    (definite : ∀ x, B x x = 0 → x = 0)
    (v : I → E) (u : E) (a : ℂ)
    (gram : ∀ i j, B (v i) (v j) = if i = j then 1 else 0)
    (unit : B u u = 1) (coeff : ∀ i, B (v i) u = a)
    (count : (Fintype.card I : ℂ) * (conj a * a) = 1) :
    u = a • ∑ i, v i := by
  let z := a • ∑ i, v i
  have hz (i : I) : B (v i) z = a := by simp [z, gram]
  have hr (i : I) : B (v i) (u - z) = 0 := by simp [coeff, hz]
  have hz_left : B z (u - z) = 0 := by simp [z, hr]
  have hzu : B z u = 1 := by
    simpa [z, coeff, mul_assoc, mul_left_comm, mul_comm] using count
  have huz : B u z = 1 := by rw [hermitian u z, hzu, map_one]
  apply sub_eq_zero.mp
  apply definite
  change B (u - z) (u - z) = 0
  simp [hz_left, unit, huz]

/-- A linear functional nonzero on a line determines every vector on it,
including when the vector being recovered is zero. -/
theorem recover_on_line (ε : E →ₗ[ℂ] ℂ) {u w : E} (h : ∃ d : ℂ, w = d • u)
    (hu : ε u ≠ 0) : w = ((ε w) / (ε u)) • u := by
  obtain ⟨d, rfl⟩ := h
  simp [hu]

/-- The vacuum-coordinate law on a span from its values on generators.
Using a linear coordinate prevents any conjugation of σ. -/
theorem semilinear_coordinate_on_span {J : Type*} (v : J → E)
    (ε : E →ₗ[ℂ] ℂ) (σ : ℂ →+* ℂ) (L : E →ₛₗ[σ] E) (c : ℂ)
    (hv : ∀ j, ε (L (v j)) = c * σ (ε (v j))) {x : E}
    (hx : x ∈ Submodule.span ℂ (Set.range v)) :
    ε (L x) = c * σ (ε x) := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hv j
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz, mul_add]
  | smul r y _ hy => simp [hy, mul_left_comm]

/-- Two vectors in the algebraic span agree when all generator coordinates agree. -/
theorem ext_on_span {J : Type*} (v : J → E) (B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (definite : ∀ x, B x x = 0 → x = 0) {u w : E}
    (hu : u ∈ Submodule.span ℂ (Set.range v)) (hw : w ∈ Submodule.span ℂ (Set.range v))
    (heq : ∀ j, B (v j) u = B (v j) w) : u = w := by
  have orth : ∀ x ∈ Submodule.span ℂ (Set.range v), B x (u - w) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; simp [heq]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul r x _ hx => simp [hx]
  exact sub_eq_zero.mp (definite _ (orth _ (Submodule.sub_mem _ hu hw)))

/-- The same moved column computed using the old and unit-scaled orbit.
Only the scalar amplitude is divided out. -/
theorem transport_two_columns {I : Type*} [Fintype I] (σ : ℂ →+* ℂ)
    (S : E →ₛₗ[σ] E) (v w : I → E) (u : E) (α c : ℂ) (hα : α ≠ 0)
    (first : u = α • ∑ i, v i) (second : u = α • ∑ i, w i)
    (scale : ∀ i, S (v i) = c • w i) :
    S u = ((σ α / α) * c) • u := by
  calc
    S u = σ α • ∑ i, c • w i := by rw [first, map_smulₛₗ, map_sum]; simp only [scale]
    _ = (σ α * c) • ∑ i, w i := by simp only [mul_smul, Finset.smul_sum]
    _ = ((σ α / α) * c) • u := by
      rw [second, smul_smul]
      congr 1
      field_simp

#print axioms transport_two_columns
#print axioms ext_on_span
#print axioms saturated_column
#print axioms recover_on_line
#print axioms semilinear_coordinate_on_span
end VacuumCoordinates
