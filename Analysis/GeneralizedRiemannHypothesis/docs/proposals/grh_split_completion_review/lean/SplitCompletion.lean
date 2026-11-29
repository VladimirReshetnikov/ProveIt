import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# Split scalar extension: checked reusable core

This file checks the algebraic mechanism of the review proposal. It does not
import ProveIt or assert the Amax-specific quotient/completion adapters.
The proposed integration still has to supply those adapters and the continuity
argument showing that the old integral S-linear maps are completed-scalar-linear.
-/

namespace GRHReview

section SplitMaps

variable {S C M N : Type*} [CommRing S] [CommRing C] [Algebra S C]
variable [AddCommGroup M] [AddCommGroup N] [Module S M] [Module S N]

/-- A split pair stays split after extension of scalars. -/
theorem baseChange_split (i : M →ₗ[S] N) (q : N →ₗ[S] M)
    (h : q ∘ₗ i = LinearMap.id) :
    q.baseChange C ∘ₗ i.baseChange C = LinearMap.id := by
  rw [← LinearMap.baseChange_comp, h, LinearMap.baseChange_id]

/-- Completion preserves a split identity, without exactness or flatness. -/
theorem completion_split {R X Y : Type*} [CommRing R]
    [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
    (I : Ideal R) (i : X →ₗ[R] Y) (q : Y →ₗ[R] X)
    (h : q ∘ₗ i = LinearMap.id) :
    AdicCompletion.map I q ∘ₗ AdicCompletion.map I i = LinearMap.id := by
  rw [AdicCompletion.map_comp, h, AdicCompletion.map_id]

/-- The combined tensor-completion step retains the original retraction. -/
theorem completed_baseChange_split (I : Ideal C)
    (i : M →ₗ[S] N) (q : N →ₗ[S] M) (h : q ∘ₗ i = LinearMap.id) :
    AdicCompletion.map I (q.baseChange C) ∘ₗ
      AdicCompletion.map I (i.baseChange C) = LinearMap.id :=
  completion_split I _ _ (baseChange_split i q h)

/-- Consequently the completed scalar inclusion is injective. -/
theorem completed_baseChange_injective (I : Ideal C)
    (i : M →ₗ[S] N) (q : N →ₗ[S] M) (h : q ∘ₗ i = LinearMap.id) :
    Function.Injective (AdicCompletion.map I (i.baseChange C)) := by
  apply Function.LeftInverse.injective (g := AdicCompletion.map I (q.baseChange C))
  intro x
  exact LinearMap.congr_fun (completed_baseChange_split I i q h) x

end SplitMaps

section ScalarProjection

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- The endomorphism associated with a scalar retraction. -/
noncomputable def scalarProjection (q : B →ₗ[R] R) : B →ₗ[R] B :=
  Algebra.linearMap R B ∘ₗ q

theorem scalarProjection_one (q : B →ₗ[R] R) (h : q 1 = 1) :
    scalarProjection q 1 = 1 := by
  simp [scalarProjection, h]

/-- A linear retraction normalized at 1 is automatically a retraction of scalars. -/
theorem scalarProjection_algebraMap (q : B →ₗ[R] R) (h : q 1 = 1) (r : R) :
    scalarProjection q (algebraMap R B r) = algebraMap R B r := by
  have hr : q (algebraMap R B r) = r := by
    simpa [h, Algebra.smul_def] using q.map_smul r (1 : B)
  simp [scalarProjection, hr]

theorem scalarProjection_fixed_iff (q : B →ₗ[R] R) (h : q 1 = 1) (x : B) :
    scalarProjection q x = x ↔ x ∈ Set.range (algebraMap R B) := by
  constructor
  · intro hx
    exact ⟨q x, hx⟩
  · rintro ⟨r, rfl⟩
    exact scalarProjection_algebraMap q h r

/-- One integral projection suffices to identify the scalar centralizer.

The predicate `admissible` may encode the old S-linearity and lattice-preservation
conditions. Its completed-scalar linearity is an explicit hypothesis, to be
proved by continuity at the intended application.
-/
theorem scalar_centralizer_iff (q : B →ₗ[R] R) (h : q 1 = 1)
    (admissible : (B →+ B) → Prop)
    (hproj : admissible (scalarProjection q).toAddMonoidHom)
    (hlinear : ∀ G, admissible G → ∀ (r : R) (x : B),
      G (algebraMap R B r * x) = algebraMap R B r * G x) (y : B) :
    (∀ G, admissible G → ∀ x : B, G (y * x) = y * G x) ↔
      y ∈ Set.range (algebraMap R B) := by
  constructor
  · intro hy
    apply (scalarProjection_fixed_iff q h y).mp
    have hp := hy (scalarProjection q).toAddMonoidHom hproj 1
    simpa [scalarProjection_one q h] using hp
  · rintro ⟨r, rfl⟩ G hG x
    exact hlinear G hG r x

/-- The scalar image is relatively division-closed in a domain with a scalar
retraction. This is the source's `mem_bicommutant_of_mul` mechanism. -/
theorem scalar_image_of_mul [IsDomain B] (q : B →ₗ[R] R) (h : q 1 = 1)
    {u v : B} (hv : v ∈ Set.range (algebraMap R B)) (hv0 : v ≠ 0)
    (hvu : v * u ∈ Set.range (algebraMap R B)) :
    u ∈ Set.range (algebraMap R B) := by
  obtain ⟨r, rfl⟩ := hv
  apply (scalarProjection_fixed_iff q h u).mp
  apply mul_left_cancel₀ hv0
  have hf := (scalarProjection_fixed_iff q h (algebraMap R B r * u)).mpr hvu
  have hlin : scalarProjection q (algebraMap R B r * u) =
      algebraMap R B r * scalarProjection q u := by
    simpa only [Algebra.smul_def] using (scalarProjection q).map_smul r u
  exact hlin.symm.trans hf

end ScalarProjection

#print axioms completed_baseChange_split
#print axioms completed_baseChange_injective
#print axioms scalar_centralizer_iff
#print axioms scalar_image_of_mul

end GRHReview
