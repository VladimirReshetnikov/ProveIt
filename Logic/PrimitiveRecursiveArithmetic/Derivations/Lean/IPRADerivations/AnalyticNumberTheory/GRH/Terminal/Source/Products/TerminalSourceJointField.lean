import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Algebraic.Integral

/-!
# One field for all weight embeddings and the short-column sample

Adjoin the chosen root of unity and the images of one finite basis of the
source field under the finitely many weight embeddings. The resulting
finite rational field contains every embedded source matrix entry, including
the matrices at the separately twisted arguments. Further embeddings are
applied to this common field through its inclusion.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceJointField

open scoped BigOperators

set_option autoImplicit false

variable {E : Type*} [Field E] [Algebra ℚ E] {Ι : Type*} {d : ℕ}

private noncomputable def generator (B : Module.Basis (Fin d) ℚ E) (ι : Ι → E →ₐ[ℚ] ℂ)
    (ζ : ℂ) : Unit ⊕ (Ι × Fin d) → ℂ
  | .inl _ => ζ
  | .inr ⟨τ, i⟩ => ι τ (B i)

/-- The field containing the common sample and the images of all weight embeddings. -/
noncomputable def jointField (B : Module.Basis (Fin d) ℚ E) (ι : Ι → E →ₐ[ℚ] ℂ)
    (ζ : ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range (generator B ι ζ))

/-- All images of the original source field are in the one common finite ambient field. -/
theorem weight_embedding_mem_joint_field (B : Module.Basis (Fin d) ℚ E) (ι : Ι → E →ₐ[ℚ] ℂ)
    (ζ : ℂ) (τ : Ι) (x : E) : ι τ x ∈ jointField B ι ζ := by
  let L := jointField B ι ζ
  have hb (i : Fin d) : ι τ (B i) ∈ L :=
    IntermediateField.mem_adjoin_of_mem ℚ (Set.mem_range_self (f := generator B ι ζ) (Sum.inr ⟨τ, i⟩))
  rw [← B.sum_repr x, map_sum]
  refine L.sum_mem fun i _ => ?_
  rw [Algebra.smul_def, map_mul, AlgHom.commutes]
  exact L.mul_mem (L.algebraMap_mem _) (hb i)

theorem root_mem_joint_field (B : Module.Basis (Fin d) ℚ E) (ι : Ι → E →ₐ[ℚ] ℂ) (ζ : ℂ) :
    ζ ∈ jointField B ι ζ :=
  IntermediateField.mem_adjoin_of_mem ℚ (Set.mem_range_self (f := generator B ι ζ) (Sum.inl ()))

/-- Every weight embedding factors through the common field. -/
noncomputable def jointWeightEmbedding (B : Module.Basis (Fin d) ℚ E) (ι : Ι → E →ₐ[ℚ] ℂ)
    (ζ : ℂ) (τ : Ι) : E →ₐ[ℚ] jointField B ι ζ :=
  (ι τ).codRestrict (jointField B ι ζ).toSubalgebra (weight_embedding_mem_joint_field B ι ζ τ)

/-- The actual root element of the common field. -/
noncomputable def jointRoot (B : Module.Basis (Fin d) ℚ E) (ι : Ι → E →ₐ[ℚ] ℂ)
    (ζ : ℂ) : jointField B ι ζ :=
  ⟨ζ, root_mem_joint_field B ι ζ⟩

@[simp] theorem jointWeightEmbedding_value (B : Module.Basis (Fin d) ℚ E) (ι : Ι → E →ₐ[ℚ] ℂ)
    (ζ : ℂ) (τ : Ι) (x : E) : ((jointWeightEmbedding B ι ζ τ x : jointField B ι ζ) : ℂ) = ι τ x := rfl

@[simp] theorem jointRoot_value (B : Module.Basis (Fin d) ℚ E) (ι : Ι → E →ₐ[ℚ] ℂ)
    (ζ : ℂ) : ((jointRoot B ι ζ : jointField B ι ζ) : ℂ) = ζ := rfl

/-- The common field is finite dimensional over the rationals when the source
field is algebraic and the sample root has positive finite order. -/
theorem joint_field_finite_dimensional [Finite Ι] [Algebra.IsAlgebraic ℚ E]
    (B : Module.Basis (Fin d) ℚ E) (ι : Ι → E →ₐ[ℚ] ℂ) (ζ : ℂ) (M : ℕ) (hM : 0 < M)
    (hζ : ζ ^ M = 1) : FiniteDimensional ℚ (jointField B ι ζ) := by
  unfold jointField
  refine IntermediateField.finiteDimensional_adjoin ?_
  rintro _ ⟨u, rfl⟩
  rcases u with _ | ⟨τ, i⟩
  · change IsIntegral ℚ ζ
    exact IsIntegral.of_pow hM (hζ ▸ (isIntegral_one : IsIntegral ℚ (1 : ℂ)))
  · change IsIntegral ℚ (ι τ (B i))
    exact (Algebra.IsIntegral.isIntegral (R := ℚ) (B i)).map (ι τ)

/-- A finite rational basis of the common field, with dimension recorded in
its indexing type. -/
noncomputable def jointBasis [Finite Ι] [Algebra.IsAlgebraic ℚ E]
    (B : Module.Basis (Fin d) ℚ E) (ι : Ι → E →ₐ[ℚ] ℂ) (ζ : ℂ) (M : ℕ) (hM : 0 < M)
    (hζ : ζ ^ M = 1) : Module.Basis (Fin (Module.finrank ℚ (jointField B ι ζ))) ℚ (jointField B ι ζ) :=
  letI := joint_field_finite_dimensional B ι ζ M hM hζ
  Module.finBasis ℚ (jointField B ι ζ)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceJointField
