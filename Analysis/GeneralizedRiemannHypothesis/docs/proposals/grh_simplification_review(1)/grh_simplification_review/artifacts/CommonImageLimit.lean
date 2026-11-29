import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# A simultaneous limit in the image of a linear map

This file checks the finite-dimensional closure argument used to obtain one
common algebra element from two convergent series of its finite-dimensional
actions. The scalar field is any complete nontrivially normed field, so the
result applies in particular over the complex numbers.

Boundary of the result:

* The domain `H` is an algebraic vector space. No topology, norm, finite
  dimension, or summability assumption is imposed on `H`.
* Convergence is required only after applying the stated maps into the normed
  target spaces. The theorem does not establish that convergence.
* The first theorem needs only a finite-dimensional image, and the two-space
  corollary assumes finite-dimensional targets.
* The theorem constructs an algebraic preimage of the limit. It does not
  identify it with a sum in `H`, assert uniqueness, or bound its size.
* No theta identity, local dual datum, or Rallis integrability theorem is
  proved here.
-/

namespace CommonImageLimit

variable {k H X : Type*} [NontriviallyNormedField k] [CompleteSpace k]
  [AddCommGroup H] [Module k H]
  [NormedAddCommGroup X] [NormedSpace k X]

/-- A convergent series whose terms lie in a finite-dimensional image has
its sum in that same image. No topology is required on the domain. -/
theorem exists_preimage_of_hasSum_mem_range
    (φ : H →ₗ[k] X) [FiniteDimensional k φ.range]
    {ι : Type*} {f : ι → X} {B : X}
    (hf : ∀ i, f i ∈ φ.range) (hsum : HasSum f B) :
    ∃ h : H, φ h = B := by
  have hB : B ∈ φ.range := by
    rw [← hsum.tsum_eq]
    exact tsum_mem φ.range.closed_of_finiteDimensional hf
  exact hB

/-- A series of images can have an algebraic preimage of its sum even when
the original family in the domain has no asserted notion of summability. -/
theorem exists_preimage_of_hasSum
    (φ : H →ₗ[k] X) [FiniteDimensional k φ.range]
    {ι : Type*} (terms : ι → H) {B : X}
    (hsum : HasSum (fun i ↦ φ (terms i)) B) :
    ∃ h : H, φ h = B :=
  exists_preimage_of_hasSum_mem_range φ
    (fun i ↦ LinearMap.mem_range_self φ (terms i)) hsum

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace k Y]
  [FiniteDimensional k X] [FiniteDimensional k Y]

/-- Two weighted limits of the same domain family are represented by one
common domain element. The weights may be zero. Neither their nonvanishing
nor summability of `terms` in the domain is needed. -/
theorem exists_common_preimage_of_weighted_hasSum
    (φ : H →ₗ[k] X) (ψ : H →ₗ[k] Y) (a b : k)
    {ι : Type*} (terms : ι → H) {x : X} {y : Y}
    (hx : HasSum (fun i ↦ a • φ (terms i)) x)
    (hy : HasSum (fun i ↦ b • ψ (terms i)) y) :
    ∃ h : H, a • φ h = x ∧ b • ψ h = y := by
  let L : H →ₗ[k] X × Y := (a • φ).prod (b • ψ)
  obtain ⟨h, hh⟩ := exists_preimage_of_hasSum L terms (hx.prodMk hy)
  exact ⟨h, congrArg Prod.fst hh, congrArg Prod.snd hh⟩

end CommonImageLimit

#print axioms CommonImageLimit.exists_preimage_of_hasSum_mem_range
#print axioms CommonImageLimit.exists_preimage_of_hasSum
#print axioms CommonImageLimit.exists_common_preimage_of_weighted_hasSum
