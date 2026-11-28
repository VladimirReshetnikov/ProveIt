import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Matrix lemmas for the congruence neighbourhood of a fixed subspace.
The residue lemma is used over the valuation ring at depth m > R. -/
namespace CompactLocalization
open Matrix Set IsLocalRing

/-- An integral square matrix congruent to the identity has an integral inverse. -/
theorem isUnit_of_residue_eq_one {O ι : Type*} [CommRing O] [IsLocalRing O]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι O)
    (ha : A.map (residue O) = 1) : IsUnit A := by
  apply (A.isUnit_iff_isUnit_det).mpr
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [RingHom.map_det]
  change (A.map (residue O)).det ≠ 0
  rw [ha, Matrix.det_one]
  exact one_ne_zero

/-- An upper unipotent acts on a subspace written as a graph by the fractional
linear substitution L ↦ L(1+XL)⁻¹ whenever the indicated matrix is invertible. -/
theorem image_graph_eq {F ι κ : Type*} [Field F]
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (X : Matrix ι κ F) (L : Matrix κ ι F)
    (A : (Matrix ι ι F)ˣ) (ha : (A : Matrix ι ι F) = 1 + X * L) :
    (fun u : (ι → F) × (κ → F) ↦ (u.1 + X *ᵥ u.2, u.2)) ''
      {u | u.2 = L *ᵥ u.1} =
        {u | u.2 = (L * ((A⁻¹ : (Matrix ι ι F)ˣ) : Matrix ι ι F)) *ᵥ u.1} := by
  have hact (v : ι → F) : (A : Matrix ι ι F) *ᵥ v = v + X *ᵥ (L *ᵥ v) := by
    simp [ha, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  ext ⟨v, w⟩
  constructor
  · rintro ⟨⟨a, b⟩, hb, hab⟩
    change b = L *ᵥ a at hb
    change (a + X *ᵥ b, b) = (v, w) at hab
    subst b
    cases hab
    change L *ᵥ a = (L * (↑A⁻¹ : Matrix ι ι F)) *ᵥ (a + X *ᵥ (L *ᵥ a))
    rw [← hact, Matrix.mulVec_mulVec, Matrix.mul_assoc, A.inv_mul, Matrix.mul_one]
  · intro hw
    change w = (L * (↑A⁻¹ : Matrix ι ι F)) *ᵥ v at hw
    let a := (↑A⁻¹ : Matrix ι ι F) *ᵥ v
    have hv : (A : Matrix ι ι F) *ᵥ a = v := by simp [a, Matrix.mulVec_mulVec]
    refine ⟨(a, L *ᵥ a), rfl, Prod.ext ?_ ?_⟩
    · exact (hact a).symm.trans hv
    · simpa [a, Matrix.mulVec_mulVec] using hw.symm

#print axioms isUnit_of_residue_eq_one
#print axioms image_graph_eq
end CompactLocalization
