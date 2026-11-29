import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max

/-! # A finite Auerbach basis over an arbitrary valued field

The proof is the finite-maximum version of the determinant argument in
`New.exists_auerbach` from ProveIt. It uses no topology, completeness,
discreteness, spherical completeness, or preexisting integral lattice.
-/

namespace FiniteValuationAuerbach

open Module Basis Finset

variable {K U A Γ ι : Type*} [Field K] [AddCommGroup U] [Module K U]
  [Module.Finite K U] [Fintype ι] [Fintype A]
  [LinearOrderedCommGroupWithZero Γ]

/-- A finite separating family of forms contains the coordinate functionals of
a basis on which every form has valuation at most one. -/
theorem exists_basis (b : Basis ι K U) (ell : A → Dual K U)
    (h_sep : ∀ x : U, (∀ a : A, ell a x = 0) → x = 0) (v : Valuation K Γ) :
    ∃ (S : ι → A) (z : Basis ι K U),
      (∀ k : ι, z.coord k = ell (S k)) ∧ ∀ (a : A) (k : ι), v (ell a (z k)) ≤ 1 := by
  classical
  have h_span : Submodule.span K (Set.range ell) = ⊤ :=
    Submodule.span_eq_top_of_ne_zero fun x hx ↦ by simpa using mt (h_sep x) hx
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ι → A, b.dualBasis.det (ell ∘ S₀) ≠ 0 := by
    by_contra! h_zero
    exact b.dualBasis.det_ne_zero (AlternatingMap.coe_multilinearMap_injective
      (MultilinearMap.ext_of_span_eq_top (fun _ ↦ h_span) h_zero))
  let D (S : ι → A) : K := b.dualBasis.det (ell ∘ S)
  have hn : (Finset.univ : Finset (ι → A)).Nonempty := ⟨S₀, Finset.mem_univ _⟩
  obtain ⟨S, _, hS⟩ := Finset.exists_max_image Finset.univ (fun S ↦ v (D S)) hn
  have h_max (S' : ι → A) : v (D S') ≤ v (D S) := hS S' (Finset.mem_univ _)
  have h_pos : 0 < v (D S) := lt_of_lt_of_le (v.pos_iff.mpr hS₀) (h_max S₀)
  obtain ⟨h_indep, h_top⟩ :
      LinearIndependent K (ell ∘ S) ∧ Submodule.span K (Set.range (ell ∘ S)) = ⊤ :=
    b.dualBasis.is_basis_iff_det.2 (isUnit_iff_ne_zero.mpr (v.pos_iff.mp h_pos))
  let z : Basis ι K U := (Basis.mk h_indep h_top.ge).dualBasis.map (evalEquiv K U).symm
  refine ⟨S, z, fun k ↦ by ext; simp [z], fun a k ↦ ?_⟩
  have cramer : D S * ell a (z k) = D (Function.update S k a) := by
    simpa [D, z, Function.comp_update] using DFunLike.congr_fun
      (b.dualBasis.det_smul_mk_coord_eq_det_update h_indep h_top.ge k) (ell a)
  have h_mul : v (D S) * v (ell a (z k)) ≤ v (D S) := by
    rw [← v.map_mul, cramer]
    exact h_max _
  exact (mul_le_iff_le_one_right h_pos).1 h_mul

omit [Module.Finite K U] in
/-- In the basis selected above the sampled seminorm is exactly the coordinate
maximum. The proof uses ultrametricity only here, after the determinant step. -/
theorem sample_eq_coordinate_max (v : Valuation K Γ) (ell : A → Dual K U)
    (S : ι → A) (z : Basis ι K U)
    (h_coord : ∀ k : ι, z.coord k = ell (S k))
    (h_bound : ∀ (a : A) (k : ι), v (ell a (z k)) ≤ 1) (x : U) :
    Finset.univ.sup (fun a : A ↦ v (ell a x)) =
      Finset.univ.sup (fun k : ι ↦ v (z.repr x k)) := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro a _
    have hx : ell a x = ∑ k : ι, z.repr x k * ell a (z k) := by
      conv_lhs => rw [← z.sum_repr x]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [hx]
    apply v.map_sum_le
    intro k _
    rw [v.map_mul]
    calc
      v (z.repr x k) * v (ell a (z k)) ≤ v (z.repr x k) * 1 :=
        mul_le_mul_right (h_bound a k) _
      _ ≤ Finset.univ.sup (fun j : ι ↦ v (z.repr x j)) := by
        simpa only [mul_one] using (Finset.le_sup (s := Finset.univ)
          (f := fun j : ι ↦ v (z.repr x j)) (Finset.mem_univ k))
  · apply Finset.sup_le
    intro k _
    have hk : z.repr x k = ell (S k) x := by
      simpa only [Basis.coord_apply] using DFunLike.congr_fun (h_coord k) x
    rw [hk]
    exact Finset.le_sup (s := Finset.univ) (f := fun a : A ↦ v (ell a x))
      (Finset.mem_univ (S k))

/-- Every finite separating sample norm is an exact Gauss norm in a basis;
the pivot coordinate functionals are themselves members of the sample family. -/
theorem exists_gauss_basis (b : Basis ι K U) (ell : A → Dual K U)
    (h_sep : ∀ x : U, (∀ a : A, ell a x = 0) → x = 0) (v : Valuation K Γ) :
    ∃ (S : ι → A) (z : Basis ι K U),
      (∀ k : ι, z.coord k = ell (S k)) ∧ ∀ x : U,
        Finset.univ.sup (fun a : A ↦ v (ell a x)) =
          Finset.univ.sup (fun k : ι ↦ v (z.repr x k)) := by
  obtain ⟨S, z, h_coord, h_bound⟩ := exists_basis b ell h_sep v
  exact ⟨S, z, h_coord, sample_eq_coordinate_max v ell S z h_coord h_bound⟩

#print axioms exists_basis
#print axioms sample_eq_coordinate_max
#print axioms exists_gauss_basis

end FiniteValuationAuerbach
