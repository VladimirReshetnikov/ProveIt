import New.Reduction.Lattices.Colength

/-!
# Selected columns as finite colength certificates

The determinant of arbitrary combinations of a finite column family
can be replaced by the determinant of selected original columns over
a valuation domain.
-/

namespace New

open Finset Matrix Submodule
open scoped Pointwise

variable {O ι κ : Type*} [CommRing O] [Fintype ι] [DecidableEq ι] [Fintype κ]

private theorem det_rectangular_product_expansion (A : Matrix ι κ O) (B : Matrix κ ι O) :
    (A * B).det = ∑ s : ι → κ, (∏ j, B (s j) j) * (A.submatrix id s).det := by
  classical
  let rows (i : ι) (j : κ) : ι → O := B j i • Aᵀ j
  let d : MultilinearMap O (fun _ : ι ↦ ι → O) O := Matrix.detRowAlternating.toMultilinearMap
  have hRows : (A * B)ᵀ = fun i ↦ ∑ j, rows i j := by
    ext i k
    simp [rows, Matrix.mul_apply, Finset.sum_apply, mul_comm]
  calc
    _ = d (fun i ↦ ∑ j, rows i j) := by
      rw [← Matrix.det_transpose (A * B), hRows]
      rfl
    _ = ∑ s : ι → κ, d (fun i ↦ rows i (s i)) := d.map_sum rows
    _ = _ := by
      refine sum_congr rfl fun s _ ↦ ?_
      change (Matrix.of fun i k ↦ B (s i) i * (A.submatrix id s)ᵀ i k).det = _
      rw [Matrix.det_mul_column, Matrix.det_transpose]

variable [IsDomain O] [ValuationRing O]

private theorem exists_selected_det_dvd_product (A : Matrix ι κ O) (B : Matrix κ ι O)
    (s₀ : ι → κ) : ∃ s : ι → κ, (A.submatrix id s).det ∣ (A * B).det := by
  classical
  obtain ⟨s, _, hs⟩ := exists_max_image univ (fun s : ι → κ ↦ Ideal.span {(A.submatrix id s).det})
    ⟨s₀, mem_univ _⟩
  refine ⟨s, ?_⟩
  rw [det_rectangular_product_expansion]
  refine dvd_sum fun t _ ↦ ?_
  exact (Ideal.span_singleton_le_span_singleton.1 (hs t (mem_univ _))).mul_left _

/-- A finite free colength certificate can use columns of the original
matrix, even when the given colength proof uses arbitrary combinations. -/
theorem colengthDvd_range_iff_exists_selected_minor (A : Matrix ι κ O) (z : O)
    (s₀ : ι → κ) :
    ColengthDvd (⊤ : Submodule O (ι → O)) A.mulVecLin.range z ↔
      ∃ s : ι → κ, (A.submatrix id s).det ∣ z := by
  classical
  constructor
  · intro h
    let e := (Fintype.equivFin ι).symm
    let δ (i : Fin (Fintype.card ι)) : ι → O := fun j ↦ if j = e i then 1 else 0
    obtain ⟨m, hmDet, hm⟩ := h (Fintype.card ι) δ fun _ ↦ mem_top
    choose v hv using hm
    let B : Matrix κ ι O := fun a j ↦ v (e.symm j) a
    have hProd : (A * B).submatrix e e = mᵀ := by
      ext i j
      change (∑ a, A (e i) a * v (e.symm (e j)) a) = m j i
      have h := congrFun (hv j) (e i)
      change (A *ᵥ v j) (e i) = (∑ k, m j k • δ k) (e i) at h
      simpa [mulVec, dotProduct, δ, Finset.sum_apply, mul_ite] using h
    obtain ⟨s, hs⟩ := exists_selected_det_dvd_product A B s₀
    rw [← Matrix.det_submatrix_equiv_self e (A * B), hProd, Matrix.det_transpose] at hs
    exact ⟨s, hs.trans hmDet⟩
  · rintro ⟨s, hs⟩
    let E : Matrix κ ι O := fun a i ↦ if a = s i then 1 else 0
    have hProd : A.submatrix id s = A * E := by
      ext i j
      change A i (s j) = ∑ a, A i a * (if a = s j then 1 else 0)
      simp [mul_ite]
    refine ColengthDvd.of_det_dvd hs ?_
    rw [hProd, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

/-- Append the scalar coordinate columns used for the modulus in a
colength certificate. -/
def colengthAugmentedMatrix (A : Matrix ι ι O) (a : O) : Matrix ι (ι ⊕ ι) O :=
  fun i ↦ Sum.elim (A i) ((a • (1 : Matrix ι ι O)) i)

omit [IsDomain O] [ValuationRing O] in
/-- The appended scalar columns give exactly the source image plus
the scalar multiple of the whole coordinate module. -/
theorem range_colengthAugmentedMatrix (A : Matrix ι ι O) (a : O) :
    (colengthAugmentedMatrix A a).mulVecLin.range = A.mulVecLin.range ⊔ a • ⊤ := by
  have hApply (x : ι ⊕ ι → O) :
      (colengthAugmentedMatrix A a) *ᵥ x = A *ᵥ (x ∘ Sum.inl) + a • (x ∘ Sum.inr) := by
    ext i
    simp [colengthAugmentedMatrix, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
      Pi.add_apply, Pi.smul_apply, ite_mul, mul_ite]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change (colengthAugmentedMatrix A a) *ᵥ x ∈ _
    rw [hApply]
    exact mem_sup.2 ⟨_, ⟨_, rfl⟩, _, smul_mem_pointwise_smul _ _ _ mem_top, rfl⟩
  · intro y hy
    obtain ⟨u, ⟨x, rfl⟩, v, hv, rfl⟩ := mem_sup.1 hy
    obtain ⟨w, _, rfl⟩ := (mem_smul_pointwise_iff_exists v a ⊤).1 hv
    refine ⟨Sum.elim x w, ?_⟩
    exact hApply _

/-- The finite colength condition modulo a prime power is precisely a
selected determinant certificate in the augmented columns. -/
theorem colengthDvd_modulo_iff_exists_selected_minor
    (A : Matrix ι ι O) (a z : O) :
    ColengthDvd (⊤ : Submodule O (ι → O)) (A.mulVecLin.range ⊔ a • ⊤) z ↔
      ∃ s : ι → ι ⊕ ι, ((colengthAugmentedMatrix A a).submatrix id s).det ∣ z := by
  rw [← range_colengthAugmentedMatrix]
  exact colengthDvd_range_iff_exists_selected_minor _ z Sum.inl

/-- An injective coordinate map carries the selected determinant
certificate to the original module and also reflects its colength. -/
theorem colengthDvd_intertwined_iff_exists_selected_minor {M : Type*} [AddCommGroup M] [Module O M]
    (A : Matrix ι ι O) (f : (ι → O) →ₗ[O] M) (hf : Function.Injective f)
    (Y : Module.End O M) (hY : Y ∘ₗ f = f ∘ₗ A.mulVecLin) (a z : O) :
    ColengthDvd f.range (f.range.map Y ⊔ a • f.range) z ↔
      ∃ s : ι → ι ⊕ ι, ((colengthAugmentedMatrix A a).submatrix id s).det ∣ z := by
  rw [← colengthDvd_modulo_iff_exists_selected_minor]
  have hImage : (A.mulVecLin.range ⊔ a • ⊤).map f = f.range.map Y ⊔ a • f.range := by
    rw [Submodule.map_sup, Submodule.map_pointwise_smul, Submodule.map_top]
    rw [← LinearMap.range_comp, ← hY, LinearMap.range_comp]
  constructor
  · intro h
    refine h.comap f (fun x _ ↦ ⟨x, rfl⟩) fun x _ hx ↦ ?_
    rw [← hImage] at hx
    obtain ⟨y, hy, hEq⟩ := hx
    rwa [hf hEq] at hy
  · intro h
    exact h.map f (le_sup_of_le_left (by rw [Submodule.map_top])) hImage.le

end New
