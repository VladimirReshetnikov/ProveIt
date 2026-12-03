import New.Reduction.Lattices.TwistedLattice

/-!
# Local index invariance for the terminal column phases

Each inverse unit phase acts on one column of the local matrix
certificate. The transformed certificate gives the same combinations
and exactly the same determinant norm, at the same place and twist.
-/

noncomputable section

namespace New

open Matrix Finset

open scoped BigOperators

namespace PrimePadicIso

/-- A local carrying certificate for a finite family also carries its
phase-scaled family at the same loss. -/
theorem Carries.exists_unit_phase {ι : PrimePadicIso} {S W : Type}
    [Fintype S] [DecidableEq S] [AddCommGroup W] [Module ℂ W] {u : Matrix S S ι.integers}
    {y : S → W} {M : Submodule ι.integers W} {a : ℝ} (h : ι.Carries u y M a)
    (v : S → ℂ) (hv : ∀ j, ‖ι.iso (v j)‖ = 1) :
    ∃ U : Matrix S S ι.integers, ι.Carries U (fun j => v j • y j) M a := by
  let w (j : S) : ι.integers :=
    ⟨(v j)⁻¹, by
      change ‖ι.place.ιₚ (v j)⁻¹‖ ≤ 1
      rw [ι.norm_place, map_inv₀, norm_inv, hv j, inv_one]⟩
  have hw (j : S) : ‖ι.iso (w j : ℂ)‖ = 1 := by
    change ‖ι.iso (v j)⁻¹‖ = 1
    rw [map_inv₀, norm_inv, hv j, inv_one]
  refine ⟨u * diagonal w, ?_, fun i => ?_⟩
  · have hProd : ‖ι.iso ((∏ j, w j : ι.integers) : ℂ)‖ = 1 := by
      change ‖(ι.iso.toRingHom.comp ι.integers.subtype) (∏ j, w j)‖ = 1
      rw [map_prod, norm_prod]
      exact Finset.prod_eq_one fun j _ => hw j
    simpa only [Matrix.det_mul, Matrix.det_diagonal, MulMemClass.coe_mul, map_mul, norm_mul,
      hProd, mul_one] using h.le_norm_det
  · have hTerm (j : S) : (u * diagonal w) i j • (v j • y j) = u i j • y j := by
      rw [Matrix.mul_diagonal]
      have hne : v j ≠ 0 := by
        intro he
        have hNorm := hv j
        rw [he, map_zero, norm_zero] at hNorm
        exact zero_ne_one hNorm
      change ((u i j : ℂ)*(v j)⁻¹) • (v j • y j) = (u i j : ℂ) • y j
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    simpa only [hTerm] using h.sum_smul_mem i

end PrimePadicIso

namespace TwistedLattice

/-- Every local index certificate used by the terminal determinant
comparison is invariant under independent column phases that are units
at the actual marked places. -/
theorem indexLe_unit_phase_iff {V T J : Type}
    [AddCommGroup V] [Module ℂ V] [One T] [Fintype J] [DecidableEq J]
    (L : TwistedLattice V T) (y : J → V) (u : J → ℂ)
    (hu : ∀ (ι : PrimePadicIso) j, ‖ι.iso (u j)‖ = 1) (hne : ∀ j, u j ≠ 0) (δ : ℝ) (k : ℕ → ℤ) :
    L.IndexLe (fun j => u j • y j) δ k ↔ L.IndexLe y δ k := by
  have phase (z : J → V) (v : J → ℂ)
      (hv : ∀ (ι : PrimePadicIso) j, ‖ι.iso (v j)‖ = 1) (hz : L.IndexLe z δ k) :
      L.IndexLe (fun j => v j • z j) δ k := by
    obtain ⟨e, h0, hsum, h⟩ := hz
    refine ⟨e, h0, hsum, fun ι => ?_⟩
    obtain ⟨A, ha⟩ := h ι
    exact ha.exists_unit_phase v (hv ι)
  constructor
  · intro h
    have hInv (ι : PrimePadicIso) (j : J) : ‖ι.iso (u j)⁻¹‖ = 1 := by
      rw [map_inv₀, norm_inv, hu ι j, inv_one]
    have h' := phase _ (fun j => (u j)⁻¹) hInv h
    have hEq : (fun j => (u j)⁻¹ • (u j • y j)) = y := by
      funext j
      rw [smul_smul, inv_mul_cancel₀ (hne j), one_smul]
    simpa only [hEq] using h'
  · exact phase y u hu

/-- Independent column roots of unity preserve the same local bounds
at every place in the source index predicate. -/
theorem indexLe_phase_iff {V T J : Type}
    [AddCommGroup V] [Module ℂ V] [One T] [Fintype J] [DecidableEq J]
    (L : TwistedLattice V T) (y : J → V) (u : J → ℂ) (hu : ∀ j, IsOfFinOrder (u j))
    (δ : ℝ) (k : ℕ → ℤ) : L.IndexLe (fun j => u j • y j) δ k ↔ L.IndexLe y δ k :=
  L.indexLe_unit_phase_iff y u
    (fun ι j => ((ι.iso : ℂ →* PadicAlgCl ι.prime).isOfFinOrder (hu j)).norm_eq_one)
    (fun j => norm_pos_iff.mp ((hu j).norm_eq_one.symm ▸ zero_lt_one)) δ k

end TwistedLattice

end New

end
