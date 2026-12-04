import New.UpperBound.ElementaryDivisors.InvariantAverage

/-! The original large-weight tensor submodule has integral incidence
columns in the original tensor-word order. -/

namespace New.Average

open Matrix MvPolynomial Finsupp Finset LinearMap Submodule

/-- The entry of the generator for the original high-weight tensor `j`
and monomial `γ`, with the source's column-first variable order. -/
def tensorOrbitIncidence {k d : ℕ} (τ : Fin k → ℕ) (j : Fin d → Fin k)
    (γ : Monomials (Fin k × Fin k) d) (i : Fin d → Fin k) : ℕ :=
  if (∀ s : Fin k × Fin k, (∑ a : Fin d, if (j a, i a) = s then 1 else 0) = γ.val s) ∧
      ∀ a : Fin d, τ (i a) = τ (j a) then 1 else 0

private theorem tensorOrbitHistogram_iff {k d : ℕ} (j i : Fin d → Fin k) (γ : Monomials (Fin k × Fin k) d) :
    (∀ s : Fin k × Fin k, (∑ a : Fin d, if (j a, i a) = s then 1 else 0) = γ.val s) ↔
      (∑ a : Fin d, single (j a, i a) 1) = γ.val := by
  constructor
  · intro h
    ext s
    simpa only [Finsupp.finsetSum_apply, Finsupp.single_apply] using h s
  · intro h s
    have hs := DFunLike.congr_fun h s
    simpa only [Finsupp.finsetSum_apply, Finsupp.single_apply] using hs

private theorem schurMap_single {k d : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ)
    (γ : Monomials (Fin k × Fin k) d) :
    schurMap O τ d (Pi.single γ 1) = (leviTensor O τ d).map (·.coeff γ.val) := by
  simpa [schurMap] using (Pi.basisFun O (Monomials (Fin k × Fin k) d)).constr_basis O
    (fun δ : Monomials (Fin k × Fin k) d ↦ (leviTensor O τ d).map (·.coeff δ.val)) γ

/-- The fixed monomial column of the actual tensor orbit is the
natural incidence column, mapped into the source coefficient ring. -/
theorem tensorOrbit_single_incidence {k d : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ)
    (j : Fin d → Fin k) (γ : Monomials (Fin k × Fin k) d) (i : Fin d → Fin k) :
    tensorOrbit O τ j (Pi.single γ 1) i = (tensorOrbitIncidence τ j γ i : O) := by
  rw [tensorOrbit_apply, mulVec_single_one]
  rw [schurMap_single, Matrix.col_apply, Matrix.map_apply, leviTensor_apply]
  unfold tensorOrbitIncidence
  have hhist := tensorOrbitHistogram_iff j i γ
  by_cases h : (∑ a : Fin d, single (j a, i a) 1) = γ.val
  · by_cases ht : ∀ a : Fin d, τ (i a) = τ (j a)
    · rw [ite_eq_left ⟨hhist.mpr h, ht⟩]
      simp [h, ht]
    · rw [ite_eq_right fun hx ↦ ht hx.2]
      obtain ⟨a, ha⟩ := not_forall.mp ht
      have z : (if τ (i a) = τ (j a) then 1 else 0 : O) = 0 := by simp [ha]
      rw [Finset.prod_eq_zero (mem_univ a) z]
      simp
  · rw [ite_eq_right fun hx ↦ h (hhist.mp hx.1)]
    simp [h]

/-- The original dual Schur operator on a monomial is the same
incidence matrix scaled by the exact source moment weight `η`. -/
theorem dualOperator_monomial_incidence {k d : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ)
    (η : (Fin k × Fin k →₀ ℕ) → O) (γ : Monomials (Fin k × Fin k) d) (i j : Fin d → Fin k) :
    dualOperator τ η d (monomial γ.val 1) i j = η γ.val * (tensorOrbitIncidence τ j γ i : O) := by
  have read := tensorOrbit_single_incidence (O := O) τ j γ i
  rw [tensorOrbit_apply, mulVec_single_one, schurMap_single, Matrix.col_apply, Matrix.map_apply] at read
  rw [dualOperator_monomial, Matrix.map_apply, LinearMap.smul_apply, smul_eq_mul, lcoeff_apply, read]

/-- The submodule used by `largeWeightTrace` is the span of the explicitly
indexed integer incidence columns. No choice of source field elements is
needed to specify the generating matrix. -/
theorem largeWeightSubmodule_eq_span_incidence {k d : ℕ} (O : Type) [CommRing O] (τ : Fin k → ℕ)
    (ρ : Fin k → ℤ) (t : ℤ) :
    largeWeightSubmodule O τ ρ t d =
      span O (Set.range (fun x : {j : Fin d → Fin k // t < ∑ l : Fin d, ρ (j l)} ×
        Monomials (Fin k × Fin k) d ↦ fun i : Fin d → Fin k ↦ (tensorOrbitIncidence τ x.1.val x.2 i : O))) := by
  classical
  let G := fun x : {j : Fin d → Fin k // t < ∑ l : Fin d, ρ (j l)} × Monomials (Fin k × Fin k) d ↦
    fun i : Fin d → Fin k ↦ (tensorOrbitIncidence τ x.1.val x.2 i : O)
  change (⨆ j : {j : Fin d → Fin k // t < ∑ l : Fin d, ρ (j l)}, range (tensorOrbit O τ j.val)) = span O (Set.range G)
  have hcol (j : {j : Fin d → Fin k // t < ∑ l : Fin d, ρ (j l)}) (γ : Monomials (Fin k × Fin k) d) :
      tensorOrbit O τ j.val (Pi.single γ 1) = G (j, γ) :=
    funext (tensorOrbit_single_incidence τ j.val γ)
  refine le_antisymm (iSup_le fun j ↦ ?_) (span_le.2 ?_)
  · rintro _ ⟨c, rfl⟩
    have hsum : (∑ γ : Monomials (Fin k × Fin k) d, c γ • Pi.single γ (1 : O)) = c := by
      simpa using (Pi.basisFun O (Monomials (Fin k × Fin k) d)).sum_repr c
    rw [← hsum, map_sum]
    exact sum_mem fun γ _ ↦ by
      rw [map_smul, hcol]
      exact smul_mem _ _ (subset_span ⟨(j, γ), rfl⟩)
  · rintro _ ⟨⟨j, γ⟩, rfl⟩
    rw [← hcol]
    exact mem_iSup_of_mem j ⟨Pi.single γ 1, rfl⟩

end New.Average
