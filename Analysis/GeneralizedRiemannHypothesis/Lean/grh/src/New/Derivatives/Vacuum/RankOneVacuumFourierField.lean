import New.Derivatives.Vacuum.RankOneVacuumFourierDenominators
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# A bounded field for normalized rank-one vacuum samples

The original Fourier witness has one torsion denominator for all the
theta factors and one exponent for all the additive phases at a finite
family of bounded rational samples. The resulting field also represents
the ratios of the original samples, independently of the vacuum scalar.
-/

noncomputable section

namespace New.Parameters

open NumberField IntermediateField Module Polynomial Space stdLattice

variable {P : Parameters} {s : ℕ} {Γ : Type} [Fintype Γ] {c : ℂ}

private theorem exists_bounded_rootField (K : Type) [Field K] [Algebra K ℂ] (n : ℕ) (hn : n ≠ 0) :
    ∃ L : IntermediateField K ℂ, Module.Finite K L ∧ finrank K L ≤ n ∧
      ∀ z : ℂ, z ^ n = 1 → z ∈ L := by
  let u := Complex.exp (2 * Real.pi * Complex.I / n)
  have hu : IsPrimitiveRoot u n := Complex.isPrimitiveRoot_exp n hn
  let f := (X ^ n - Polynomial.C 1 : K[X])
  have hf : f.Monic := monic_X_pow_sub_C 1 hn
  have he : aeval u f = 0 := by simp [f, hu.pow_eq_one]
  have hInt : IsIntegral K u := ⟨f, hf, he⟩
  let L := K⟮u⟯
  refine ⟨L, IntermediateField.adjoin.finiteDimensional hInt, ?_, fun z hz => ?_⟩
  · rw [IntermediateField.adjoin.finrank hInt]
    exact (natDegree_le_of_dvd (minpoly.dvd K _ he) hf.ne_zero).trans_eq natDegree_X_pow_sub_C
  · let : NeZero n := ⟨hn⟩
    obtain ⟨k, _, rfl⟩ := hu.eq_pow_of_pow_eq_one hz
    exact _root_.pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)) k

/-- A finite family of rational samples of the original rank-one
vacuum, with one integer denominator `M`, has bounded Fourier-
normalized values and bounded-field raw ratios. -/
theorem RankOneVacuumFourierWitness.exists_field_for_rationalSamples
    (W : P.RankOneVacuumFourierWitness s Γ c) (S : Finset (P.E s))
    (M : ℕ) (hM : 0 < M) (hS : ∀ ξ ∈ S, IsIntegral ℤ ((M : P.E s) * ξ)) :
    ∃ L : IntermediateField P.K ℂ, Module.Finite P.K L ∧
      finrank P.K L ≤
        ((12 * Fintype.card (ClassGroup (𝓞 P.K))) * (2 * (M * P.q₁ s ^ 3)^2)^2) *
          (2 * (M * P.q₁ s)^2) ∧
      (∀ ξ ∈ S, c * P.rankOneVacuumSample s ξ ∈ L) ∧
      ∀ ξ ∈ S, ∀ η ∈ S, P.rankOneVacuumSample s ξ / P.rankOneVacuumSample s η ∈ L := by
  classical
  let q := P.q₁ s
  let T := ↥S × Γ × Fin q
  let t (i : T) : P.K := P.zetaCoord s i.2.2 (i.1.val + (W.gamma i.2.1 + W.shift))
  let A := Finset.univ.image t
  have hΛ {z : ℂ} : z ∈ P.cmCurve.latticeModule ↔ ∃ a ∈ quadInt P.d, (P.cmPeriod : ℂ) * a = z := by
    rw [latticeModule_cmCurve, QuadField.mem_scaledIdeal]
    simp [quadInt]
  have hA (a : P.K) (ha : a ∈ A) : ((M*q^3 : ℕ) : ℂ) * (a : ℂ) ∈ quadInt P.d := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact W.mul_zetaCoord_mem_quadInt M i.1.val (hS i.1.val i.1.property) i.2.1 i.2.2
  have hq : 0 < q := NeZero.pos _
  obtain ⟨L₀, hFin₀, hDim₀, hRead⟩ := P.cmCurve.exists_torsionTheta_coefficientField
    P.cmPeriod hΛ A (M*q^3) (Nat.mul_pos hM (Nat.pow_pos hq)) hA 1
  obtain ⟨L₁, hFin₁, hDim₁, hRoot⟩ := exists_bounded_rootField P.K (2*(M*q)^2)
    (Nat.mul_ne_zero (by decide) (pow_ne_zero _ (Nat.mul_ne_zero hM.ne' hq.ne')))
  let L := L₀ ⊔ L₁
  have hMem (ξ : P.E s) (hξ : ξ ∈ S) : c * P.rankOneVacuumSample s ξ ∈ L := by
    rw [W.read_sample ξ]
    refine L.sum_mem ?_
    intro j _
    unfold rankOneVacuumFourierSummand
    refine L.mul_mem ((le_sup_right : L₁ ≤ L) (hRoot _ (W.phase_pow_eq_one M ξ (hS ξ hξ) j))) ?_
    refine L.prod_mem ?_
    intro k _
    apply _root_.pow_mem
    let i : T := (⟨ξ, hξ⟩, j, k)
    have hAt : t i ∈ A := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    apply (le_sup_left : L₀ ≤ L)
    simpa [t, i, zetaCoordThetaTranslate] using hRead (t i) hAt 0 Nat.zero_lt_one
  refine ⟨L, inferInstance, (IntermediateField.finrank_sup_le L₀ L₁).trans (Nat.mul_le_mul hDim₀ hDim₁),
    hMem, fun ξ hξ η hη => ?_⟩
  exact (mul_div_mul_left _ _ W.nonzero) ▸ L.div_mem (hMem ξ hξ) (hMem η hη)

end New.Parameters

end
