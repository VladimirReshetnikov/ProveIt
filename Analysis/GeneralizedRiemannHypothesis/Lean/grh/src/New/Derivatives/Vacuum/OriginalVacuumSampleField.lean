import New.Derivatives.Vacuum.RankOneVacuumScaleComparison
import New.Derivatives.Vacuum.VacuumSampleResidueCode
import New.Derivatives.Vacuum.VacuumSamplePolynomialBound

/-!
# The exact source vacuum field with the scale factor displayed

The normalized Fourier witness already supplies all bounded sample
values in one field. The existing source normalization adds only the
power, at the actual rank, of the ratio of the two scales. Its degree
is the additional field factor needed for the exact original values.
-/

noncomputable section

namespace New.Parameters

open NumberField Space stdLattice Padic Module IntermediateField Polynomial

variable {P : Parameters} {s : ℕ} {Γ : Type} [Fintype Γ] {c : ℂ}

/-- The original chosen scale and the Fourier witness have an
algebraic ratio. This uses their local integrality and a nonzero
vacuum value, without a comparison of their archimedean caps. -/
theorem RankOneVacuumFourierWitness.isAlgebraic_originalScale_div
    (W : P.RankOneVacuumFourierWitness s Γ c) :
    IsAlgebraic ℚ (P.vacuumScale s / c) := by
  obtain ⟨x, hx⟩ := P.exists_rankOne_vacElem_finVec_ne_zero s
  have hOriginal := (P.isVacuumScale_vacuumScale s).isAlgebraic_value x
  have hFourier : IsAlgebraic ℚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x)) := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply isAlgebraic_of_norm_complexToCp_le (ℓ := 2) (c := 1)
    intro ι
    let : PadicPlace 2 := ⟨complexToCp ι⟩
    exact W.norm_le_one 2 x
  have h := (hOriginal.isIntegral.mul hFourier.isIntegral.inv).isAlgebraic
  rw [← div_eq_mul_inv, mul_div_mul_right _ _ hx] at h
  exact h

/-- On a family containing a nonzero raw sample, adjoining the rank
power of the scale ratio is exactly what is needed to pass from the
Fourier values to the existing source values in the same field. -/
theorem originalRankVacuumSamples_mem_iff_scaleRatio_mem {J n : Type}
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε)
    (x : J → n → 𝔸f (P.E s)) (L : IntermediateField P.K ℂ)
    (hFourier : ∀ j, (c ^ Fintype.card n • V.vacElem) (finVec (x j)) ∈ L)
    (j₀ : J) (h₀ : V.vacElem (finVec (x j₀)) ≠ 0) (hc : c ≠ 0) :
    (∀ j, intVacuum V (finVec (x j)) ∈ L) ↔
      (P.vacuumScale s / c) ^ Fintype.card n ∈ L := by
  constructor
  · intro hOld
    have h := L.div_mem (hOld j₀) (hFourier j₀)
    simpa only [intVacuum, V.smul_apply, mul_div_mul_right _ _ h₀, ← div_pow] using h
  · intro hRatio j
    have h := L.mul_mem hRatio (hFourier j)
    have hScalar : (P.vacuumScale s / c) ^ Fintype.card n * c ^ Fintype.card n =
        P.vacuumScale s ^ Fintype.card n := by
      rw [← mul_pow, div_mul_cancel₀ _ hc]
    simpa only [intVacuum, V.smul_apply, ← mul_assoc, hScalar] using h

/-- The exact original normalized samples lie in a field whose degree
has one extra factor: the degree of the rank-specific scale ratio.
This makes the dependence on the original choice explicit. -/
theorem RankOneVacuumFourierWitness.exists_field_for_originalRankVacuumSamples
    (W : P.RankOneVacuumFourierWitness s Γ c) {J n : Type} [Fintype J]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd]
    (x : J → n → 𝔸f (P.E s)) (M : ℕ) (hM : 0 < M)
    (hx : ∀ j i, (M : 𝔸f (P.E s)) * x j i ∈ Ô (P.E s)) :
    let d := (minpoly P.K ((P.vacuumScale s / c) ^ Fintype.card n)).natDegree
    ∃ L : IntermediateField P.K ℂ, Module.Finite P.K L ∧
      finrank P.K L ≤
        (((12 * Fintype.card (ClassGroup (𝓞 P.K))) *
          (2 * ((M * P.q₁ s) * P.q₁ s ^ 3)^2)^2) * (2 * ((M * P.q₁ s) * P.q₁ s)^2)) * d ∧
      ∀ j, intVacuum V (finVec (x j)) ∈ L := by
  obtain ⟨K, hFinK, hDimK, hValue, _⟩ := W.exists_field_for_rankVacuumSamples V x M hM hx
  let u := (P.vacuumScale s / c) ^ Fintype.card n
  have hInt : IsIntegral P.K u := (W.isAlgebraic_originalScale_div.isIntegral.pow _).tower_top
  let U := P.K⟮u⟯
  have hFinU : Module.Finite P.K U := IntermediateField.adjoin.finiteDimensional hInt
  let L := K ⊔ U
  have hU : u ∈ L := (le_sup_right : U ≤ L) (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
  refine ⟨L, inferInstance, (IntermediateField.finrank_sup_le K U).trans ?_, fun j => ?_⟩
  · rw [IntermediateField.adjoin.finrank hInt]
    exact Nat.mul_le_mul_right _ hDimK
  · have hProduct := L.mul_mem hU ((le_sup_left : K ≤ L) (hValue j))
    have hScalar : u * c ^ Fintype.card n = P.vacuumScale s ^ Fintype.card n := by
      unfold u
      rw [← mul_pow, div_mul_cancel₀ _ W.nonzero]
    unfold intVacuum
    simpa only [V.smul_apply, ← mul_assoc, hScalar] using hProduct

/-- The same extra degree factor suffices for exact integral local
coordinates of the existing, rather than the reselected, source
vacuum values at every marked `PadicPlace`. -/
theorem RankOneVacuumFourierWitness.exists_integral_field_for_originalRankVacuumSamples
    (W : P.RankOneVacuumFourierWitness s Γ c) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {J n : Type} [Fintype J] [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space (P.E s) n ε) [V.IsStd]
    (x : J → n → 𝔸f (P.E s)) (M : ℕ) (hM : 0 < M)
    (hx : ∀ j i, (M : 𝔸f (P.E s)) * x j i ∈ Ô (P.E s)) :
    let d := (minpoly P.K ((P.vacuumScale s / c) ^ Fintype.card n)).natDegree
    ∃ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : Module.Finite ℚ_[p] L),
      finrank ℚ_[p] L ≤
        2 * ((((12 * Fintype.card (ClassGroup (𝓞 P.K))) *
          (2 * ((M * P.q₁ s) * P.q₁ s ^ 3)^2)^2) * (2 * ((M * P.q₁ s) * P.q₁ s)^2)) * d) ∧
      ∃ a : J → integralClosure ℤ_[p] L,
        ∀ j, (((a j : L) : PadicAlgCl p) : ℂ_[p]) = ιₚ (intVacuum V (finVec (x j))) := by
  obtain ⟨K, hFinK, hDimK, hVal⟩ := W.exists_field_for_originalRankVacuumSamples V x M hM hx
  have hFinQ : Module.Finite ℚ K := Module.Finite.trans P.K K
  let f := ιₚ.comp (algebraMap K ℂ)
  let y (j : J) : K := ⟨intVacuum V (finVec (x j)), hVal j⟩
  obtain ⟨L, hFinL, hDimL, a, ha⟩ := exists_integral_local_field_repr f y
    (fun _ => norm_intVacuum_le_one (V := V))
  refine ⟨L, hFinL, hDimL.trans ?_, a, ha⟩
  rw [← Module.finrank_mul_finrank ℚ P.K K, QuadField.finrank_eq_two]
  exact Nat.mul_le_mul_left 2 hDimK

/-- A bounded residue word for the exact chosen original samples, with
the degree of the rank-specific scale ratio included in the bound. -/
theorem RankOneVacuumFourierWitness.exists_residueCode_for_originalRankVacuumSamples
    (W : P.RankOneVacuumFourierWitness s Γ c) {p m : ℕ} [Fact p.Prime] [PadicPlace p]
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd]
    (x : Fin m → n → 𝔸f (P.E s)) (M : ℕ) (hM : 0 < M)
    (hx : ∀ j i, (M : 𝔸f (P.E s)) * x j i ∈ Ô (P.E s)) (h : ℕ) (hh : 0 < h) :
    let d := (minpoly P.K ((P.vacuumScale s / c) ^ Fintype.card n)).natDegree
    let D := 2 * ((((12 * Fintype.card (ClassGroup (𝓞 P.K))) *
      (2 * ((M * P.q₁ s) * P.q₁ s ^ 3)^2)^2) * (2 * ((M * P.q₁ s) * P.q₁ s)^2)) * d)
    ∃ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : Module.Finite ℚ_[p] L),
      finrank ℚ_[p] L ≤ D ∧
      ∃ (a : Fin m → integralClosure ℤ_[p] L) (values products : ℕ),
        values < (p^h)^(m*D) ∧ products < (p^h)^(D^3) ∧
        products = padicResidueTableWord L h ∧
        (∀ j, (((a j : L) : PadicAlgCl p) : ℂ_[p]) = ιₚ (intVacuum V (finVec (x j)))) ∧
        ∀ i (j : Fin (finrank ℚ_[p] L)),
          (values / (p^h)^(j.val + finrank ℚ_[p] L * i.val)) % p^h =
            (padicResidueCoordinates L h (a i) j).val := by
  obtain ⟨L, hFinite, hDim, a, ha⟩ := W.exists_integral_field_for_originalRankVacuumSamples V x M hM hx
  exact ⟨L, hFinite, hDim, a, vacuumSampleResidueWord L h a, padicResidueTableWord L h,
    vacuumSampleResidueWord_lt L h _ hh hDim a, padicResidueTableWord_lt L h _ hh hDim,
    rfl, ha, vacuumSampleResidueWord_digit L h a⟩

/-- The exact original normalized samples have monic integer
polynomials with coefficient bounds using the fixed source archimedean
constant. The degree bound has the additional scale-ratio factor. -/
theorem RankOneVacuumFourierWitness.exists_polynomials_for_originalRankVacuumSamples
    (W : P.RankOneVacuumFourierWitness s Γ c) {J n : Type} [Fintype J]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd]
    (x : J → n → 𝔸f (P.E s)) (M : ℕ) (hM : 0 < M)
    (hx : ∀ j i, (M : 𝔸f (P.E s)) * x j i ∈ Ô (P.E s)) :
    let d := (minpoly P.K ((P.vacuumScale s / c) ^ Fintype.card n)).natDegree
    let D := 2 * ((((12 * Fintype.card (ClassGroup (𝓞 P.K))) *
      (2 * ((M * P.q₁ s) * P.q₁ s ^ 3)^2)^2) * (2 * ((M * P.q₁ s) * P.q₁ s)^2)) * d)
    let B := (3 : ℕ) ^ (P.vacuumBoundConst * P.q₁ s ^ 2 * Fintype.card n)
    ∃ F : J → ℤ[X], ∀ j, (F j).Monic ∧ (F j).natDegree ≤ D ∧
      aeval (intVacuum V (finVec (x j))) (F j) = 0 ∧
      ∀ i, ((F j).coeff i).natAbs ≤ (2 * B)^D := by
  classical
  let z (j : J) := intVacuum V (finVec (x j))
  let d := (minpoly P.K ((P.vacuumScale s / c) ^ Fintype.card n)).natDegree
  let D := 2 * ((((12 * Fintype.card (ClassGroup (𝓞 P.K))) *
    (2 * ((M * P.q₁ s) * P.q₁ s ^ 3)^2)^2) * (2 * ((M * P.q₁ s) * P.q₁ s)^2)) * d)
  let E := P.vacuumBoundConst * P.q₁ s ^ 2 * Fintype.card n
  let B := (3 : ℕ) ^ E
  obtain ⟨L, hFinite, hDim, hValue⟩ := W.exists_field_for_originalRankVacuumSamples V x M hM hx
  have hFiniteQ : Module.Finite ℚ L := Module.Finite.trans P.K L
  have hDimQ : finrank ℚ L ≤ D := by
    rw [← Module.finrank_mul_finrank ℚ P.K L, QuadField.finrank_eq_two]
    exact Nat.mul_le_mul_left 2 hDim
  have hMin (j : J) : (minpoly ℚ (z j)).natDegree ≤ D := by
    let a : L := ⟨z j, hValue j⟩
    have heq : minpoly ℚ (z j) = minpoly ℚ a := minpoly.algHom_eq
      (L.val.restrictScalars ℚ) L.val.injective a
    rw [heq]
    exact (minpoly.natDegree_le a).trans hDimQ
  have hInt (j : J) : IsIntegral ℤ (z j) :=
    isIntegral_int_of_forall_padicPlace_norm_le_one fun _ _ _ => norm_intVacuum_le_one (V := V)
  have hNorm (j : J) (σ : ℂ ≃+* ℂ) : ‖σ (z j)‖ ≤ B := by
    calc
      _ ≤ Real.exp (P.vacuumBoundConst * P.q₁ s ^ 2) ^ Fintype.card n :=
        norm_ringEquiv_intVacuum_le (V := V) σ
      _ = Real.exp E := by simp [E, ← Real.exp_nat_mul, mul_comm]
      _ ≤ B := by
        change Real.exp (E : ℝ) ≤ ((3^E : ℕ) : ℝ)
        rw [Nat.cast_pow, ← mul_one (E : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  choose F hF using fun j => exists_monic_polynomial_of_conjugate_bound
    (hInt j) D B (Nat.pow_pos (by decide)) (hMin j) (hNorm j)
  exact ⟨F, hF⟩

end New.Parameters

end
