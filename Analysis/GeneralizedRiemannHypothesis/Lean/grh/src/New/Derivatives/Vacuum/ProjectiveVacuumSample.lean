import New.Derivatives.Vacuum.VacuumSamplePolynomialBound

/-!
# Finite arithmetic for projective vacuum samples

Dividing by one nonzero sample cancels the chosen vacuum scale.
A single bounded integer from the Fourier sample at that index
clears denominators at every other index.
-/

noncomputable section

namespace New

open Polynomial Module

/-- The constant coefficient of the integer minimal polynomial clears
the inverse of a nonzero integral number. The other coefficients and a
conjugate bound give an explicit conjugate bound for that cleared
inverse. -/
theorem exists_bounded_integral_inverse_multiple {z : ℂ} (hz : IsIntegral ℤ z)
    (h₀ : z ≠ 0) (D B : ℕ) (hB : 0 < B) (hD : (minpoly ℚ z).natDegree ≤ D)
    (hNorm : ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ B) :
    ∃ d : ℤ, d ≠ 0 ∧ d.natAbs ≤ (2 * B)^D ∧ IsIntegral ℤ ((d : ℂ) / z) ∧
      ∀ σ : ℂ ≃+* ℂ, ‖σ ((d : ℂ) / z)‖ ≤
        ((D + 1) * (2 * B)^D * B^D : ℕ) := by
  let F := minpoly ℤ z
  obtain ⟨hDegree, hCoeff⟩ := minpoly_int_bounds_of_conjugate_bound hz D B hB hD hNorm
  have hEval := minpoly.aeval ℤ z
  change aeval z F = 0 at hEval
  rw [← divX_mul_X_add F, map_add, map_mul, aeval_X, aeval_C] at hEval
  change aeval z F.divX * z + ((F.coeff 0 : ℤ) : ℂ) = 0 at hEval
  have hInverse : ((F.coeff 0 : ℤ) : ℂ) / z = -aeval z F.divX := by
    apply (div_eq_iff h₀).2
    linear_combination hEval
  have hIntPoly : IsIntegral ℤ (aeval z F.divX) := by
    rw [← mem_integralClosure_iff]
    exact Algebra.adjoin_le (s := {z})
      (by simpa [mem_integralClosure_iff] using hz) (aeval_mem_adjoin_singleton ℤ z)
  have hF₀ : F.coeff 0 ≠ 0 := by
    intro h
    have hFQ : minpoly ℚ z = F.map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz
    apply minpoly.coeff_zero_ne_zero (A := ℚ) hz.tower_top h₀
    simp [hFQ, h]
  refine ⟨F.coeff 0, hF₀, hCoeff 0,
    (by rw [hInverse]; exact hIntPoly.neg), fun σ => ?_⟩
  have hB₁ : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hF : F.divX.natDegree < D + 1 :=
    Nat.lt_succ_of_le ((natDegree_divX_le (p := F)).trans hDegree)
  rw [hInverse, map_neg, norm_neg, aeval_def, eval₂_eq_sum_range' _ hF, map_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range (D + 1),
        ‖σ (algebraMap ℤ ℂ (F.divX.coeff i) * z ^ i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (D + 1), (((2 * B)^D * B^D : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hiD : i ≤ D := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hCi : |((F.divX.coeff i : ℤ) : ℝ)| ≤ (((2 * B)^D : ℕ) : ℝ) := by
        rw [coeff_divX, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast hCoeff (i + 1)
      simp only [eq_intCast, map_mul, map_intCast, map_pow, norm_mul, Complex.norm_intCast,
        norm_pow, Nat.cast_mul]
      exact mul_le_mul hCi
        ((pow_le_pow_left₀ (norm_nonneg _) (hNorm σ) _).trans
          (by exact_mod_cast pow_le_pow_right₀ hB₁ hiD)) (by positivity) (by positivity)
    _ = _ := by simp [Nat.cast_mul, mul_assoc]

namespace Parameters

open NumberField Space stdLattice Real

variable {P : Parameters} {s : ℕ} {Γ : Type} [Fintype Γ] {c : ℂ}

/-- Projective original samples admit one bounded field, one nonzero
bounded integral denominator, and bounded monic integer polynomials.
The scaling selected by `vacuumScale` cancels before the bounds are
applied. -/
theorem RankOneVacuumFourierWitness.exists_projective_polynomials_for_originalRankVacuumSamples
    (W : P.RankOneVacuumFourierWitness s Γ c) {J n : Type} [Fintype J]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd]
    (x : J → n → 𝔸f (P.E s)) (j₀ : J) (h₀ : V.vacElem (finVec (x j₀)) ≠ 0)
    (M : ℕ) (hM : 0 < M)
    (hx : ∀ j i, (M : 𝔸f (P.E s)) * x j i ∈ Ô (P.E s))
    (C : ℕ) (hC : ∀ (σ : Gal(ℂ/P.K)) (y : Unit → 𝔸f (P.E s)),
      ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec y))‖ ≤ rexp (C * P.q₁ s ^ 2)) :
    let D := 2 * (((12 * Fintype.card (ClassGroup (𝓞 P.K))) *
      (2 * ((M * P.q₁ s) * P.q₁ s ^ 3)^2)^2) * (2 * ((M * P.q₁ s) * P.q₁ s)^2))
    let B := (3 : ℕ) ^ (C * P.q₁ s ^ 2 * Fintype.card n)
    let H := (D + 1) * (2 * B)^D * B^D * B
    ∃ (L : IntermediateField P.K ℂ) (_ : Module.Finite P.K L) (d : ℤ), finrank ℚ L ≤ D ∧
      d ≠ 0 ∧ d.natAbs ≤ (2 * B)^D ∧
      ∃ F : J → ℤ[X], ∀ j,
        let a := (d : ℂ) * (intVacuum V (finVec (x j)) / intVacuum V (finVec (x j₀)))
        a ∈ L ∧ IsIntegral ℤ a ∧ (F j).Monic ∧ (F j).natDegree ≤ D ∧
          aeval a (F j) = 0 ∧ ∀ i, ((F j).coeff i).natAbs ≤ (2 * H)^D := by
  classical
  let y (j : J) := (c ^ Fintype.card n • V.vacElem) (finVec (x j))
  let D := 2 * (((12 * Fintype.card (ClassGroup (𝓞 P.K))) *
    (2 * ((M * P.q₁ s) * P.q₁ s ^ 3)^2)^2) * (2 * ((M * P.q₁ s) * P.q₁ s)^2))
  let B := (3 : ℕ) ^ (C * P.q₁ s ^ 2 * Fintype.card n)
  let H := (D + 1) * (2 * B)^D * B^D * B
  have hB : 0 < B := Nat.pow_pos (by decide)
  obtain ⟨L, hFinite, hDim, hVal, _⟩ := W.exists_field_for_rankVacuumSamples V x M hM hx
  have hFiniteQ : Module.Finite ℚ L := Module.Finite.trans P.K L
  have hDimQ : finrank ℚ L ≤ D := by
    rw [← Module.finrank_mul_finrank ℚ P.K L, QuadField.finrank_eq_two]
    exact Nat.mul_le_mul_left 2 hDim
  have hMin {a : ℂ} (ha : a ∈ L) : (minpoly ℚ a).natDegree ≤ D := by
    let b : L := ⟨a, ha⟩
    change (minpoly ℚ ((L.val.restrictScalars ℚ) b)).natDegree ≤ D
    rw [minpoly.algHom_eq (L.val.restrictScalars ℚ) L.val.injective]
    exact (minpoly.natDegree_le b).trans hDimQ
  have hNorm (j : J) (σ : ℂ ≃+* ℂ) : ‖σ (y j)‖ ≤ B :=
    norm_rankVacuumSample_le V (x j) C hC σ
  have hy₀ : y j₀ ≠ 0 := by
    simp only [y, V.smul_apply]
    exact mul_ne_zero (pow_ne_zero _ W.nonzero) h₀
  obtain ⟨d, hd, hdB, hdInt, hdNorm⟩ := exists_bounded_integral_inverse_multiple
    (W.isIntegral_rankVacuumSample V (x j₀)) hy₀ D B hB (hMin (hVal j₀)) (hNorm j₀)
  let a (j : J) := (d : ℂ) / y j₀ * y j
  have hL (j : J) : a j ∈ L :=
    L.mul_mem (L.div_mem (intCast_mem L.toSubring d) (hVal j₀)) (hVal j)
  have hInt (j : J) : IsIntegral ℤ (a j) := hdInt.mul (W.isIntegral_rankVacuumSample V (x j))
  have hNormA (j : J) (σ : ℂ ≃+* ℂ) : ‖σ (a j)‖ ≤ H := by
    dsimp only [a]
    rw [map_mul, norm_mul]
    change _ ≤ (((D + 1) * (2 * B)^D * B^D * B : ℕ) : ℝ)
    rw [Nat.cast_mul]
    exact mul_le_mul (hdNorm σ) (hNorm j σ) (norm_nonneg _) (by positivity)
  have hH : 0 < H := by positivity
  have hSame (j : J) :
      (d : ℂ) * (intVacuum V (finVec (x j)) / intVacuum V (finVec (x j₀))) = a j := by
    simp only [intVacuum, V.smul_apply, a, y]
    rw [mul_div_mul_left _ _ (pow_ne_zero _ (P.vacuumScale_ne_zero s)),
      div_mul_eq_mul_div₀, mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero _ W.nonzero)]
  choose F hF using fun j => exists_monic_polynomial_of_conjugate_bound
    (hInt j) D H hH (hMin (hL j)) (hNormA j)
  refine ⟨L, hFinite, d, hDimQ, hd, hdB, F, fun j => ?_⟩
  dsimp only
  rw [hSame j]
  exact ⟨hL j, hInt j, hF j⟩

/-- On a sample matrix, clearing all projective entries uses the same
scalar. The determinant vanishes exactly at the same matrix. -/
theorem det_projectiveRankVacuumSamples_ne_zero_iff {m n : Type}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} (V : Space (P.E s) n ε)
    (x : m → m → n → 𝔸f (P.E s)) (x₀ : n → 𝔸f (P.E s))
    (h₀ : V.vacElem (finVec x₀) ≠ 0) (d : ℤ) (hd : d ≠ 0) :
    (Matrix.of fun i j => (d : ℂ) * (intVacuum V (finVec (x i j)) /
      intVacuum V (finVec x₀))).det ≠ 0 ↔
      (Matrix.of fun i j => intVacuum V (finVec (x i j))).det ≠ 0 := by
  let z₀ := intVacuum V (finVec x₀)
  let A : Matrix m m ℂ := Matrix.of fun i j => intVacuum V (finVec (x i j))
  have hz₀ : z₀ ≠ 0 := by
    simp only [z₀, intVacuum, V.smul_apply]
    exact mul_ne_zero (pow_ne_zero _ (P.vacuumScale_ne_zero s)) h₀
  have hFactor : (Matrix.of fun i j => (d : ℂ) * (intVacuum V (finVec (x i j)) /
      intVacuum V (finVec x₀))) = ((d : ℂ) / z₀) • A := by
    ext i j
    change (d : ℂ) * (A i j / z₀) = ((d : ℂ) / z₀) * A i j
    ring
  have hd₀ : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  rw [hFactor, Matrix.det_smul, mul_ne_zero_iff]
  exact and_iff_right (pow_ne_zero _ (div_ne_zero hd₀ hz₀))

end Parameters

end New
