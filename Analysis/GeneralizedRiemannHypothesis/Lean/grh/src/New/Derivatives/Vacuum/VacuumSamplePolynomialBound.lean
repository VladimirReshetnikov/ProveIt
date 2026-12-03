import New.Derivatives.Vacuum.VacuumSampleIntegralField
import New.Derivatives.Vacuum.RankOneVacuumFourierBounds
import New.Derivatives.Vacuum.IntegralComplexSample
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bounded monic integer polynomials for the original vacuum samples

The Fourier-normalized sample has integral values at every marked
finite place. A uniform archimedean cap and the bounded global field
give a finite coefficient box for its monic polynomial over the
integers, independently of the number of samples.
-/

noncomputable section

namespace New

open NumberField Space Polynomial Module Real IntermediateField

/-- A bound on all conjugates bounds the coefficients of the integer
minimal polynomial. -/
theorem minpoly_int_bounds_of_conjugate_bound {z : ℂ} (hz : IsIntegral ℤ z)
    (D B : ℕ) (hB : 0 < B) (hd : (minpoly ℚ z).natDegree ≤ D)
    (hNorm : ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ B) :
    (minpoly ℤ z).natDegree ≤ D ∧
      ∀ i, ((minpoly ℤ z).coeff i).natAbs ≤ (2 * B)^D := by
  let K := ℚ⟮z⟯
  have hIntQ : IsIntegral ℚ z := hz.tower_top
  have : NumberField K := { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional hIntQ }
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  let a : K := IntermediateField.AdjoinSimple.gen ℚ z
  have hDim : finrank ℚ K ≤ D := by
    rw [IntermediateField.adjoin.finrank hIntQ]
    exact hd
  have hArch (φ : K →+* ℂ) : ‖φ a‖ ≤ B := by
    obtain ⟨σ, hσ⟩ := exists_ringEquiv_extend rfl K.val.toRingHom φ K.val.injective φ.injective
    rw [← hσ a]
    exact hNorm σ
  let F := minpoly ℤ z
  have hF : F.Monic := minpoly.monic hz
  have hFQ : minpoly ℚ z = F.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz
  have hdF : F.natDegree ≤ D := by simpa only [hFQ, hF.natDegree_map] using hd
  have hEq : minpoly ℚ z = minpoly ℚ a := minpoly.algHom_eq K.val K.val.injective a
  have h1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hChoose : ((finrank ℚ K).choose (finrank ℚ K / 2) : ℝ) ≤ (2 : ℝ)^D := by
    exact_mod_cast (Nat.choose_le_two_pow (finrank ℚ K) _).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hDim)
  refine ⟨hdF, fun i => ?_⟩
  have hCoeff := NumberField.Embeddings.coeff_bdd_of_norm_le hArch i
  rw [← hEq, hFQ, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, max_eq_left h1] at hCoeff
  have hAbs : ((F.coeff i).natAbs : ℝ) ≤ ((2 * B : ℕ) : ℝ)^D := by
    refine hCoeff.trans ?_
    calc
      _ ≤ (B : ℝ)^D * (2 : ℝ)^D :=
        mul_le_mul (pow_le_pow_right₀ h1 hDim) hChoose (by positivity) (by positivity)
      _ = _ := by push_cast; rw [← mul_pow, mul_comm]
  exact_mod_cast hAbs

/-- A bounded degree and a bound on all conjugates give a bounded monic
integer polynomial for an integral complex number. -/
theorem exists_monic_polynomial_of_conjugate_bound {z : ℂ} (hz : IsIntegral ℤ z)
    (D B : ℕ) (hB : 0 < B) (hd : (minpoly ℚ z).natDegree ≤ D)
    (hNorm : ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ B) :
    ∃ F : ℤ[X], F.Monic ∧ F.natDegree ≤ D ∧ aeval z F = 0 ∧
      ∀ i, (F.coeff i).natAbs ≤ (2 * B)^D := by
  obtain ⟨hDegree, hCoeff⟩ := minpoly_int_bounds_of_conjugate_bound hz D B hB hd hNorm
  exact ⟨minpoly ℤ z, minpoly.monic hz, hDegree, minpoly.aeval ℤ z, hCoeff⟩

namespace Parameters

open stdLattice

variable {P : Parameters} {s : ℕ} {Γ : Type} [Fintype Γ] {c : ℂ}

/-- The exactly normalized sample at arbitrary standard rank is an
algebraic integer, using its original all-place local bounds. -/
theorem RankOneVacuumFourierWitness.isIntegral_rankVacuumSample
    (W : P.RankOneVacuumFourierWitness s Γ c) {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd] (x : n → 𝔸f (P.E s)) :
    IsIntegral ℤ ((c ^ Fintype.card n • V.vacElem) (finVec x)) :=
  isIntegral_int_of_forall_padicPlace_norm_le_one fun _ _ _ => W.norm_iota_rankVacuumSample_le_one V x

/-- The rank-one archimedean estimate gives the exponential integer
bound for an actual rank sample at every complex conjugate. -/
theorem norm_rankVacuumSample_le {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd] (x : n → 𝔸f (P.E s))
    (C : ℕ) (hC : ∀ (σ : Gal(ℂ/P.K)) (y : Unit → 𝔸f (P.E s)),
      ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec y))‖ ≤ rexp (C * P.q₁ s ^ 2))
    (σ : ℂ ≃+* ℂ) :
    ‖σ ((c ^ Fintype.card n • V.vacElem) (finVec x))‖ ≤
      ((3 : ℕ) ^ (C * P.q₁ s ^ 2 * Fintype.card n) : ℕ) := by
  let y := (c ^ Fintype.card n • V.vacElem) (finVec x)
  let A := C * P.q₁ s ^ 2 * Fintype.card n
  change ‖σ y‖ ≤ ((3^A : ℕ) : ℝ)
  obtain ⟨τ, hτ⟩ := P.exists_algEquiv_norm_eq σ
  rw [hτ y]
  have hProd : y = ∏ i : n, c * (stdSpace (P.E s) Unit).vacElem (finVec fun _ : Unit => x i) := by
    simp [y, vacElem_apply_eq_prod_lineTheta, IsStd.signs_eq_one V, IsStd.point_eq_one,
      finVec, signedSpace, vecAtPoint, Finset.prod_mul_distrib]
  rw [hProd, map_prod, norm_prod]
  calc
    _ ≤ ∏ _i : n, rexp (C * P.q₁ s ^ 2) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hC τ (fun _ : Unit => x i))
    _ = rexp A := by simp [A, ← exp_nat_mul, mul_comm]
    _ ≤ ((3^A : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← mul_one (A : ℝ), exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _

/-- For the same measurable finite samples, there are monic integer
polynomials with bounded degrees and coefficients. The integer
archimedean parameter is the uniform rank-one constant of the chosen
Fourier normalization. -/
theorem RankOneVacuumFourierWitness.exists_polynomials_for_rankVacuumSamples
    (W : P.RankOneVacuumFourierWitness s Γ c) {J n : Type} [Fintype J]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd]
    (x : J → n → 𝔸f (P.E s)) (M : ℕ) (hM : 0 < M)
    (hx : ∀ j i, (M : 𝔸f (P.E s)) * x j i ∈ Ô (P.E s))
    (C : ℕ) (hC : ∀ (σ : Gal(ℂ/P.K)) (y : Unit → 𝔸f (P.E s)),
      ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec y))‖ ≤ rexp (C * P.q₁ s ^ 2)) :
    let D := 2 * (((12 * Fintype.card (ClassGroup (𝓞 P.K))) *
      (2 * ((M * P.q₁ s) * P.q₁ s ^ 3)^2)^2) * (2 * ((M * P.q₁ s) * P.q₁ s)^2))
    let B := (3 : ℕ) ^ (C * P.q₁ s ^ 2 * Fintype.card n)
    ∃ F : J → ℤ[X], ∀ j, (F j).Monic ∧ (F j).natDegree ≤ D ∧
      aeval ((c ^ Fintype.card n • V.vacElem) (finVec (x j))) (F j) = 0 ∧
      ∀ i, ((F j).coeff i).natAbs ≤ (2 * B)^D := by
  classical
  let y (j : J) := (c ^ Fintype.card n • V.vacElem) (finVec (x j))
  let D := 2 * (((12 * Fintype.card (ClassGroup (𝓞 P.K))) *
    (2 * ((M * P.q₁ s) * P.q₁ s ^ 3)^2)^2) * (2 * ((M * P.q₁ s) * P.q₁ s)^2))
  let A := C * P.q₁ s ^ 2 * Fintype.card n
  let B := (3 : ℕ) ^ A
  obtain ⟨L, hFinite, hDim, hValue, _⟩ := W.exists_field_for_rankVacuumSamples V x M hM hx
  have hFiniteQ : Module.Finite ℚ L := Module.Finite.trans P.K L
  have hDimQ : finrank ℚ L ≤ D := by
    rw [← Module.finrank_mul_finrank ℚ P.K L, QuadField.finrank_eq_two]
    exact Nat.mul_le_mul_left 2 hDim
  have hMin (j : J) : (minpoly ℚ (y j)).natDegree ≤ D := by
    let a : L := ⟨y j, hValue j⟩
    have heq : minpoly ℚ (y j) = minpoly ℚ a := minpoly.algHom_eq
      (L.val.restrictScalars ℚ) L.val.injective a
    rw [heq]
    exact (minpoly.natDegree_le a).trans hDimQ
  have hNorm (j : J) (σ : ℂ ≃+* ℂ) : ‖σ (y j)‖ ≤ B :=
    norm_rankVacuumSample_le V (x j) C hC σ
  choose F hF using fun j => exists_monic_polynomial_of_conjugate_bound
    (W.isIntegral_rankVacuumSample V (x j)) D B (Nat.pow_pos (by decide)) (hMin j) (hNorm j)
  exact ⟨F, hF⟩

end Parameters

end New

end
