import New.Derivatives.Vacuum.StandardDataProducts
import New.UpperBound.Kernels.ProjectiveLiftSamples

/-!
# Projective Fourier inversion of an original vacuum

The inversion list supplies its own marked anchor. The same finite
Heisenberg phases and prime-to-prime normalization used for the integral
vacuum then give integral coefficients for the projective vacuum.
-/

noncomputable section

namespace New.Parameters

open NumberField Space

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {V : Space (P.E s) n ε} [V.IsStd]

open scoped Pointwise in
/-- The original Fourier inversion gives an integral expansion of the
vacuum divided by a nonzero sample of maximal marked norm. Both the
sample and translation lists use the original period denominator. -/
theorem exists_projectiveVacuumInversionSamples {b : ℕ} (hb : p.Coprime b) {F : 𝒮 V}
    (hF_value : V.θ F = 1)
    (hF_theta : IsThetaFunction ((b : P.E s) • idealLattice (P.E s) n) (entireTheta F)) :
    let M : ℂ := (b * b : ℕ) ^ Fintype.card (InfinitePlace (P.E s) × n)
    ∃ (Y J : Type) (_ : Fintype Y) (_ : Fintype J)
      (u : Y → n → 𝔸f (P.E s)) (y : Y × J → n → 𝔸f (P.E s))
      (phase a : Y × J → embValRing) (i₀ : Y),
      (∀ i, b • u i ∈ stdLattice (P.E s) n) ∧
      (∀ j, b • y j ∈ stdLattice (P.E s) n) ∧
      V.vacElem (finVec (u i₀)) ≠ 0 ∧
      (∀ i, ‖ιₚ (intVacuum V (finVec (u i)) / intVacuum V (finVec (u i₀)))‖ ≤ 1) ∧
      (∀ j, (a j : ℂ) = M⁻¹ *
        (intVacuum V (finVec (u j.1)) / intVacuum V (finVec (u i₀))) * (phase j : ℂ)) ∧
      (intVacuum V (finVec (u i₀)))⁻¹ • intVacuum V =
        ∑ j : Y × J, a j • V.ϱ (finVec (y j)) F := by
  let M : ℂ := (b * b : ℕ) ^ Fintype.card (InfinitePlace (P.E s) × n)
  obtain ⟨Y, J, _, _, u, y, phase, hu, hy, hNonzero, hInv⟩ :=
    exists_vacuumInversionSamples (V := V) hb hF_value hF_theta
  obtain ⟨i₀, hi₀, hMax⟩ := exists_vacuumSample_anchor_with_norm_div_le_one (p := p) V u hNonzero
  let A : ℂ := intVacuum V (finVec (u i₀))
  have hCoeff (i : Y) : ‖ιₚ (M⁻¹ * (intVacuum V (finVec (u i)) / A))‖ ≤ 1 := by
    simpa [M, A, hb.norm_natCast_eq_one] using hMax i
  let r (i : Y) : embValRing := ⟨M⁻¹ * (intVacuum V (finVec (u i)) / A), hCoeff i⟩
  let a (j : Y × J) : embValRing := r j.1 * phase j
  refine ⟨Y, J, inferInstance, inferInstance, u, y, phase, a, i₀, hu, hy, hi₀, hMax, fun _ ↦ rfl, ?_⟩
  have hScaled : A⁻¹ • intVacuum V = (A⁻¹ * P.vacuumScale s ^ Fintype.card n) • V.vacElem := by
    rw [intVacuum, smul_smul]
  have hSample (i : Y) : ((A⁻¹ * P.vacuumScale s ^ Fintype.card n) • V.vacElem)
      (finVec (u i)) = intVacuum V (finVec (u i)) / A := by
    rw [← hScaled, Space.smul_apply, div_eq_mul_inv, mul_comm]
  rw [hScaled, hInv (A⁻¹ * P.vacuumScale s ^ Fintype.card n)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hSample j.1]
  exact (mul_smul (r j.1) (phase j) _).symm


open scoped Pointwise in
/-- One marked anchor and one original test vector work for every
Heisenberg translation. The translated projective numerator has
coefficients bounded by the norm of its literal integer denominator. -/
theorem exists_projectiveVacuumTranslateExpansion {b : ℕ} (hb : p.Coprime b) {F : 𝒮 V}
    (hF_value : V.θ F = 1)
    (hF_theta : IsThetaFunction ((b : P.E s) • idealLattice (P.E s) n) (entireTheta F)) :
    ∃ (J : Type) (_ : Fintype J) (u : n → 𝔸f (P.E s)) (y : J → n → 𝔸f (P.E s)),
      b • u ∈ stdLattice (P.E s) n ∧
      (∀ j, b • y j ∈ stdLattice (P.E s) n) ∧ V.vacElem (finVec u) ≠ 0 ∧
      ∀ (x : n → 𝔸f (P.E s)) (d : ℤ), ∃ a : J → ℂ,
        (∀ j, ‖ιₚ (a j)‖ ≤ ‖(d : ℂ_[p])‖) ∧
        ((d : ℂ) / intVacuum V (finVec u)) • V.finHeisenbergOp x (intVacuum V) =
          ∑ j : J, a j • V.ϱ (finVec (x + y j)) F := by
  obtain ⟨Y, J, _, _, u, y, _, a, i₀, hu, hy, hi₀, _, _, hInv⟩ :=
    exists_projectiveVacuumInversionSamples hb hF_value hF_theta
  refine ⟨Y × J, inferInstance, u i₀, y, hu i₀, hy, hi₀, fun x d ↦ ?_⟩
  choose c hc using fun j : Y × J ↦ exists_finHeisenbergOp_rho_eq_smul x (y j) F
  let coeff (j : Y × J) : ℂ := (d : ℂ) * ((a j * c j : embValRing) : ℂ)
  refine ⟨coeff, fun j ↦ ?_, ?_⟩
  · change ‖ιₚ ((d : ℂ) * ((a j * c j : embValRing) : ℂ))‖ ≤ _
    rw [map_mul, map_intCast, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (a j * c j).2
  · rw [div_eq_mul_inv, mul_smul, ← map_smul, hInv, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(V.finHeisenbergOp x).map_smul_of_tower, hc j]
    simp only [coeff, mul_smul]
    exact congrArg ((d : ℂ) • ·) (mul_smul (a j) (c j) _).symm

end New.Parameters

namespace New.Data

open NumberField Space Parameters

variable {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]

open scoped Pointwise in
/-- The same marked anchor works for all actual translated data at a
source stage. Each denominator-weighted datum is a combination of
translates of the same test vector, with the stated coefficient cap. -/
theorem exists_projectiveTranslateDatum_expansion (j : ℕ) {b : ℕ} (hb : p.Coprime b)
    {F : 𝒮 (D.homX j)} (hF_value : (D.homX j).θ F = 1)
    (hF_theta : IsThetaFunction
      ((b : D.E) • idealLattice D.E (D.X (j + 1) × D.X j)) (entireTheta F)) :
    ∃ (J : Type) (_ : Fintype J) (u : D.X (j + 1) × D.X j → 𝔸f D.E)
      (y : J → D.X (j + 1) × D.X j → 𝔸f D.E),
      b • u ∈ stdLattice D.E (D.X (j + 1) × D.X j) ∧
      (∀ i, b • y i ∈ stdLattice D.E (D.X (j + 1) × D.X j)) ∧
      (D.homX j).vacElem (finVec u) ≠ 0 ∧
      ∀ (x : D.Translations) (d : ℤ), ∃ a : J → ℂ,
        (∀ i, ‖ιₚ (a i)‖ ≤ ‖(d : ℂ_[p])‖) ∧
        (D.projectiveTranslateDatum x j u d).val =
          ∑ i : J, a i • (D.homX j).ϱ (finVec (x j + y i)) F := by
  obtain ⟨J, _, u, y, hu, hy, hNonzero, hExp⟩ :=
    exists_projectiveVacuumTranslateExpansion hb hF_value hF_theta
  refine ⟨J, inferInstance, u, y, hu, hy, hNonzero, fun x d ↦ ?_⟩
  obtain ⟨a, ha, hEq⟩ := hExp (x j) d
  exact ⟨a, ha, by
    simpa only [projectiveTranslateDatum, translateDatum, Submodule.coe_smul,
      heisenbergFinPart_apply_coe] using hEq⟩

end New.Data
