import New.UpperBound.Kernels.ProjectiveLiftGauge
import New.Derivatives.Vacuum.VacuumSampleResidueCode
import New.Derivatives.Vacuum.ProjectiveVacuumSample

/-!
# Exact finite local samples for projective lifts

At one marked finite place one can take an anchor of maximal norm
among the finite sample list. The original sample ratios then have
integral coordinates in the bounded Fourier field. Heisenberg
translation introduces the original finite adelic character.
-/

noncomputable section

namespace New.Parameters

open NumberField Space Module Padic Real

variable {P : Parameters} {s : ℕ} {Γ : Type} [Fintype Γ] {c : ℂ}
  {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- A maximal marked anchor makes the exact original sample ratios
integral at the chosen finite place. -/
theorem exists_vacuumSample_anchor_with_norm_div_le_one
    {J n : Type} [Fintype J] [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space (P.E s) n ε) (x : J → n → 𝔸f (P.E s))
    (h : ∃ j, V.vacElem (finVec (x j)) ≠ 0) :
    ∃ j₀, V.vacElem (finVec (x j₀)) ≠ 0 ∧
      ∀ j, ‖ιₚ (intVacuum V (finVec (x j)) / intVacuum V (finVec (x j₀)))‖ ≤ 1 := by
  classical
  obtain ⟨j, hj⟩ := h
  let a (i : J) := intVacuum V (finVec (x i))
  obtain ⟨j₀, _, hMax⟩ := Finset.exists_max_image Finset.univ
    (fun i : J => ‖ιₚ (a i)‖) ⟨j, Finset.mem_univ _⟩
  have hj' : ιₚ (a j) ≠ 0 := by
    exact (map_ne_zero ιₚ).2 (intVacuum_anchor_ne_zero V (x j) hj)
  have hPos : 0 < ‖ιₚ (a j₀)‖ := (norm_pos_iff.mpr hj').trans_le (hMax j (Finset.mem_univ _))
  refine ⟨j₀, ?_, fun i => ?_⟩
  · intro h₀
    simp [a, intVacuum, Space.smul_apply, h₀] at hPos
  · change ‖ιₚ (a i / a j₀)‖ ≤ 1
    rw [map_div₀, norm_div, div_le_one hPos]
    exact hMax i (Finset.mem_univ _)

/-- On a finite set of actual samples the bounded Fourier field and
the maximal marked anchor give exact integral local coordinates
for the project's original vacuum ratios. -/
theorem RankOneVacuumFourierWitness.exists_integral_field_for_projectiveRankVacuumSamples
    (W : P.RankOneVacuumFourierWitness s Γ c) {J n : Type} [Fintype J]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd]
    (x : J → n → 𝔸f (P.E s)) (h : ∃ j, V.vacElem (finVec (x j)) ≠ 0)
    (M : ℕ) (hM : 0 < M) (hx : ∀ j i, (M : 𝔸f (P.E s)) * x j i ∈ Ô (P.E s)) :
    let D := 2 * (((12 * Fintype.card (ClassGroup (𝓞 P.K))) *
      (2 * ((M * P.q₁ s) * P.q₁ s ^ 3)^2)^2) * (2 * ((M * P.q₁ s) * P.q₁ s)^2))
    ∃ j₀, V.vacElem (finVec (x j₀)) ≠ 0 ∧
      ∃ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : Module.Finite ℚ_[p] L),
        finrank ℚ_[p] L ≤ D ∧
        ∃ a : J → integralClosure ℤ_[p] L, ∀ j,
          (((a j : L) : PadicAlgCl p) : ℂ_[p]) =
            ιₚ (intVacuum V (finVec (x j)) / intVacuum V (finVec (x j₀))) := by
  obtain ⟨j₀, hj₀, hMax⟩ := exists_vacuumSample_anchor_with_norm_div_le_one (p := p) V x h
  obtain ⟨K, hFinK, hDimK, _, hRatio⟩ := W.exists_field_for_rankVacuumSamples V x M hM hx
  let a (j : J) := intVacuum V (finVec (x j)) / intVacuum V (finVec (x j₀))
  have hMem (j : J) : a j ∈ K := by
    dsimp only [a]
    simp only [intVacuum, V.smul_apply]
    rw [mul_div_mul_left _ _ (pow_ne_zero _ (P.vacuumScale_ne_zero s))]
    exact hRatio j j₀
  have hFiniteQ : Module.Finite ℚ K := Module.Finite.trans P.K K
  let f := ιₚ.comp (algebraMap K ℂ)
  let y (j : J) : K := ⟨a j, hMem j⟩
  obtain ⟨L, hFinL, hDimL, z, hz⟩ := exists_integral_local_field_repr f y hMax
  refine ⟨j₀, hj₀, L, hFinL, hDimL.trans ?_, z, hz⟩
  rw [← Module.finrank_mul_finrank ℚ P.K K, QuadField.finrank_eq_two]
  exact Nat.mul_le_mul_left 2 hDimK

/-- One bounded residue word gives the exact local coordinate digits
of the original sample ratios in the same basis as the multiplication
table. The denominator is avoided by choosing the anchor at this place. -/
theorem RankOneVacuumFourierWitness.exists_residueCode_for_projectiveRankVacuumSamples
    (W : P.RankOneVacuumFourierWitness s Γ c) {m : ℕ}
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space (P.E s) n ε) [V.IsStd]
    (x : Fin m → n → 𝔸f (P.E s)) (h : ∃ j, V.vacElem (finVec (x j)) ≠ 0)
    (M : ℕ) (hM : 0 < M) (hx : ∀ j i, (M : 𝔸f (P.E s)) * x j i ∈ Ô (P.E s))
    (k : ℕ) (hk : 0 < k) :
    let D := 2 * (((12 * Fintype.card (ClassGroup (𝓞 P.K))) *
      (2 * ((M * P.q₁ s) * P.q₁ s ^ 3)^2)^2) * (2 * ((M * P.q₁ s) * P.q₁ s)^2))
    ∃ j₀, V.vacElem (finVec (x j₀)) ≠ 0 ∧
      ∃ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : Module.Finite ℚ_[p] L),
        finrank ℚ_[p] L ≤ D ∧
        ∃ (a : Fin m → integralClosure ℤ_[p] L) (values products : ℕ),
          values < (p^k)^(m*D) ∧ products < (p^k)^(D^3) ∧
          products = padicResidueTableWord L k ∧
          (∀ j, (((a j : L) : PadicAlgCl p) : ℂ_[p]) =
            ιₚ (intVacuum V (finVec (x j)) / intVacuum V (finVec (x j₀)))) ∧
          ∀ i (j : Fin (finrank ℚ_[p] L)),
            (values / (p^k)^(j.val + finrank ℚ_[p] L * i.val)) % p^k =
              (padicResidueCoordinates L k (a i) j).val := by
  obtain ⟨j₀, hj₀, L, hFinite, hDim, a, ha⟩ :=
    W.exists_integral_field_for_projectiveRankVacuumSamples (p := p) V x h M hM hx
  exact ⟨j₀, hj₀, L, hFinite, hDim, a, vacuumSampleResidueWord L k a, padicResidueTableWord L k,
    vacuumSampleResidueWord_lt L k _ hk hDim a, padicResidueTableWord_lt L k _ hk hDim,
    rfl, ha, vacuumSampleResidueWord_digit L k a⟩

end New.Parameters

namespace New.Data

open NumberField Space Parameters Matrix stdLattice

variable {P : Parameters} (D : Data P)

/-- Each finite evaluation of the exact projective translated datum is
one bounded projective vacuum sample times the original character. -/
theorem projectiveTranslateDatum_apply_finVec (x : D.Translations) (j : ℕ)
    (u y : D.X (j + 1) × D.X j → 𝔸f D.E) (d : ℤ) :
    let w := traceOneAdele * half * star (x j) ⬝ᵥ (x j) + half * star (x j) ⬝ᵥ y
    (D.projectiveTranslateDatum x j u d).val (finVec y) =
      selfDualAddChar D.E w *
        ((d : ℂ) * (intVacuum (D.homX j) (finVec (y + x j)) /
          intVacuum (D.homX j) (finVec u))) := by
  let V := D.homX j
  let F := intVacuum V
  let w := traceOneAdele * half * star (x j) ⬝ᵥ (x j) + half * star (x j) ⬝ᵥ y
  have hTranslate : (D.translateDatum x j).val (finVec y) =
      selfDualAddChar D.E w * F (finVec (y + x j)) := by
    rw [translateDatum, heisenbergFinPart_apply_coe]
    change V.finHeisenbergOp (x j) F (finVec y) = _
    rw [← theta_rho]
    simp only [w, finHeisenbergOp, semichar, _root_.smul_apply, map_smul,
      rho_finVec_rho_finVec, smul_eq_mul, ← mul_assoc, ← AddChar.map_add_eq_mul, theta_rho]
  change (((d : ℂ) / F (finVec u)) • (D.translateDatum x j).val) (finVec y) = _
  rw [V.smul_apply, hTranslate]
  ring

/-- The actual finite character leaves the marked norm of the projective
sample unchanged. -/
theorem norm_iota_projectiveTranslateDatum_apply_finVec
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (x : D.Translations) (j : ℕ)
    (u y : D.X (j + 1) × D.X j → 𝔸f D.E) (d : ℤ) :
    ‖ιₚ ((D.projectiveTranslateDatum x j u d).val (finVec y))‖ =
      ‖ιₚ ((d : ℂ) * (intVacuum (D.homX j) (finVec (y + x j)) /
        intVacuum (D.homX j) (finVec u)))‖ := by
  rw [D.projectiveTranslateDatum_apply_finVec, map_mul, norm_mul, P.norm_map_selfDualAddChar,
    one_mul]

end New.Data
