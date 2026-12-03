import New.UpperBound.Divisibility.ValuationAtNonSplitPrimes
import New.UpperBound.Kernels.ProjectiveLiftDivisibility

/-!
# Projective lift estimates at marked neighbors

Division by the fixed Fourier anchor preserves the original charged
Schur-jet bound. The mark, its neighbors, the charges and their diagonal
weights are those of the original lift.
-/

noncomputable section

open NumberField

namespace New.Parameters

open Space

variable {P : Parameters} {s : ℕ} {n n' : Type}
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {p : ℕ} [Fact p.Prime] [PadicPlace p] {κ : P.Φ s → ℕ → ℕ}

/-- On the original Schur entries the anchor norm factors out of the
charged estimate. One choice of anchor works for all admissible
erasure sets and charges. -/
theorem exists_norm_schurJet_jetSeries_le_of_charges_anchor (hp : chiK P.d p ≠ 1)
    (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    {c : ℂ} (hc : ‖ιₚ c‖ ≤ 1) :
    let V := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
    let N := Fintype.card n'
    let B := boxes κ N
    ∃ (b : ℕ) (u₀ : n' × n → 𝔸f (P.E s)), p.Coprime b ∧
      b • u₀ ∈ stdLattice (P.E s) (n' × n) ∧ V.vacElem (finVec u₀) ≠ 0 ∧
      ∀ {f : 𝒮 V}, f ∈ standardData V 1 →
        ∀ (erasedPlaces : Finset (P.Φ s)) (chargeExp : P.Φ s → ℕ → n' → ℕ),
          (∀ e ∈ partnerExponents P.d p, IsChargeExponent (P.partner s p e) erasedPlaces chargeExp) →
          ∀ (i' : WeylIndex n' κ) (i : WeylIndex n κ),
            ‖ιₚ (schurJet κ (V.jetSeries (c * P.jetScale s) f) i' i)‖ ≤
              ‖ιₚ (intVacuum V (finVec u₀))‖ *
                (p ^ (fillingCharge chargeExp i' -
                  (predictedDivisibility P.d p (P.partner s p) (eraseHeightOne κ erasedPlaces) N +
                    gammaPrime P.d p * (B - boxes (eraseHeightOne κ erasedPlaces) N) -
                    Fintype.card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max B 1 : ℕ)))) : ℝ) := by
  let V := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
  obtain ⟨b, u₀, hb, hu₀, hNonzero, hNF⟩ := exists_projectiveJetSeries_hasNormalForm V hp
  refine ⟨b, u₀, hb, hu₀, hNonzero, fun {f} hf erasedPlaces chargeExp hCharge i' i ↦ ?_⟩
  obtain ⟨ϖ, l, hϖ, hForm⟩ := hNF hf hc
  let A : ℂ := intVacuum V (finVec u₀)
  have hA : A ≠ 0 := intVacuum_anchor_ne_zero V u₀ hNonzero
  let F := V.jetSeries (c * P.jetScale s) f
  let G := (V.jetSeries (c * P.jetScale s) (A⁻¹ • f)).map ιₚ
  have hRaw : f = A • (A⁻¹ • f) := by rw [smul_smul, mul_inv_cancel₀ hA, one_smul]
  have hSeries : F.map ιₚ = ιₚ A • G := by
    dsimp only [F, G]
    conv_lhs => rw [hRaw]
    simp [MvPowerSeries.smul_eq_C_mul]
  change ‖ιₚ (schurJet κ F i' i)‖ ≤ _
  rw [show ιₚ (schurJet κ F i' i) = schurJet κ (F.map ιₚ) i' i by
    simp [schurJet, map_jet, map_schur hκ], hSeries]
  have hScalar : schurJet κ (ιₚ A • G) i' i = ιₚ A * schurJet κ G i' i := by
    simp [schurJet, smul_eq_mul]
  rw [hScalar, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (norm_schurJet_le_of_hasNormalForm_of_charges hp hκ hϖ hForm erasedPlaces chargeExp hCharge i' i)
    (norm_nonneg _)

end New.Parameters

namespace New.Data

open Finset Real Polynomial SiegelWeil Gf Parameters Kernel Space

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The actual projective translated datum, evaluated at any of the
original marked neighbors, has the source bound multiplied by the
norm of its integer denominator. The anchor is shared by all marked
sets, neighbors, and translations at the stage. -/
theorem exists_projectiveTranslateDatum_ω_mem_raises (D : Data P)
    (hp : chiK P.d p ≠ 1) (ϑ : D.Twist) (j : ℕ) :
    ∃ (b : ℕ) (u₀ : D.X (j + 1) × D.X j → 𝔸f D.E), p.Coprime b ∧
      b • u₀ ∈ stdLattice D.E (D.X (j + 1) × D.X j) ∧
      (D.homX j).vacElem (finVec u₀) ≠ 0 ∧
      ∀ {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) (x : D.Translations),
        (D.translateDatum x j).val ∈ standardData (D.homX j) 1 →
        ∀ (d : ℤ) {g : (l : Λ) → GL (D.X (j + 1)) (LocField l.val)},
          (∀ l : Λ, ∃ i ≤ D.ceilLogLifts p, g l ∈ basicDoubleCoset (D.X (j + 1)) l.val i) →
          (D.liftKernel ϑ j).ω (1, ofSplitPlaces hΛ.star_notMem g)
            (D.projectiveTranslateDatum x j u₀ d) ∈
            (D.liftKernel ϑ j).raises (p := p) 1 1
              (‖(d : ℂ_[p])‖ * (p ^ (∑ l ∈ Λ, heckeScalingExponent l + liftLoss Λ j) : ℝ)) := by
  obtain ⟨b, u₀, hb, hu₀, hNonzero, hBound⟩ := exists_norm_schurJet_jetSeries_le_of_charges_anchor
    hp (D.isLiftWeight_columnCount j).1 norm_star_piMBar_le_one
  refine ⟨b, u₀, hb, hu₀, hNonzero, fun {Λ} hΛ x hx d {g} hg ↦ ?_⟩
  let A : ℂ := intVacuum (D.homX j) (finVec u₀)
  have hA : A ≠ 0 := intVacuum_anchor_ne_zero (D.homX j) u₀ hNonzero
  have hRaw := hΛ.ω_ofSplitPlaces_mem_raises_of_chargedJet_le ϑ hx hg
    (C := ‖ιₚ A‖) (norm_nonneg _) fun J f hf rowFilling colFilling ↦ by
      simp_rw [divisibilityBound, ← card_X]
      exact hBound hf _ _ (hΛ.neighborCharge_ne_zero_or_partner J) rowFilling colFilling
  rw [projectiveTranslateDatum, map_smul]
  refine (D.liftKernel ϑ j).smul_mem_raises hRaw ?_
  rw [map_div₀, map_intCast, norm_div, ← mul_assoc,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ((map_ne_zero ιₚ).mpr hA))]


/-- On the original weak support, markedness and twist coprimality
give the level-one premise for all stages. The selected anchors
therefore give the neighbor estimates throughout the chain. -/
theorem IsWeakChainDatum.exists_projectiveRaises_at_markedNeighbors
    {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ} (hΨ : IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) :
    ∃ (b : ℕ → ℕ) (u₀ : ∀ j, D.X (j + 1) × D.X j → 𝔸f D.E),
      (∀ j, p.Coprime (b j) ∧ b j • u₀ j ∈ stdLattice D.E (D.X (j + 1) × D.X j) ∧
        (D.homX j).vacElem (finVec (u₀ j)) ≠ 0) ∧
      ∀ x ∈ Ψ.support, ∀ (j : ℕ) (d : ℤ) {g : (l : Λ) → GL (D.X (j + 1)) (LocField l.val)},
        (∀ l : Λ, ∃ i ≤ D.ceilLogLifts p, g l ∈ basicDoubleCoset (D.X (j + 1)) l.val i) →
        (D.liftKernel ϑ j).ω (1, ofSplitPlaces hΛ.star_notMem g)
          (D.projectiveTranslateDatum x j (u₀ j) d) ∈
          (D.liftKernel ϑ j).raises (p := p) 1 1
            (‖(d : ℂ_[p])‖ * (p ^ (∑ l ∈ Λ, heckeScalingExponent l + liftLoss Λ j) : ℝ)) := by
  obtain ⟨hM, hN, _⟩ := hΛ.not_dvd_M_mul_N
  choose b u₀ hb hu₀ hNonzero hRaise using
    fun j ↦ D.exists_projectiveTranslateDatum_ω_mem_raises hΛ.isSmallNonsplit.2 ϑ j
  exact ⟨b, u₀, fun j ↦ ⟨hb j, hu₀ j, hNonzero j⟩, fun x hx j d {g} hg ↦
    hRaise j hΛ x (hΨ.translateDatum_mem_standardData hQ hN hx j (.inr hM)) d hg⟩

end New.Data
