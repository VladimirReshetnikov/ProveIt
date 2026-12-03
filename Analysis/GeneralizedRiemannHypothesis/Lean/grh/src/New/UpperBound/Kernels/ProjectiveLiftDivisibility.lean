import New.Derivatives.Vacuum.Divisibility
import New.UpperBound.Kernels.ProjectiveLiftFactorization

/-!
# Divisibility of the projective lift at non-split primes

The same marked anchor gives the original theta normal form on the
vacuum quotient. The anchor norm then factors out of every original
minor-product entry of the source kernel.
-/

noncomputable section

open NumberField Fintype

namespace New.Parameters

open Space

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ} {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- One marked anchor gives the non-split normal form for every
original level-one datum after division by the anchor. -/
theorem exists_projectiveJetSeries_hasNormalForm (V : Space (P.E s) n ε) [V.IsStd]
    (hp : chiK P.d p ≠ 1) :
    ∃ (b : ℕ) (u₀ : n → 𝔸f (P.E s)), p.Coprime b ∧
      b • u₀ ∈ stdLattice (P.E s) n ∧ V.vacElem (finVec u₀) ≠ 0 ∧
      ∀ {f : 𝒮 V}, f ∈ standardData V 1 → ∀ {c : ℂ}, ‖ιₚ c‖ ≤ 1 →
        ∃ (ϖ : ℂ_[p]) (l : ℕ → ℕ → valRingCp p), ‖ϖ‖ = p ^ (-varpiValuation P.d p) ∧
          HasNormalForm (partnerExponents P.d p) (P.partner s p) ϖ l
            ((V.jetSeries (c * P.jetScale s) ((intVacuum V (finVec u₀))⁻¹ • f)).map ιₚ) := by
  obtain ⟨b, u₀, hb, hu₀, hNonzero, hFactor⟩ := exists_projectiveJetSeries_thetaProd_factorization
    (p := p) V
  refine ⟨b, u₀, hb, hu₀, hNonzero, fun {f} hf {c} hc ↦ ?_⟩
  obtain ⟨J, _, u, m, hResolution, hu, H, hH, hθ⟩ :=
    hFactor (δ := 1) (N := 1) one_ne_zero (by simp) hf
  exact exists_hasNormalForm_jetSeries_of_thetaProd hp hc hResolution hu hH
    (by simpa using hθ (1 : ℤ))

variable {n' : Type} [Fintype n'] [DecidableEq n'] {κ : P.Φ s → ℕ → ℕ}

/-- The norm of a single original marked anchor factors out of the
minor-product bound for every standard datum in the source lift. -/
theorem exists_norm_jet_minorProd_jetSeries_le_anchor (hp : chiK P.d p ≠ 1)
    {c : ℂ} (hc : ‖ιₚ c‖ ≤ 1) :
    let V := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
    let N := card n'
    ∃ (b : ℕ) (u₀ : n' × n → 𝔸f (P.E s)), p.Coprime b ∧
      b • u₀ ∈ stdLattice (P.E s) (n' × n) ∧ V.vacElem (finVec u₀) ≠ 0 ∧
      ∀ {f : 𝒮 V}, f ∈ standardData V 1 →
        ∀ (i' : WeylIndex n' κ) (y : P.Φ s → n → ℕ → valRingCp p),
          ‖jet ℂ_[p] (minorProd i' fun (τ : P.Φ s) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p]))
              ((V.jetSeries (c * P.jetScale s) f).map ιₚ)‖ ≤
            ‖ιₚ (intVacuum V (finVec u₀))‖ *
              (p ^ (-(predictedDivisibility P.d p (P.partner s p) κ N -
                card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max (boxes κ N) 1 : ℕ)))) : ℝ) := by
  let V := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
  obtain ⟨b, u₀, hb, hu₀, hNonzero, hNF⟩ := exists_projectiveJetSeries_hasNormalForm V hp
  refine ⟨b, u₀, hb, hu₀, hNonzero, fun {f} hf i' y ↦ ?_⟩
  obtain ⟨ϖ, l, hϖ, hForm⟩ := hNF hf hc
  let A : ℂ := intVacuum V (finVec u₀)
  have hA : A ≠ 0 := intVacuum_anchor_ne_zero V u₀ hNonzero
  have hRaw : f = A • (A⁻¹ • f) := by rw [smul_smul, mul_inv_cancel₀ hA, one_smul]
  have hSeries : (V.jetSeries (c * P.jetScale s) f).map ιₚ =
      ιₚ A • (V.jetSeries (c * P.jetScale s) (A⁻¹ • f)).map ιₚ := by
    conv_lhs => rw [hRaw]
    simp [MvPowerSeries.smul_eq_C_mul]
  rw [hSeries, map_smul, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (P.norm_jet_minorProd_le_of_hasNormalForm s hp hϖ hForm i' y) (norm_nonneg _)

end New.Parameters

namespace New.Data

open Parameters Kernel Space Gf

variable {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The exact projective translated datum at a non-split prime raises
the original gauge by the predicted bound times its denominator norm.
The marked anchor is shared by all translations and denominators at
the stage. -/
theorem exists_projectiveTranslateDatum_mem_raises_neg_divisibilityBound
    (hp : chiK P.d p ≠ 1) (ϑ : D.Twist) (j : ℕ) :
    ∃ (b : ℕ) (u₀ : D.X (j + 1) × D.X j → 𝔸f D.E), p.Coprime b ∧
      b • u₀ ∈ stdLattice D.E (D.X (j + 1) × D.X j) ∧
      (D.homX j).vacElem (finVec u₀) ≠ 0 ∧
      ∀ (x : D.Translations), (D.translateDatum x j).val ∈ standardData (D.homX j) 1 →
        ∀ d : ℤ, D.projectiveTranslateDatum x j u₀ d ∈ (D.liftKernel ϑ j).raises (p := p) 1 1
          (‖(d : ℂ_[p])‖ * (p ^ (-D.divisibilityBound p j ∅) : ℝ)) := by
  obtain ⟨b, u₀, hb, hu₀, hNonzero, hBound⟩ := exists_norm_jet_minorProd_jetSeries_le_anchor
    (n := D.X j) (n' := D.X (j + 1)) (κ := D.columnCount) hp norm_star_piMBar_le_one
  refine ⟨b, u₀, hb, hu₀, hNonzero, fun x hx d ↦ ?_⟩
  let A : ℂ := intVacuum (D.homX j) (finVec u₀)
  have hA : A ≠ 0 := intVacuum_anchor_ne_zero (D.homX j) u₀ hNonzero
  have hExp : D.divisibilityBound p j ∅ =
      predictedDivisibility P.d p (P.partner D.towerExp p) D.columnCount (D.n (j + 1)) -
        D.f * D.n (j + 1) ^ 3 * (1 + Real.logb p (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ)) := by
    simp [divisibilityBound, eraseHeightOne_empty]
  have hRaw : D.translateDatum x j ∈ (D.liftKernel ϑ j).raises (p := p) 1 1
      (‖ιₚ A‖ * (p ^ (-D.divisibilityBound p j ∅) : ℝ)) := by
    have hOne : (D.liftKernel ϑ j).ω (1, 1 * 1 * 1) (D.translateDatum x j) =
        D.translateDatum x j := by simp [Prod.mk_one_one]
    rw [← hOne]
    refine omega_mem_raises_of_jet_minorProd_le hx (one_mem _) (one_mem _)
      (d := 1) (u := 1) (by simp) fun f hf i' y ↦ ?_
    simpa only [diagonalWeight_one, one_mul, card_X, ← hExp] using hBound hf i' y
  change ((d : ℂ) / A) • D.translateDatum x j ∈ _
  refine (D.liftKernel ϑ j).smul_mem_raises hRaw ?_
  rw [map_div₀, map_intCast, norm_div, ← mul_assoc,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ((map_ne_zero ιₚ).mpr hA))]


/-- The original weak-chain support supplies the level-one guard at a
non-split prime away from the two level primes in `D.M`. The selected
anchors and period denominators work simultaneously on every stage
and every supported tuple. -/
theorem IsWeakChainDatum.exists_projectiveRaises_neg_divisibilityBound
    {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ} (hΨ : IsWeakChainDatum ϑ Ψ)
    (hp : chiK P.d p ≠ 1) (hQ : p.Coprime ϑ.normQ) (hN : p ≠ D.N) (hM : ¬p ∣ D.M) :
    ∃ (b : ℕ → ℕ) (u₀ : ∀ j, D.X (j + 1) × D.X j → 𝔸f D.E),
      (∀ j, p.Coprime (b j) ∧ b j • u₀ j ∈ stdLattice D.E (D.X (j + 1) × D.X j) ∧
        (D.homX j).vacElem (finVec (u₀ j)) ≠ 0) ∧
      ∀ x ∈ Ψ.support, ∀ (j : ℕ) (d : ℤ),
        D.projectiveTranslateDatum x j (u₀ j) d ∈ (D.liftKernel ϑ j).raises (p := p) 1 1
          (‖(d : ℂ_[p])‖ * (p ^ (-D.divisibilityBound p j ∅) : ℝ)) := by
  choose b u₀ hb hu₀ hNonzero hRaise using
    fun j ↦ D.exists_projectiveTranslateDatum_mem_raises_neg_divisibilityBound hp ϑ j
  exact ⟨b, u₀, fun j ↦ ⟨hb j, hu₀ j, hNonzero j⟩, fun x hx j d ↦
    hRaise j x (hΨ.translateDatum_mem_standardData hQ hN hx j (.inr hM)) d⟩

/-- The projective stage estimates give the original restricted-chain
gauge with the empty-erasure divisibility at every stage. Each stage
can use any nonzero integer denominator. -/
theorem IsWeakChainDatum.gaugeLe_restrictedChain_projective_levelOne
    {D : Data P} {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ} (hΨ : IsWeakChainDatum ϑ Ψ)
    (hp : chiK P.d p ≠ 1) (hQ : p.Coprime ϑ.normQ) (hN : p ≠ D.N) (hM : ¬p ∣ D.M)
    (d : ℕ → ℤ) (hd : ∀ j < D.m, d j ≠ 0)
    {v : D.SourceForm} (hv : v ∈ D.integralSourceForms) :
    GaugeLe 1 (p ^ ∑ j ∈ Finset.range D.m, -D.divisibilityBound p j ∅)
      (restrictedChain ϑ Ψ v) := by
  obtain ⟨b, u₀, hu₀, hRaise⟩ :=
    IsWeakChainDatum.exists_projectiveRaises_neg_divisibilityBound D hΨ hp hQ hN hM
  exact hΨ.gaugeLe_restrictedChain_of_projectiveRaises hQ hN
    (r := fun j ↦ -D.divisibilityBound p j ∅) u₀ d
    (fun j _ ↦ (hu₀ j).2.2) hd (fun x hx j _ ↦ hRaise x hx j (d j)) hv

end New.Data
