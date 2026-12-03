import New.UpperBound.Kernels.ProjectiveVacuumInversion

/-!
# Theta-product factorization of the projective lift data

The marked anchor is chosen on the actual Fourier inversion list of
the original tight theta test frame. The factorization of an original
standard datum divided by that anchor has an integral residual series.
Multiplying by the literal integer denominator scales that same series.
-/

noncomputable section

open NumberField ComplexConjugate

namespace New.Parameters
open Space

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  (V : Space (P.E s) n ε) [V.IsStd]

/-- One marked anchor works for every level and every original
standard datum. The residual series for the numerator is the same
integral series multiplied by its integer denominator. -/
theorem exists_projectiveJetSeries_thetaProd_factorization :
    ∃ (b : ℕ) (u₀ : n → 𝔸f (P.E s)), p.Coprime b ∧
      b • u₀ ∈ stdLattice (P.E s) n ∧ V.vacElem (finVec u₀) ≠ 0 ∧
      ∀ {δ : 𝓞 P.K} {N : ℕ}, δ ≠ 0 → δ * conj (δ : ℂ) = N →
        ∀ {f : 𝒮 V}, f ∈ standardData V δ →
          ∃ (J : Type) (_ : Fintype J) (u : J → n → P.E s) (m : J → ℕ),
            IsResolution u m ∧
            (∀ j, finiteImage (u j) ∈
              integralAfter (1 : 𝓞 P.K) fun v : FinPlace (P.E s) ↦ ↑p ∈ v.asIdeal) ∧
            ∃ H ∈ P.cmCurve.multiSeriesRing (daggerForms u), ∀ d : ℤ,
              (V.jetSeries (conj (δ : ℂ) * (P.areaScale / P.cmPeriod))
                (((d : ℂ) / intVacuum V (finVec u₀)) • f)).map ιₚ =
                  P.cmCurve.thetaProd (daggerForms u) m ^ N * ((d : ℂ_[p]) • H) := by
  obtain ⟨b, I, _, w, F, hFrame, hF_value, hF_theta⟩ := exists_isVacuumTestFrame p V
  obtain ⟨Y, K, _, _, u₀, y, _, a, i₀, hu₀, hy, hNonzero, _, _, hExp⟩ :=
    exists_projectiveVacuumInversionSamples hFrame.coprime hF_value hF_theta
  refine ⟨b, u₀ i₀, hFrame.coprime, hu₀ i₀, hNonzero, fun {δ N} hδ hN {f} hf ↦ ?_⟩
  obtain ⟨J, _, u, m, hResolution, hu, H, hH, hFactor⟩ :=
    exists_jetSeries_map_eq_thetaProd_pow_mul_of_scaled_expansion hδ hN hFrame hy hExp hf
  refine ⟨J, inferInstance, u, m, hResolution, hu, H, hH, fun d ↦ ?_⟩
  let c : ℂ := conj (δ : ℂ) * (P.areaScale / P.cmPeriod)
  let A : ℂ := intVacuum V (finVec (u₀ i₀))
  change (V.jetSeries c (((d : ℂ) / A) • f)).map ιₚ = _
  rw [div_eq_mul_inv, mul_smul]
  calc
    (V.jetSeries c ((d : ℂ) • (A⁻¹ • f))).map ιₚ =
        (d : ℂ_[p]) • (V.jetSeries c (A⁻¹ • f)).map ιₚ := by
      simp [MvPowerSeries.smul_eq_C_mul]
    _ = _ := by rw [hFactor, mul_smul_comm]

end New.Parameters

namespace New.Data

open Parameters Space

variable {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The factorization is on the actual source projective translated
datum. Its anchor, resolution and integral residual factor are
independent of the integer denominator. -/
theorem exists_projectiveTranslateDatum_thetaProd_factorization (j : ℕ) :
    let V := D.homX j
    let n := D.X (j + 1) × D.X j
    ∃ (b : ℕ) (u₀ : n → 𝔸f D.E), p.Coprime b ∧ b • u₀ ∈ stdLattice D.E n ∧
      V.vacElem (finVec u₀) ≠ 0 ∧
      ∀ {δ : 𝓞 P.K} {N : ℕ}, δ ≠ 0 → δ * conj (δ : ℂ) = N →
        ∀ (x : D.Translations), (D.translateDatum x j).val ∈ standardData V δ →
          ∃ (J : Type) (_ : Fintype J) (u : J → n → D.E) (m : J → ℕ),
            IsResolution u m ∧
            (∀ i, finiteImage (u i) ∈
              integralAfter (1 : 𝓞 P.K) fun v : FinPlace D.E ↦ ↑p ∈ v.asIdeal) ∧
            ∃ H ∈ P.cmCurve.multiSeriesRing (daggerForms u), ∀ d : ℤ,
              (V.jetSeries (conj (δ : ℂ) * (P.areaScale / P.cmPeriod))
                (D.projectiveTranslateDatum x j u₀ d).val).map ιₚ =
                  P.cmCurve.thetaProd (daggerForms u) m ^ N * ((d : ℂ_[p]) • H) := by
  obtain ⟨b, u₀, hb, hu₀, hNonzero, hFactor⟩ := exists_projectiveJetSeries_thetaProd_factorization
    (p := p) (D.homX j)
  refine ⟨b, u₀, hb, hu₀, hNonzero, fun {δ N} hδ hN x hx ↦ ?_⟩
  simpa only [projectiveTranslateDatum, Submodule.coe_smul] using hFactor hδ hN hx

end New.Data
