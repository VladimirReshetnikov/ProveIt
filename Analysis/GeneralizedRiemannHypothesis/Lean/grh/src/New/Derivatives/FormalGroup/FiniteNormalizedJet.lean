import New.Derivatives.Vacuum.Divisibility
import New.Derivatives.FormalGroup.FiniteJetCoefficientCut

/-!
# A finite coefficient presentation of the normalized source jet

The original theta product and the original integral parameter series
have an exact finite polynomial presentation below any specified total
degree. The integral witness contributes only its finite coefficient
prefix, while the theta and curve parameter factors contribute only their
original univariate Taylor prefixes.
-/

noncomputable section

namespace New.CMLattice

open FiniteJetCoefficientCut

open scoped BigOperators

set_option maxHeartbeats 700000

variable {d p : ℕ} [Fact p.Prime] [PadicPlace p]
variable {J X : Type} [Fintype J] [Fintype X] (C : CMLattice d)

private def finiteLinear {R : Type*} [CommRing R] (u : X → R) : MvPolynomial X R :=
  ∑ i : X, MvPolynomial.C (u i) * MvPolynomial.X i

private theorem coe_finiteLinear {R : Type*} [CommRing R] (u : X → R) :
    (finiteLinear u : MvPowerSeries X R) = linearSeries u := by
  simp only [finiteLinear, linearSeries, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    map_sum, map_mul, MvPowerSeries.smul_eq_C_mul]
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, MvPolynomial.coe_X]

/-- The finite Taylor prefix at the original linear form. It uses only
univariate coefficients below the same total degree cutoff. -/
def finiteLinearTaylor (F : PowerSeries ℂ_[p]) (u : X → ℂ_[p]) (B : ℕ) : MvPolynomial X ℂ_[p] :=
  ((Polynomial.aeval (finiteLinear u) (F.trunc B) : MvPolynomial X ℂ_[p]) :
    MvPowerSeries X ℂ_[p]).truncTotal B

omit [PadicPlace p] in
theorem finiteLinearTaylor_eq_truncTotal (F : PowerSeries ℂ_[p]) (u : X → ℂ_[p]) (B : ℕ) :
    finiteLinearTaylor F u B = (F.subst (linearSeries u)).truncTotal B := by
  ext z
  by_cases hz : z.degree < B
  · simp only [finiteLinearTaylor, MvPowerSeries.coeff_truncTotal _ hz, MvPolynomial.coeff_coe]
    simpa only [coe_finiteLinear] using
      coeff_power_subst_aeval_of_lt F (finiteLinear u)
        (by rw [coe_finiteLinear, constantCoeff_linearSeries]) B z hz
  · simp only [finiteLinearTaylor, MvPowerSeries.coeff_truncTotal_eq_zero _ (Nat.le_of_not_gt hz)]

/-- The bounded calculation from the exact original theta and curve
parameter prefixes and from the integral polynomial data. -/
def normalizedJetPolynomial (u : J → X → ℂ_[p]) (m : J → ℕ) (N B : ℕ)
    (G : MvPolynomial J (valRingCp p)) : MvPolynomial X ℂ_[p] :=
  (∏ j : J, finiteLinearTaylor (taylorVia ιₚ C.θ) (u j) B ^ m j) ^ N *
    MvPolynomial.aeval (fun j => finiteLinearTaylor (taylorVia ιₚ C.translatedY) (u j) B)
      (G.map (valRingCp p).subtype)

omit [PadicPlace p] in
private theorem truncTotal_seriesToCp (G : MvPowerSeries J (valRingCp p)) (B : ℕ) :
    (seriesToCp G).truncTotal B = (G.truncTotal B).map (valRingCp p).subtype := by
  ext z
  by_cases hz : z.degree < B
  · simp only [MvPowerSeries.coeff_truncTotal _ hz, MvPolynomial.coeff_map]
    rfl
  · simp only [MvPowerSeries.coeff_truncTotal_eq_zero _ (Nat.le_of_not_gt hz), MvPolynomial.coeff_map, map_zero]

/-- In the actual source factorization, every coefficient of total degree
below `B` is the coefficient of a polynomial computation with the
integral series witness truncated at `B`. -/
theorem exists_normalizedJetPolynomial (u : J → X → ℂ_[p]) (m : J → ℕ) (N B : ℕ)
    (H : MvPowerSeries X ℂ_[p]) (hH : H ∈ C.multiSeriesRing u) :
    ∃ G : MvPolynomial J (valRingCp p), (∀ a ∈ G.support, a.degree < B) ∧
      AgreesBelow B (C.thetaProd u m ^ N * H) (C.normalizedJetPolynomial u m N B G) := by
  classical
  obtain ⟨P, hP⟩ := C.mem_multiSeriesRing_iff.1 hH
  refine ⟨P.truncTotal B, ?_, ?_⟩
  · intro a ha
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp ha)
      (MvPowerSeries.coeff_truncTotal_eq_zero P (Nat.le_of_not_gt h))
  · have hTheta : AgreesBelow B (C.thetaProd u m)
        (∏ j : J, finiteLinearTaylor (taylorVia ιₚ C.θ) (u j) B ^ m j) := by
      unfold thetaProd
      apply AgreesBelow.prod
      intro j _
      apply AgreesBelow.pow
      intro a ha
      rw [finiteLinearTaylor_eq_truncTotal, MvPowerSeries.coeff_truncTotal _ ha]
    let A := fun j : J ↦ (taylorVia ιₚ C.translatedY).subst (linearSeries (u j))
    have hHcut : AgreesBelow B H
        (MvPolynomial.aeval (fun j => finiteLinearTaylor (taylorVia ιₚ C.translatedY) (u j) B)
          ((P.truncTotal B).map (valRingCp p).subtype)) := by
      intro a ha
      simp only [finiteLinearTaylor_eq_truncTotal]
      rw [← truncTotal_seriesToCp, ← hP]
      exact coeff_mvsubst_aeval_of_lt (seriesToCp P) A
        (fun j => C.constantCoeff_translatedY_subst_linearSeries (u j)) B a ha
    exact (hTheta.pow N).mul hHcut

end New.CMLattice

section NormalizedSource

open NumberField ComplexConjugate New.FiniteJetCoefficientCut

namespace New.Parameters

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} [V.IsStd] {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The normalized series of the actual source input has the finite
polynomial coefficient presentation at any requested total degree.
The only theorem-supplied integral factor data used in the polynomial
are the coefficients indexed below the cutoff. -/
theorem exists_normalizedSourceJet_polynomial {δ : 𝓞 P.K} {N : ℕ} (hδ : δ ≠ 0)
    (hN : δ * conj (δ : ℂ) = N) {f : 𝒮 V} (hf : f ∈ standardData V δ) (B : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (u : J → n → P.E s) (m : J → ℕ),
      IsResolution u m ∧
      (∀ j : J, finiteImage (u j) ∈
        integralAfter (1 : 𝓞 P.K) fun v : FinPlace (P.E s) ↦ ↑p ∈ v.asIdeal) ∧
      ∃ G : MvPolynomial J (valRingCp p),
        (∀ a ∈ G.support, a.degree < B) ∧
        AgreesBelow B ((V.jetSeries (star (δ : ℂ) * P.d * P.jetScale s) f).map ιₚ)
          (P.cmCurve.normalizedJetPolynomial
            (ιₚ ((P.d : ℂ) * P.periodFactor s) • daggerForms u) m N B G) := by
  obtain ⟨J, hJ, u, m, hr, hu, H, hH, hSeries⟩ := exists_jetSeries_map_eq_thetaProd_pow_mul hδ hN hf
  let a : ℂ := P.d * P.periodFactor s
  let muc := ιₚ a • daggerForms u
  let H' := H.rescale fun _ ↦ ιₚ a
  have hH' : H' ∈ P.cmCurve.multiSeriesRing muc := P.cmCurve.rescale_mem_multiSeriesRing (ιₚ a) hH
  have hScale : star (δ : ℂ) * P.d * P.jetScale s =
      a * (conj (δ : ℂ) * (P.areaScale / P.cmPeriod)) := by
    simp only [a, jetScale, starRingEnd_apply]
    ring
  have normalized :
      (V.jetSeries (star (δ : ℂ) * P.d * P.jetScale s) f).map ιₚ =
        P.cmCurve.thetaProd muc m ^ N * H' := by
    rw [hScale, V.jetSeries_mul_eq_rescale, map_rescale, hSeries, map_mul, map_pow,
      CMLattice.rescale_thetaProd]
  refine ⟨J, hJ, u, m, hr, hu, ?_⟩
  simpa only [normalized] using P.cmCurve.exists_normalizedJetPolynomial muc m N B H' hH'

/-- The finite polynomial's actual derivative coordinates have the original
local norm bound. This is the coefficient height in the factorial-cleared
representation used for residues. -/
theorem norm_divided_coefficient_normalizedSourceJet_le_one {δ : 𝓞 P.K} (hδ : δ ≠ 0)
    {f : 𝒮 V} (hf : f ∈ standardData V δ) (B : ℕ)
    (Q : MvPolynomial (InfinitePlace (P.E s) × n) ℂ_[p])
    (read : AgreesBelow B ((V.jetSeries (star (δ : ℂ) * P.d * P.jetScale s) f).map ιₚ) Q)
    (e : (InfinitePlace (P.E s) × n) →₀ ℕ) (he : e.degree < B) :
    ‖(e.prod fun _ n ↦ (n.factorial : ℂ_[p])) * Q.coeff e‖ ≤ 1 := by
  have h := norm_jet_jetSeries_le_one hδ hf (MvPolynomial.monomial e (1 : embValRing))
  rw [map_jet, MvPolynomial.map_map, MvPolynomial.map_monomial, map_one, jet_monomial, one_mul] at h
  rw [read e he]
  exact h

end New.Parameters

end NormalizedSource

end
