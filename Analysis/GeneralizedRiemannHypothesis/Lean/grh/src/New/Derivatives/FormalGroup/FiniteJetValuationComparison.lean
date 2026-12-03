import New.Derivatives.FormalGroup.FiniteJetResidueQuotient
import New.Reduction.Lattices.ColengthMinorQuotientTest
import New.UpperBound.Divisibility.EdgeColengthCoefficientRing

/-!
# Divisibility of the original minor in the local residue field

An integral minor represented in the chosen finite field has the
same p-adic value as the original minor. Divisibility by this minor
is preserved because both coefficient rings read divisibility by
the same valuation.
-/

noncomputable section

namespace New

open Padic Module Polynomial Matrix

variable {p : ℕ} [Fact p.Prime]
  (L : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- The original inclusion of the local integral ring into the chosen
p-adic completion. -/
def padicIntegralClosureMap : integralClosure ℤ_[p] L →+* ℂ_[p] :=
  (algebraMap (PadicAlgCl p) ℂ_[p]).comp
    (L.val.toRingHom.comp (integralClosure ℤ_[p] L).val.toRingHom)

theorem padicIntegralClosureMap_apply (x : integralClosure ℤ_[p] L) :
    padicIntegralClosureMap L x = (((x : L) : PadicAlgCl p) : ℂ_[p]) := rfl

private theorem padicIntegralClosureMap_norm_le_one (x : integralClosure ℤ_[p] L) :
    ‖padicIntegralClosureMap L x‖ ≤ 1 := by
  let y : PadicAlgCl p := (x : L)
  have hInt : IsIntegral ℤ_[p] y :=
    (isIntegral_algHom_iff (L.val.restrictScalars ℤ_[p]) L.val.injective).2 x.prop
  rw [padicIntegralClosureMap_apply, PadicComplex.norm_extends, ← PadicAlgCl.spectralNorm_eq]
  change spectralValue (minpoly ℚ_[p] y) ≤ 1
  apply (spectralValue_le_one_iff (minpoly.monic (Algebra.IsIntegral.isIntegral y))).2
  intro i
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] hInt, Polynomial.coeff_map]
  exact ((minpoly ℤ_[p] y).coeff i).prop

/-- The actual finite extension integral ring uses the same
divisibility order as its embedded p-adic numbers. -/
theorem padicIntegralClosure_dvd_iff (x y : integralClosure ℤ_[p] L) :
    x ∣ y ↔ ‖padicIntegralClosureMap L y‖ ≤ ‖padicIntegralClosureMap L x‖ := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [map_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (padicIntegralClosureMap_norm_le_one L w)
  · intro h
    let z : L := (y : L) / (x : L)
    have hz : (((z : PadicAlgCl p) : ℂ_[p])) ∈ valRingCp p := by
      rw [mem_valRingCp]
      change ‖(algebraMap (PadicAlgCl p) ℂ_[p]) (L.val z)‖ ≤ 1
      rw [show z = (y : L) / (x : L) from rfl, map_div₀, map_div₀, norm_div]
      exact div_le_one_of_le₀ h (norm_nonneg _)
    let w := padicResidueRepresentative L z hz
    refine ⟨w, Subtype.ext ?_⟩
    change (y : L) = (x : L) * ((y : L) / (x : L))
    apply (mul_div_cancel_of_imp' ?_).symm
    intro hx
    have hx0 : padicIntegralClosureMap L x = 0 := by
      rw [padicIntegralClosureMap_apply, hx]
      simp
    have hy0 : padicIntegralClosureMap L y = 0 := by
      simpa [hx0] using h
    have inj : Function.Injective (padicIntegralClosureMap L) :=
      (algebraMap (PadicAlgCl p) ℂ_[p]).injective.comp
        (L.val.injective.comp Subtype.val_injective)
    exact congrArg Subtype.val (inj (hy0.trans (map_zero _).symm))

variable [PadicPlace p]

private theorem embValRing_dvd_iff_norm_le (x y : embValRing) :
    x ∣ y ↔ ‖ιₚ (y : ℂ)‖ ≤ ‖ιₚ (x : ℂ)‖ :=
  (Valuation.integer.integers ((NormedField.valuation (K := ℂ_[p])).comap ιₚ)).dvd_iff_le

/-- The original selected determinant divides its prime-power target
exactly when the selected local determinant divides the target in
the finite quotient at one extra power of precision. -/
theorem selected_minor_dvd_iff_local_quotient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι embValRing) (B : Matrix ι ι (integralClosure ℤ_[p] L))
    (h : ∀ i j, padicIntegralClosureMap L (B i j) = ιₚ (A i j : ℂ))
    (s : ι → ι ⊕ ι) (j e : ℕ) :
    let Q := Ideal.Quotient.mk (padicResidueIdeal L (e+1))
    ((colengthAugmentedMatrix A ((p : embValRing)^j)).submatrix id s).det ∣ (p : embValRing)^e ↔
      (((colengthAugmentedMatrix B ((p : integralClosure ℤ_[p] L)^j)).submatrix id s).map Q).det ∣
        Q ((p : integralClosure ℤ_[p] L)^e) := by
  dsimp only
  let x := ((colengthAugmentedMatrix A ((p : embValRing)^j)).submatrix id s).det
  let y := ((colengthAugmentedMatrix B ((p : integralClosure ℤ_[p] L)^j)).submatrix id s).det
  let f := ιₚ.comp embValRing.subtype
  have comparison : padicIntegralClosureMap L y = f x := by
    dsimp only [x, y]
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext i m
    cases hs : s m with
    | inl u =>
      simpa [submatrix, colengthAugmentedMatrix, hs, f] using h i u
    | inr u =>
      by_cases hu : i = u
      · subst u
        simp [submatrix, colengthAugmentedMatrix, hs, f, smul_eq_mul]
      · simp [submatrix, colengthAugmentedMatrix, hs, f, hu, smul_eq_mul]
  let : ValuationRing (integralClosure ℤ_[p] L) := ValuationRing.iff_dvd_total.2 ⟨fun u v => by
    rw [padicIntegralClosure_dvd_iff, padicIntegralClosure_dvd_iff]
    exact le_total _ _⟩
  have hp : ¬IsUnit (p : integralClosure ℤ_[p] L) := by
    rw [isUnit_iff_dvd_one, padicIntegralClosure_dvd_iff, map_one, map_natCast, norm_one]
    exact not_le_of_gt norm_p_lt_one
  have original : x ∣ (p : embValRing)^e ↔ y ∣ (p : integralClosure ℤ_[p] L)^e := by
    rw [embValRing_dvd_iff_norm_le, padicIntegralClosure_dvd_iff, comparison]
    change ‖f ((p : embValRing)^e)‖ ≤ ‖f x‖ ↔
      ‖padicIntegralClosureMap L ((p : integralClosure ℤ_[p] L)^e)‖ ≤ ‖f x‖
    simp only [map_pow, map_natCast]
  let Q := Ideal.Quotient.mk (padicResidueIdeal L (e+1))
  have mapDet : Q y =
      (((colengthAugmentedMatrix B ((p : integralClosure ℤ_[p] L)^j)).submatrix id s).map Q).det := by
    let B' := (colengthAugmentedMatrix B ((p : integralClosure ℤ_[p] L)^j)).submatrix id s
    change Q B'.det = (Q.mapMatrix B').det
    exact RingHom.map_det (R := integralClosure ℤ_[p] L) (S := PadicResidueQuotient L (e+1)) Q B'
  change x ∣ (p : embValRing)^e ↔
    (((colengthAugmentedMatrix B ((p : integralClosure ℤ_[p] L)^j)).submatrix id s).map Q).det ∣
      Q ((p : integralClosure ℤ_[p] L)^e)
  rw [← mapDet]
  exact original.trans (dvd_primePow_iff_quotient_dvd hp y e)

end New

end
