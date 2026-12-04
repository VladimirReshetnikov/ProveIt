import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianSampleMarginComparison
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianGeneralCoefficientNames

/-!
# Transfer of a sampled margin through a bounded Euler correction

A change of character modulus multiplies a Dirichlet factor by local
Euler corrections. The numerical transfer below uses the exact product
of the sampled factor and its correction and accepts a squared-norm
bound on the correction.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianEulerFactorMargin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul scalar_congr positive_product represents represents_rescale)
open GaussianRationalMetric (qnormSq qsub qnormSq_represents qsub_represents
  comparison_to_cleared comparison_of_cleared)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open ComplexLogarithmRemainder (normSq scale)
open GaussianRootAlgebra (sub)
open GaussianRationalProductWitness (normNumerator normDenominator norm_represents
  norm_multiply qnormSq_congr)
open GaussianSampleMarginComparison (norm_cap_iff norm_lower_iff norm_denominator_positive)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalIntegerNormalization (normalize normalize_preserves_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Remove a correction with squared norm at most `P/Q` from the exact
product, retaining the lower margin `(U*Q)/(V*P)` for the other factor. -/
theorem margin_of_product (z e U V P Q : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hP : Γ ⊢[PRAAx] le one P)
    (hQ : Γ ⊢[PRAAx] le one Q)
    (margin : Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat U) V) (qnormSq (qmul z e)))
    (cap : Γ ⊢[PRAAx] rationalLE (qnormSq e) (normalize (ZT.ofNat P) Q)) :
    Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat (U * Q)) (V * P)) (qnormSq z) := by
  have hprod := RationalRepresentations.represents_multiply (Γ := Γ) _ _ _ _ _ _
    (norm_represents z) (norm_represents e)
  have hp : Γ ⊢[PRAAx] RationalArithmetic.represents (qnormSq (qmul z e))
      (ZT.ofNat (normNumerator z * normNumerator e))
      (normDenominator z * normDenominator e) := by
    refine scalar_congr (norm_multiply z e).eqSymm ?_ (.eqRefl _) hprod
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat]
    ipra_simps
  have lower := comparison_to_cleared _ _ _ _ _ _
    (normalize_preserves_value (ZT.ofNat U) V hV) hp margin
  have upper := (norm_cap_iff e P Q hQ).iffMp cap
  have scaleLower : Γ ⊢[PRAAx]
      le (normDenominator e * ((U * Q) * normDenominator z))
        ((V * normNumerator z) * (Q * normNumerator e)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left Q lower)
  have scaleUpper := le_congr (.eqRefl _) (show Γ ⊢[PRAAx]
    (V * normNumerator z) * (P * normDenominator e) ≐
      normDenominator e * ((V * P) * normNumerator z) by ipra_ring)
    (mul_le_mul_left (V * normNumerator z) upper)
  have scaled := le_trans scaleLower scaleUpper
  exact (norm_lower_iff z (U * Q) (V * P) (positive_product _ _ hV hP)).iffMpr
    (Common.mul_cancel_le (norm_denominator_positive e) scaled)

/-- The same transfer consumes the margin on the original sampled code
once an exact object equality identifies the changed-level product. -/
theorem margin_of_changed_level (z inflated e U V P Q : PTm n)
    (identify : Γ ⊢[PRAAx] inflated ≐ qmul z e)
    (hV : Γ ⊢[PRAAx] le one V) (hP : Γ ⊢[PRAAx] le one P)
    (hQ : Γ ⊢[PRAAx] le one Q)
    (margin : Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat U) V) (qnormSq inflated))
    (cap : Γ ⊢[PRAAx] rationalLE (qnormSq e) (normalize (ZT.ofNat P) Q)) :
    Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat (U * Q)) (V * P)) (qnormSq z) :=
  margin_of_product z e U V P Q hV hP hQ
    (rationalLE_congr (.eqRefl _) (qnormSq_congr identify) margin) cap

/-- A squared margin of `4U/V` on a reference transfers the margin
`U/V` to a sample with squared error at most `U/V`. Both comparisons
are on the actual Gaussian codes. -/
theorem margin_after_error (r t U V : PTm n)
    (hV : Γ ⊢[PRAAx] le one V)
    (reference : Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat (two * two * U)) V) (qnormSq r))
    (error : Γ ⊢[PRAAx] rationalLE (qnormSq (qsub r t)) (normalize (ZT.ofNat U) V)) :
    Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat U) V) (qnormSq t) := by
  let D := rawDen r * rawDen t
  let R := scale (rawDen t) (rawGaussian r)
  let T := scale (rawDen r) (rawGaussian t)
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (raw_den_positive r) (raw_den_positive t)
  have hr : Γ ⊢[PRAAx] represents r R D :=
    represents_rescale r (rawGaussian r) (rawDen r) (rawDen t) (raw_represents r)
  have ht : Γ ⊢[PRAAx] represents t T D :=
    GaussianRationalSyntheticDivision.rescale_to t (rawGaussian t) (rawDen t) (rawDen r)
      D (raw_represents t) (mul_comm _ _)
  let L := D * D * U
  have lower : Γ ⊢[PRAAx] le (two * two * L) (normSq R * V) :=
    le_congr (by dsimp [L]; ipra_ring) (.eqRefl _)
      (comparison_to_cleared _ _ _ _ _ _
        (normalize_preserves_value (ZT.ofNat (two * two * U)) V hV)
        (qnormSq_represents r R D hD hr) reference)
  have upper : Γ ⊢[PRAAx] le (normSq (sub R T) * V) L :=
    le_congr (mul_comm _ _) (mul_comm _ _)
      (comparison_to_cleared _ _ _ _ _ _
        (qnormSq_represents (qsub r t) (sub R T) D hD (qsub_represents r t R T D hD hr ht))
        (normalize_preserves_value (ZT.ofNat U) V hV) error)
  have tri := mul_le_mul_right V (GaussianGeneralCoefficientNames.native_reference_triangle (Γ := Γ) R T)
  have twice : Γ ⊢[PRAAx] le (two * L) (two * (normSq T * V)) := by
    apply le_of_eq_add (d := monus (normSq R * V) (two * two * L) +
      monus ((two * normSq T + two * normSq (sub R T)) * V) (normSq R * V) +
      two * monus L (normSq (sub R T) * V))
    ipra_lc natEq (eq_add_of_le lower) + natEq (eq_add_of_le tri) + 2 * natEq (eq_add_of_le upper)
  exact comparison_of_cleared _ _ _ _ _ _ hV (positive_product _ _ hD hD)
    (normalize_preserves_value (ZT.ofNat U) V hV) (qnormSq_represents t T D hD ht)
    (Common.mul_cancel_le (le_succ_self one) twice)

/-- Allow a certified error in the sampled change-of-level product.
The retained squared margin pays both the sampling error and the
bounded correction. -/
theorem margin_of_approximate_changed_level (z inflated e U V P Q : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hP : Γ ⊢[PRAAx] le one P)
    (hQ : Γ ⊢[PRAAx] le one Q)
    (margin : Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat (two * two * U)) V) (qnormSq inflated))
    (error : Γ ⊢[PRAAx] rationalLE (qnormSq (qsub inflated (qmul z e))) (normalize (ZT.ofNat U) V))
    (cap : Γ ⊢[PRAAx] rationalLE (qnormSq e) (normalize (ZT.ofNat P) Q)) :
    Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat (U * Q)) (V * P)) (qnormSq z) :=
  margin_of_product z e U V P Q hV hP hQ
    (margin_after_error inflated (qmul z e) U V hV margin error) cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianEulerFactorMargin
