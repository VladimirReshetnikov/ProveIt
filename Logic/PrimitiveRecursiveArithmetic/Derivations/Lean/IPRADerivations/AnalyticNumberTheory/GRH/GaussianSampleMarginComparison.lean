import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalProductWitness

/-!
# Cleared comparisons for individual Gaussian-rational samples

The comparisons use the same actual raw numerator and denominator
as the sample product. They accept a rational upper cap and return a
rational lower margin from the cleared selected-slot inequality.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianSampleMarginComparison

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (qnormSq comparison_to_cleared comparison_of_cleared)
open GaussianRationalProductWitness (normNumerator normDenominator norm_represents
  subst_normNumerator subst_normDenominator)
open GaussianRationalHorner (positive_product)
open GaussianRationalL1 (raw_den_positive)
open RationalArgmin (rationalLE)
open RationalIntegerNormalization (normalize normalize_preserves_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem norm_denominator_positive (z : PTm n) : Γ ⊢[PRAAx] le one (normDenominator z) :=
  positive_product _ _ (raw_den_positive z) (raw_den_positive z)

/-- The squared norm of an actual sample is at most `P/Q` exactly when
its own decoded numerator and denominator satisfy the cleared comparison. -/
theorem norm_cap_iff (z P Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] Fm.iff (rationalLE (qnormSq z) (normalize (ZT.ofNat P) Q))
      (le (Q * normNumerator z) (P * normDenominator z)) := by
  have hz := norm_represents (Γ := Γ) z
  have hcap := normalize_preserves_value (ZT.ofNat P) Q hQ
  exact .iffI
    (.impI (comparison_to_cleared _ _ _ _ _ _ hz.wk hcap.wk Prf.hyp0))
    (.impI (comparison_of_cleared _ _ _ _ _ _ (norm_denominator_positive z).wk hQ.wk
      hz.wk hcap.wk Prf.hyp0))

/-- A common integer cap yields a cleared comparison without a scale
factor on the numerator. -/
theorem norm_integer_cap_iff (z B : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (rationalLE (qnormSq z) (normalize (ZT.ofNat B) one))
      (le (normNumerator z) (B * normDenominator z)) := by
  have h := norm_cap_iff (Γ := Γ) z B one (le_refl one)
  exact .iffI
    (.impI (le_congr (one_mul _) (.eqRefl _) (h.wk.iffMp Prf.hyp0)))
    (.impI (h.wk.iffMpr (le_congr (one_mul _).eqSymm (.eqRefl _) Prf.hyp0)))

/-- Read the cap comparison in the actual numerator and denominator
bodies that form the two sample products. -/
theorem row_norm_cap_iff (f : PTm 2) (i x P Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] Fm.iff (rationalLE (qnormSq (inst2 f i x)) (normalize (ZT.ofNat P) Q))
      (le (Q * inst2 (normNumerator f) i x) (P * inst2 (normDenominator f) i x)) := by
  simpa only [inst2, subst_normNumerator, subst_normDenominator] using
    norm_cap_iff (inst2 f i x) P Q hQ

/-- A cleared natural lower bound is equivalent to the corresponding
rational comparison with an actual sample. -/
theorem norm_lower_iff (z U V : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] Fm.iff (rationalLE (normalize (ZT.ofNat U) V) (qnormSq z))
      (le (U * normDenominator z) (V * normNumerator z)) := by
  have hlo := normalize_preserves_value (ZT.ofNat U) V hV
  have hz := norm_represents (Γ := Γ) z
  refine .iffI (.impI ?_) (.impI ?_)
  · exact le_congr (mul_comm _ _) (mul_comm _ _)
      (comparison_to_cleared _ _ _ _ _ _ hlo.wk hz.wk Prf.hyp0)
  · exact comparison_of_cleared _ _ _ _ _ _ hV.wk (norm_denominator_positive z).wk hlo.wk hz.wk
      (le_congr (mul_comm _ _) (mul_comm _ _) Prf.hyp0)

/-- The squared lower margin after paying for the other `N - 1`
samples at a squared-norm cap `P/Q`. -/
def selectedMargin (A B P Q N : PTm n) : PTm n :=
  normalize (ZT.ofNat ((A * A) * pw Q (pred N))) ((B * B) * pw P (pred N))

ipra_subst selectedMargin [RationalIntegerNormalization.subst_normalize, PTm.subst_pred]

/-- Return the selected-factor arithmetic inequality to the original
rational squared norm comparison. -/
theorem selected_margin_iff (z A B P Q N : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] Fm.iff (rationalLE (selectedMargin A B P Q N) (qnormSq z))
      (le (((A * A) * pw Q (pred N)) * normDenominator z)
        (((B * B) * pw P (pred N)) * normNumerator z)) :=
  norm_lower_iff _ _ _
    (positive_product _ _ (positive_product _ _ hB hB) (pw_one_le hP _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianSampleMarginComparison
