import IPRADerivations.Core.SelectedRatioProductMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianSampleProductMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianSampleMarginComparison

/-!
# A lower margin for a selected Gaussian-rational sample

The lower test for the actual product of Gaussian-rational values implies
a lower test for any live sample. Each squared norm is capped as a fraction
using its own independently decoded denominator.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianRatioProductMargin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalMetric (qnormSq squaredTolerance)
open GaussianRationalProductWitness (normNumerator normDenominator subst_normNumerator subst_normDenominator)
open GaussianSampleProductMargin (product_margin_iff normNumeratorProduct normDenominatorProduct)
open GaussianSampleMarginComparison (row_norm_cap_iff norm_denominator_positive selectedMargin selected_margin_iff)
open RationalArgmin (rationalLE)
open RationalIntegerNormalization (normalize)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At a live slot, the product's squared margin pays for all the other
samples at the common rational cap (P/Q) on their squared norms. -/
theorem selected_sample_margin (f : PTm 2) (x N i A B P Q : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hB : Γ ⊢[PRAAx] le one B)
    (hP : Γ ⊢[PRAAx] le one P)
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hcap : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rationalLE (qnormSq (inst2 f (var 0) (Syn.shift x)))
        (normalize (ZT.ofNat (Syn.shift P)) (Syn.shift Q))))
    (hProduct : Γ ⊢[PRAAx] rationalLE (squaredTolerance A B) (qnormSq (qprod f N x))) :
    Γ ⊢[PRAAx] rationalLE (selectedMargin A B P Q N) (qnormSq (inst2 f i x)) := by
  have factors : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift Q * inst2 (normNumerator f) (var 0) (Syn.shift x))
        (Syn.shift P * inst2 (normDenominator f) (var 0) (Syn.shift x))) :=
    .allI (.impI ((row_norm_cap_iff f (var 0) (Syn.shift x) (Syn.shift P) (Syn.shift Q)
      (Order.shift_one_le hQ).wk).iffMp (.impE hcap.allOpen.wk Prf.hyp0)))
  have positive : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le one (inst2 (normDenominator f) (var 0) (Syn.shift x))) := by
    refine .allI (.impI ?_)
    simpa only [inst2, subst_normDenominator] using
      (norm_denominator_positive (inst2 f (var 0) (Syn.shift x)) :
        (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] _)
  have cleared := (product_margin_iff f N x A B hB).iffMp hProduct
  apply (selected_margin_iff (inst2 f i x) A B P Q N hB hP).iffMpr
  simpa only [inst2, subst_normNumerator, subst_normDenominator] using
    (cleared_margin_of_ratio_prod (normNumerator f) (normDenominator f)
      x N i P Q (A * A) (B * B) hi factors positive cleared)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianRatioProductMargin
