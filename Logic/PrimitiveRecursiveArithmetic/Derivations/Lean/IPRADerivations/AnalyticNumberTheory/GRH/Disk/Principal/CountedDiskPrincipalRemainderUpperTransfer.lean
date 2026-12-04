import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskCauchyUnitCircle
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalNormBudget

/-! # The original principal remainder margin from its unit-circle cap -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalRemainderUpperTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open GaussianRationalHorner (evaluate qzero positive_product)
open GaussianRationalMetric (bounded squaredTolerance squared_tolerance_represents comparison_of_cleared)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binary_length_correct)
open CountedDiskBlaschkeCount (rootRadii)
open CountedDiskMercatorSchedule (outsideRoots)
open CountedDiskMercatorFactor (chartPoint)
open CountedDiskPoissonKernelMean (query)
open CountedDiskAffineNormMargin (normExponent)
open CountedDiskRemainderNormMargin (normalization remainder_lower)
open CountedDiskCauchyUnitCircle (unitCircleCap cap_on_inward_orbit)
open CountedDiskPrincipalNormBudget (majorant_reserve scaled_circle_budget report_exponent)
open OneSidedReportScaleTerms (reportJT)
open CountedGridResolutionTerm (majorantT)
open PrincipalTaylorPrescribedBudget (majorantBits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem lower_denominator_mono (z D E : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le D E) (hz : Γ ⊢[PRAAx] lower z one D) :
    Γ ⊢[PRAAx] lower z one E := by
  have pos := le_trans hD hE
  have order : Γ ⊢[PRAAx] RationalArgmin.rationalLE (squaredTolerance one E) (squaredTolerance one D) :=
    comparison_of_cleared _ _ _ _ _ _ (positive_product E E pos pos) (positive_product D D hD hD)
      (squared_tolerance_represents one E pos) (squared_tolerance_represents one D hD)
      (le_congr (by ipra_ring) (by ipra_ring) (le_mul_mono hE hE))
  exact RationalArgmin.transitive order hz

/-- Use the literal report majorant on the original unit circle. The
center bound and exact normalization yield the required original
(2^{-13β}) margin on the same reflected polynomial at the active query. -/
theorem report_remainder_lower (q y G d R U v : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hG : Γ ⊢[PRAAx] length G ≐ succ d)
    (hR : Γ ⊢[PRAAx] rootRadii R (length R)) (hU : Γ ⊢[PRAAx] outsideRoots U)
    (hv : Γ ⊢[PRAAx] bounded v (num 12) one) (he : Γ ⊢[PRAAx] normalization G R U)
    (hc : Γ ⊢[PRAAx] lower (evaluate G qzero) one (num 16))
    (hcap : Γ ⊢[PRAAx] unitCircleCap G (majorantT q (reportJT q y+num 8))) :
    Γ ⊢[PRAAx] lower (evaluate G (chartPoint (query v))) one
      (unit (num 13*majorantBits q (reportJT q y))) := by
  let J := reportJT q y
  let M := majorantT q (J+num 8)
  let β := majorantBits q J
  let B := β+num 7
  let e := num 4+normExponent B
  have count : Γ ⊢[PRAAx] le (two*M) (unit β) := (binary_length_correct _).andE₁
  have grow : Γ ⊢[PRAAx] le ((num 15*M)*unit (num 4)) ((num 16*M)*unit (num 4)) :=
    mul_le_mul_right _ (mul_le_mul_right _ (le_succ_self (num 15)))
  have budget := le_trans grow (scaled_circle_budget M β count)
  have bh := cap_on_inward_orbit G d R U B M hG hcap
  have center : Γ ⊢[PRAAx] lower (evaluate G qzero) one (unit (num 4)) :=
    lower_congr (.eqRefl _) (.eqRefl _) (pw_numeral 2 4).eqSymm hc
  have original := remainder_lower G R U B (num 4) (num 15*M) v hR hU hv he center bh budget
  have βlarge : Γ ⊢[PRAAx] le (num 89) β :=
    le_trans (le_of_eq_add (d := num 13) (by ipra_ring)) (majorant_reserve q y hq hy)
  exact lower_denominator_mono _ (unit e) _ (unit_positive e)
    (pw_le_pw_exp (Common.one_le_succ one) (report_exponent β βlarge)) original

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalRemainderUpperTransfer
