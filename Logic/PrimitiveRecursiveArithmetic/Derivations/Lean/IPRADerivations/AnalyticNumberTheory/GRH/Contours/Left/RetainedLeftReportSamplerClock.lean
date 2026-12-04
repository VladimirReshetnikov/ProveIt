import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedScheduledOccurrenceContour
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedReportScaleTerms

/-! The scheduled rectangle's exact kernel clock pays the original left
sampling threshold at either of the two report cutoffs. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftReportSamplerClock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (positive_product)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open OneSidedReportScaleTerms (reportLT)
open QuarticTaylorBudgets (strictBinaryLength)
open RawCharacterRealWeightAgreement (rawClock)
open RetainedKernelNumeratorPolynomial (degreeCount phaseClock requiredClock)
open RetainedScheduledOccurrenceContour
  (sampleClock sampleClockAt scaleFactor scale_factor_positive meshFactor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem report_cutoff_length_fits (n₀ y h : PTm n)
    (hny : Γ ⊢[PRAAx] le n₀ y) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] le (reportLT n₀) (succ (binaryLength (y+h))) := by
  let w := two+monus (two*n₀) one
  let B := binaryLength (y+h)
  let L := reportLT n₀
  have mon : Γ ⊢[PRAAx] le (monus (two*n₀) one) (two*n₀) :=
    GaussianRationalMonicReconstruction.monus_le_left _ _
  have width : Γ ⊢[PRAAx] le two (two*h) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left two hh)
  have hw : Γ ⊢[PRAAx] le w (two*(y+h)) :=
    le_trans (add_le_add_left two mon)
      (le_congr (add_comm _ _) (by ipra_ring) (add_le_add₂ (mul_le_mul_left two hny) width))
  have pow : Γ ⊢[PRAAx] le w (unit (succ B)) :=
    le_congr (.eqRefl _) ((pw_succ two B).eqTrans (by ipra_ring)).eqSymm
      (le_trans hw (mul_le_mul_left two (binary_length_correct (Γ := Γ) (y+h)).andE₁))
  refine .orE (lt_or_le (succ B) L) ?_ .hyp0
  have low : lt (succ B) L :: Γ ⊢[PRAAx] lt (succ B) (binaryLength w) := .hyp0
  exact .botE _ ((binary_length_minimal w (succ B) low).impE pow.wk)

private theorem threshold_le_twelve_bits (n₀ y h : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 3) y) (hny : Γ ⊢[PRAAx] le n₀ y) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] le (num 6+num 6*reportLT n₀) (num 12*binaryLength (y+h)) := by
  let B := binaryLength (y+h)
  have hB : Γ ⊢[PRAAx] le two B := by
    refine .orE (lt_or_le one B) .hyp0 ?_
    let Δ := le B one :: Γ
    have high : Δ ⊢[PRAAx] le (y+h) two :=
      le_trans (binary_length_correct (Γ := Δ) (y+h)).andE₁
        (le_congr (.eqRefl _) (pw_one two) (pw_le_pw_exp Common.one_le_two (Prf.hyp0 : Δ ⊢[PRAAx] le B one)))
    have bad := le_trans (le_trans hy.wk (le_add_right y h)) high
    exact .botE _ (le_lt_absurd _ bad (le_refl (num 3)))
  have fit := add_le_add_left (num 6) (mul_le_mul_left (num 6) (report_cutoff_length_fits n₀ y h hny hh))
  have spare : Γ ⊢[PRAAx] le (num 12) (num 6*B) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 6) hB)
  have grow : Γ ⊢[PRAAx] le (num 6+num 6*succ B) (num 12*B) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right (num 6*B) spare)
  exact le_trans fit grow

/-- The actual scheduled contour sampler already pays the left kernel
clock at either original cutoff, whenever the earlier cutoff is at most
the current one. No extra sampler refinement is needed. -/
theorem report_left_clock_le_sample_clock (C p n₀ y h H J V R S : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 3) y) (hny : Γ ⊢[PRAAx] le n₀ y) (hh : Γ ⊢[PRAAx] le one h)
    (hH : Γ ⊢[PRAAx] le one H) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le (num 6+num 6*reportLT n₀) (sampleClock C p (binaryLength (y+h)) H J y h V R S) := by
  let B := binaryLength (y+h)
  let W := H+two
  let F := scaleFactor C p B H J y h V R
  let T := F*S
  let d := degreeCount p B W
  let phase := phaseClock p B W
  have Tpos : Γ ⊢[PRAAx] le one T := positive_product _ _ (scale_factor_positive C p B H J y h V R) hS
  have small : Γ ⊢[PRAAx] le (num 3) W :=
    le_congr (by ipra_ring) (.eqRefl _) (add_le_add_right two hH)
  have blocks : Γ ⊢[PRAAx] le (num 12*B) (num 4*(B*W)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 4*B) small)
  have degree : Γ ⊢[PRAAx] le (num 4*(B*W)) d := le_add_left _ _
  have phaseFloor : Γ ⊢[PRAAx] le d phase := le_add_left _ _
  have scale : Γ ⊢[PRAAx] le phase (phase*T) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left phase Tpos)
  have raw : Γ ⊢[PRAAx] le (phase*T) (rawClock phase T) :=
    le_trans (le_succ_self _) (le_add_right _ _)
  have required : Γ ⊢[PRAAx] le (rawClock phase T) (requiredClock p B W T) := le_add_left _ _
  have scheduled : Γ ⊢[PRAAx] le (requiredClock p B W T) (sampleClock C p B H J y h V R S) := le_add_right _ _
  exact le_trans (threshold_le_twelve_bits n₀ y h hy hny hh)
    (le_trans blocks (le_trans degree (le_trans phaseFloor (le_trans scale (le_trans raw (le_trans required scheduled))))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftReportSamplerClock
