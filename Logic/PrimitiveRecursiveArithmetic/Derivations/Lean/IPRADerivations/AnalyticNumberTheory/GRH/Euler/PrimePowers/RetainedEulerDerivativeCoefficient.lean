import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.RetainedValuationLogarithm

/-! At the original right strip, the literal Euler convolution approximates
the logarithm-weighted Dirichlet coefficient at the same generated sample. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerDerivativeCoefficient

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono distance_radius_mono_same)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count)
open ComplexPhase (logSample)
open ChangedLevelPrimeFactor (primeSample sampleCost)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RawCharacterRightStripTail (strip_factor_bound)
open RetainedPrimePowerConvolution (convolution divisorLogSum)
open RetainedPrimePowerConvolutionClock (computedClock convolution_at_computed_clock)
open RetainedValuationLogarithm (valuationError divisor_log_at_dividend)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem valuation_error_square (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le (valuationError (succ m) m) (num 8*pw m two) := by
  have h : Γ ⊢[PRAAx] le (succ m) (two*m) :=
    le_congr (by ipra_ring) (by ipra_ring) (Common.add_le_add (le_refl m) hm)
  have square : Γ ⊢[PRAAx] le (succ m*succ m) ((two*m)*(two*m)) :=
    le_trans (mul_le_mul_left (succ m) h) (mul_le_mul_right (two*m) h)
  have pow : Γ ⊢[PRAAx] two*((two*m)*(two*m)) ≐ num 8*pw m two :=
    (show Γ ⊢[PRAAx] two*((two*m)*(two*m)) ≐ num 8*(m*m) by ipra_ring).eqTrans
      (congrMul (.eqRefl _) (Common.pw_two m).eqSymm)
  exact le_congr (by unfold valuationError; ipra_ring) pow (mul_le_mul_left two square)

/-- A reciprocal-square bound cancels the quadratic error budget of the reconstructed divisor logarithm. -/
theorem weighted_logarithm_error_of_bound (A l m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (cap : Γ ⊢[PRAAx] bounded A (num 17) (num 16*pw m two)) :
    Γ ⊢[PRAAx] distanceBounded (qmul A (divisorLogSum l m)) (qmul A (logSample l m))
      (num 9) (unit l) := by
  let P := pw m two
  have hU := unit_positive (Γ := Γ) l
  have hP := pw_one_le hm two
  have h16 := positive_product (Γ := Γ) (num 16) P (Common.one_le_succ (num 15)) hP
  have near := distance_radius_mono_same hU (valuation_error_square m hm)
    (distance_symmetric _ _ _ _ hU (divisor_log_at_dividend l m hm))
  have cross : Γ ⊢[PRAAx] le ((num 17*(num 8*P))*unit l) (num 9*((num 16*P)*unit l)) :=
    le_of_eq_add (d := num 8*P*unit l) (by ipra_ring)
  exact distance_radius_mono (qmul A (divisorLogSum l m)) (qmul A (logSample l m))
    (num 17*(num 8*P)) ((num 16*P)*unit l) (num 9) (unit l)
    (positive_product _ _ h16 hU) hU cross (distance_mul_left h16 hU cap near)

theorem weighted_logarithm_error (q ordinal c l K p tpos tneg den m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p) :
    let A := primeSample q ordinal c K p m two one tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (qmul A (divisorLogSum l m)) (qmul A (logSample l m))
      (num 9) (unit l) :=
  weighted_logarithm_error_of_bound _ l m hm
    (strip_factor_bound q ordinal c K p m two one tpos tneg den
      (Common.pos_of_one_le hq) hi hc hp hm (le_refl one)
      (le_congr (Common.mul_one_right two).eqSymm (.eqRefl _) (le_refl two)) hD)

/-- The actual convolution of the sampled Euler and Dirichlet rows
agrees with the positive logarithm-weighted derivative coefficient,
with only the original finite clocks and their two paid errors. -/
theorem convolution_at_derivative_coefficient (q ordinal c l p tpos tneg den m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hc' : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p) :
    let K := computedClock p m tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (convolution q ordinal c l K p tpos tneg den m)
      (qmul (primeSample q ordinal c K p m two one tpos tneg den) (logSample l m))
      ((succ m*(binaryLength m*sampleCost))*unit l+num 9*unit p) (unit p*unit l) := by
  let K := computedClock p m tpos tneg den
  exact GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _
    (unit_positive p) (unit_positive l)
    (convolution_at_computed_clock q ordinal c l p tpos tneg den m hq hi hm hD hc)
    (weighted_logarithm_error q ordinal c l K p tpos tneg den m hq hi hm hD hc' hp)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerDerivativeCoefficient
