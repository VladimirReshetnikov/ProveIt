import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianEulerCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianSampleMarginComparison

/-!
# Unit-bounded observations of Euler factors

The existing squared-norm checker supplies a unit-bounded Gaussian
sample at every slot. A passing observation is selected verbatim.
This gives the modulus cap for the corrected fold without any
per-factor bound in its object context.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianEulerCorrectionUnitSamples

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_entry sequence_decode)
open ComplexLogarithmRemainder (zeroCode normSq_zero)
open GaussianRationalHorner (qzero ofGaussian_represents)
open GaussianRationalMetric (bounded bounded_of_same_denominator check checker_boolean checker_reflection
  qnormSq squaredTolerance)
open GaussianRationalReciprocal (bound_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalIntegerNormalization (normalize subst_normalize)
open GaussianEulerCorrection (correction correction_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Use the original observation if it passes the unit-radius test, with
zero as the total default. -/
def unitSample (x : PTm n) : PTm n := sel (check x one one) x qzero

ipra_subst unitSample [GaussianRationalMetric.check, GaussianRationalHorner.subst_qzero]

private def unitSampleBody : PTm 2 := unitSample (entry (var 1) (var 0))

/-- The same sample slots after the unit-radius check. -/
def unitSamples (Q Z : PTm n) : PTm n := sequence unitSampleBody (succ Q) Z

/-- Correction on the unit-bounded samples at the actual prime slots. -/
def unitCorrection (Q Z : PTm n) : PTm n := correction Q (unitSamples Q Z)

ipra_subst unitSamples
ipra_subst unitCorrection

theorem unit_sample_of_bound (x : PTm n) (h : Γ ⊢[PRAAx] bounded x one one) :
    Γ ⊢[PRAAx] unitSample x ≐ x :=
  sel_one ((checker_reflection x one one).iffMpr h)

private theorem zero_bounded : Γ ⊢[PRAAx] bounded (qzero : PTm n) one one :=
  bounded_of_same_denominator (le_refl one) (ofGaussian_represents zeroCode one (le_refl one))
    (le_congr normSq_zero.eqSymm (.eqRefl _) (zero_le _))

theorem unit_sample_bounded (x : PTm n) : Γ ⊢[PRAAx] bounded (unitSample x) one one :=
  .orE (checker_boolean x one one)
    (bound_congr (sel_zero Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _) zero_bounded)
    (bound_congr (sel_one Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _)
      ((checker_reflection x one one).iffMp Prf.hyp0))

theorem unit_samples_at (Q Z p : PTm n) (hp : Γ ⊢[PRAAx] lt p (succ Q)) :
    Γ ⊢[PRAAx] entry (unitSamples Q Z) p ≐ unitSample (entry Z p) := by
  simpa only [unitSamples, unitSampleBody, inst2, subst_unitSample, subst_entry,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using sequence_decode unitSampleBody hp

theorem unit_correction_bounded (Q Z : PTm n) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) :
    Γ ⊢[PRAAx] bounded (unitCorrection Q Z) Q one := by
  refine correction_bounded Q (unitSamples Q Z) hQ (.allI (.impI (.impI ?_)))
  have shifted : Syn.shift (unitSamples Q Z) = unitSamples (Syn.shift Q) (Syn.shift Z) := by
    simp only [Syn.shift, subst_unitSamples]
  rw [shifted]
  exact bound_congr (unit_samples_at _ _ _ Prf.hyp1).eqSymm (.eqRefl _) (.eqRefl _)
    (unit_sample_bounded _)

/-- The exact squared cap consumed by the changed-level margin theorem. -/
theorem unit_correction_cap (Q Z : PTm n) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (unitCorrection Q Z)) (normalize (ZT.ofNat (Q * Q)) one) := by
  have h : Γ ⊢[PRAAx] squaredTolerance Q one ≐ normalize (ZT.ofNat (Q * Q)) one := by
    unfold squaredTolerance
    ipra_congr (normalize (ZT.ofNat (var 0)) (var 1) : PTm 2)
      with [.eqRefl (Q * Q), one_mul one] using [subst_normalize, ZT.subst, ZT.ofNat]
  exact rationalLE_congr (.eqRefl _) h (unit_correction_bounded Q Z hQ)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianEulerCorrectionUnitSamples
