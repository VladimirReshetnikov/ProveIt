import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorSplitDerivativeError
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalQuotientPerturbation
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.GaussianDescentClockArithmetic

/-!
# Logarithmic derivatives of the actual retained Taylor split

On the original report disk, the value and derivative comparisons
use the same dyadic precision. Positive lower bounds for the two
actual evaluations give a conditional comparison of the two literal
logarithmic derivatives.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorSplitQuotientError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalQuotientPerturbation (quotient subst_quotient quotient_distance)
open GaussianRationalVariableHornerBudget (variation denominator denominator_positive)
open GaussianDescentClockArithmetic (ceiling ceiling_lower)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono bounded_radius_mono_one)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GeneratedExponentTables (block count subst_block)
open QuarticTaylorCoefficientProgram (anchor)
open QuadraticTaylorSplit (horizon splitStage subst_horizon subst_splitStage)
open RetainedTaylorDegreeBudget (innerNumerator)
open NonprincipalExponentTaylorSplit (source subst_source)
open GaussianTaylorSplitCore (returnedPolynomial subst_returnedPolynomial)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def logarithmicDerivative (C z : PTm n) : PTm n :=
  quotient (GaussianRationalHornerDerivative.evaluate C z) (GaussianRationalHorner.evaluate C z)

ipra_subst logarithmicDerivative
  [GaussianRationalHornerDerivative.subst_evaluate, GaussianRationalHorner.subst_evaluate]

def sourceBuffer (q b J k : PTm n) : PTm n :=
  let T := entry (block q) b
  source (sndT T) q (fstT T) J (succ k)

def returnedBuffer (q b J k : PTm n) : PTm n :=
  returnedPolynomial (sourceBuffer q b J k) (horizon q J (succ k)) (splitStage q J k)

ipra_subst sourceBuffer
ipra_subst returnedBuffer

/-- An integer numerator for the quotient error from two reciprocal
bounds and a source derivative bound. -/
def comparisonCost (B D M : PTm n) : PTm n := B+M*B*D

ipra_subst comparisonCost

/-- The finite original derivative has a directly computed integer cap
on a disk. A uniform cap can be substituted in the comparison. -/
def derivativeCap (C R : PTm n) : PTm n := ceiling (variation C R (length C)) (denominator C)

ipra_subst derivativeCap

theorem derivative_bounded (C R z : PTm n) (hz : Γ ⊢[PRAAx] bounded z R one) :
    Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate C z) (derivativeCap C R) one := by
  have hD := denominator_positive (Γ := Γ) C
  exact bounded_radius_mono _ _ _ _ _ hD (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (mul_comm _ _) (ceiling_lower _ _ hD))
    (GaussianRationalHornerDerivative.prefix_bounded C R z (length C) hz (le_refl _))

theorem report_anchor_disk (J z : PTm n) (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128)) :
    Γ ⊢[PRAAx] bounded z (anchor J) one := by
  have cap : Γ ⊢[PRAAx] le (innerNumerator J*one) (anchor J*num 128) :=
    le_congr (Common.mul_one_right _).eqSymm ((congrMul (pw_numeral 2 7) (.eqRefl _)).eqTrans (mul_comm _ _))
      (Common.monus_le_self (RetainedTaylorDegreeBudget.blockSize J) two)
  exact bounded_radius_mono _ _ _ _ _ (Common.one_le_succ (num 127)) (le_refl one) cap hz

/-- The returned split's actual logarithmic derivative is close to the
source buffer's actual logarithmic derivative wherever both values
have the stated positive lower bounds. -/
theorem scheduled_quotient_error (q b J k z B D M : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : let T := entry (block q) b
      Γ ⊢[PRAAx] NonprincipalExponentTaylorSplit.status (sndT T) q (fstT T) J k ≐ one)
    (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128))
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hP : Γ ⊢[PRAAx] lower (GaussianRationalHorner.evaluate (returnedBuffer q b J k) z) one B)
    (hS : Γ ⊢[PRAAx] lower (GaussianRationalHorner.evaluate (sourceBuffer q b J k) z) one D)
    (hM : Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate (sourceBuffer q b J k) z) M one) :
    Γ ⊢[PRAAx] distanceBounded (logarithmicDerivative (returnedBuffer q b J k) z)
      (logarithmicDerivative (sourceBuffer q b J k) z) (comparisonCost B D M) (unit (succ k)) := by
  have hK := unit_positive (Γ := Γ) (succ k)
  have val := RetainedTaylorSplitValueError.scheduled_error q b J k z hq hb hs
    (bounded_radius_mono_one (le_succ_self _) (report_anchor_disk J z hz))
  have der := RetainedTaylorSplitDerivativeError.scheduled_derivative_error q b J k z hq hb hs hz
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold comparisonCost; ipra_ring) (.eqRefl _)
    (quotient_distance _ _ _ _ one one B D M (unit (succ k)) hB hD hK hP hS hM
      (distance_symmetric _ _ _ _ hK der) (distance_symmetric _ _ _ _ hK val))

/-- Use the radius and the actual source coefficients to supply the cap
when a stage-independent derivative bound is unavailable. -/
theorem scheduled_quotient_error_computed (q b J k z B D : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : let T := entry (block q) b
      Γ ⊢[PRAAx] NonprincipalExponentTaylorSplit.status (sndT T) q (fstT T) J k ≐ one)
    (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128))
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hP : Γ ⊢[PRAAx] lower (GaussianRationalHorner.evaluate (returnedBuffer q b J k) z) one B)
    (hS : Γ ⊢[PRAAx] lower (GaussianRationalHorner.evaluate (sourceBuffer q b J k) z) one D) :
    Γ ⊢[PRAAx] distanceBounded (logarithmicDerivative (returnedBuffer q b J k) z)
      (logarithmicDerivative (sourceBuffer q b J k) z)
      (comparisonCost B D (derivativeCap (sourceBuffer q b J k) (anchor J))) (unit (succ k)) :=
  scheduled_quotient_error q b J k z B D _ hq hb hs hz hB hD hP hS
    (derivative_bounded _ _ _ (report_anchor_disk J z hz))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorSplitQuotientError
