import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorSplitQuotientError
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorOuterBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorOuterBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorDegreeRefinement
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalHornerDerivativeDilation
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalContractiveHorner

/-! The original retained Taylor schedule has a derivative bound uniform
in the degree, coefficient precision, and split stage. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorUniformDerivativeBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalTravelScaling (inverse_unit)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalHornerDerivative (evaluate)
open GaussianCoefficientNameBounds (unit)
open GeneratedExponentTables (block count)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RetainedTaylorDegreeBudget (innerNumerator outerNumerator magnitude radius_numerators blockSize)
open RetainedTaylorHornerRefinement (tableAt)
open RetainedTaylorSplitQuotientError
  (sourceBuffer returnedBuffer logarithmicDerivative comparisonCost scheduled_quotient_error)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The derivative cap uses the same fixed outer coefficient bound as the
Taylor cutoff and two factors of the inverse gap to the outer disk. -/
def derivativeCap (q J : PTm n) : PTm n := magnitude q J*outerNumerator J*outerNumerator J

ipra_subst derivativeCap
  [RetainedTaylorDegreeBudget.subst_magnitude,RetainedTaylorDegreeBudget.subst_outerNumerator]

private theorem one_le_base : Γ ⊢[PRAAx] le one (num 128 : PTm n) :=
  Common.one_le_succ (num 127)

theorem base_le_outer (J : PTm n) : Γ ⊢[PRAAx] le (num 128) (outerNumerator J) := by
  let V : PTm n := num 128
  have a : Γ ⊢[PRAAx] le two (anchor J) :=
    le_congr (Common.mul_one_right two) (.eqRefl _)
      (le_mul_mono (le_congr (Common.pw_one two) (.eqRefl _)
        (pw_le_pw_exp Common.one_le_two (Common.one_le_succ (num 9))))
        (GaussianFactorBudget.power_positive _ _ (le_trans
          (Common.one_le_succ (num 11)) (le_add_left (num 12) J))))
  have tail : Γ ⊢[PRAAx] le (V*two) (blockSize J) :=
    le_congr (congrMul (pw_numeral 2 7) (.eqRefl _)) (.eqRefl _)
      (mul_le_mul_left (pw two (num 7)) a)
  have inc : Γ ⊢[PRAAx] le (succ V) (V*two) :=
    le_congr (show Γ ⊢[PRAAx] V+one ≐ succ V by ipra_ring)
      (show Γ ⊢[PRAAx] V+V ≐ V*two by ipra_ring)
      (add_le_add_left V (show Γ ⊢[PRAAx] le one V from one_le_base))
  have ltV := lt_of_lt_of_le (Order.lt_succ_of_le (le_refl V)) (le_trans inc tail)
  exact Order.le_of_lt_succ (lt_congr (.eqRefl _) (radius_numerators J).andE₂.andE₂ ltV)

/-- The actual scheduled buffer at any stage obeys the same derivative
bound throughout the original inner report disk. -/
theorem scheduled_derivative_bounded (q b J k z : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128)) :
    Γ ⊢[PRAAx] bounded (evaluate (tableAt q b J k (coefficientPrecisionFor q J k)) z)
      (derivativeCap q J) one := by
  let P := innerNumerator J
  let A := outerNumerator J
  let B : PTm n := num 128
  let C := tableAt q b J k (coefficientPrecisionFor q J k)
  let N := QuadraticTaylorSplit.horizon q J k
  let M := magnitude q J
  let T := entry (block q) b
  have hC : Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.SequenceComposition.length C ≐ succ N :=
    NonprincipalExponentTaylorSplit.source_length (sndT T) q (fstT T) J k
  have hA : Γ ⊢[PRAAx] le one A := (radius_numerators J).andE₁
  have hE := RetainedTaylorOuterBound.bounded_table q b J k (coefficientPrecisionFor q J k) hq hb
    (RetainedTaylorOuterBudget.cycle_floor_le_coefficient_precision q J k)
    (RetainedTaylorOuterBudget.corrected_outer_cap_le_magnitude q J)
  have hD := GaussianRationalContractiveHorner.derivative_bounded _ _ P M (RetainedTaylorDegreeRefinement.normalized_query J z hz) hE
  have hmul := bounded_product_one (inverse_unit A B one_le_base (base_le_outer J)) hD
  exact bound_congr (GaussianRationalHornerDerivativeDilation.derivative_unscaled C N A B z hC hA one_le_base)
    (one_mul _) (.eqRefl _) hmul

theorem split_source_derivative_bounded (q b J k z : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128)) :
    Γ ⊢[PRAAx] bounded (evaluate (sourceBuffer q b J k) z) (derivativeCap q J) one :=
  scheduled_derivative_bounded q b J (succ k) z hq hb hz

/-- Original and returned logarithmic derivatives are within a fixed
numerator over the literal split precision at vertices with the stated
positive value lower bounds. -/
theorem scheduled_quotient_error_uniform (q b J k z B D : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : let T := entry (block q) b
      Γ ⊢[PRAAx] NonprincipalExponentTaylorSplit.status (sndT T) q (fstT T) J k ≐ one)
    (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128))
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hP : Γ ⊢[PRAAx] lower (GaussianRationalHorner.evaluate (returnedBuffer q b J k) z) one B)
    (hS : Γ ⊢[PRAAx] lower (GaussianRationalHorner.evaluate (sourceBuffer q b J k) z) one D) :
    Γ ⊢[PRAAx] distanceBounded (logarithmicDerivative (returnedBuffer q b J k) z)
      (logarithmicDerivative (sourceBuffer q b J k) z)
      (comparisonCost B D (derivativeCap q J)) (unit (succ k)) :=
  scheduled_quotient_error q b J k z B D _ hq hb hs hz hB hD hP hS
    (split_source_derivative_bounded q b J k z hq hb hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorUniformDerivativeBound
