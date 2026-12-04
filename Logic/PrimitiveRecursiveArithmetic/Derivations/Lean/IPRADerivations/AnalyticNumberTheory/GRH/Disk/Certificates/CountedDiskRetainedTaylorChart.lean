import IPRADerivations.Analysis.RationalArithmetic.Translations.GaussianRationalTranslation
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorUniformValueBound

/-! # The actual retained coefficient table on the counted disk chart -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskRetainedTaylorChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate canonical qzero qadd qmul)
open GaussianRationalMetric (bounded qnormSq)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation)
open GaussianRationalTranslation (translated translated_length translation_evaluation evaluate_congr)
open GaussianRationalTravelScaling (radius)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianEuclideanDistanceName (fraction)
open RetainedTaylorHornerRefinement (tableAt)
open QuarticTaylorBudgets (termCountFor termCountFor_positive coefficientPrecisionFor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The radius of the original Jensen circle. -/
def circleRadius : PTm n := radius (num 15) (num 8)

def chartPoint (c w : PTm n) : PTm n := qadd c (qmul circleRadius w)

def degree (q J k : PTm n) : PTm n := pred (termCountFor q J k)

def chartTable (q b J k c : PTm n) : PTm n :=
  let C := tableAt q b J k (coefficientPrecisionFor q J k)
  let N := degree q J k
  dilated (translated C N c) N circleRadius

theorem chart_length (q b J k c : PTm n) : Γ ⊢[PRAAx] length (chartTable q b J k c) ≐ succ (degree q J k) :=
  dilated_length _ _ _

/-- Evaluate the literal stored polynomial in the normalized disk by
applying the original Taylor evaluator at the affine chart point. -/
theorem chart_value (q b J k c w : PTm n) :
    Γ ⊢[PRAAx] evaluate (chartTable q b J k c) w ≐
      RetainedTaylorEvaluationName.scheduled q b J k (chartPoint c w) := by
  let C := tableAt q b J k (coefficientPrecisionFor q J k)
  let N := degree q J k
  have hLen : Γ ⊢[PRAAx] length C ≐ succ N :=
    (RetainedTaylorDegreeRefinement.table_length q b J k (coefficientPrecisionFor q J k)).eqTrans
      (Common.pos_of_one_le (termCountFor_positive q J k))
  exact (dilation_evaluation (translated C N c) N circleRadius w (translated_length C N c)).eqTrans
    (translation_evaluation C N c (qmul circleRadius w) hLen)

/-- The normalized center is exactly the scheduled observation at the
chosen physical center. -/
theorem chart_center (q b J k c : PTm n) (hc : Γ ⊢[PRAAx] canonical c) :
    Γ ⊢[PRAAx] evaluate (chartTable q b J k c) qzero ≐ RetainedTaylorEvaluationName.scheduled q b J k c := by
  have atCenter : Γ ⊢[PRAAx] chartPoint c qzero ≐ c :=
    (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl c)
      (GaussianRationalSyntheticDivision.qmul_zero_right circleRadius)).eqTrans
      (GaussianReciprocalHorner.qadd_zero_right c hc)
  exact (chart_value q b J k c qzero).eqTrans (evaluate_congr (.eqRefl _) atCenter)

/-- On a circle query inside the original evaluator domain, the
normalized coefficient table inherits its degree-independent cap. -/
theorem chart_cap (q b J k c w : PTm n)
    (h : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q b J (chartPoint c w)) :
    Γ ⊢[PRAAx] bounded (evaluate (chartTable q b J k c) w) (RetainedTaylorUniformValueBound.cap q J) one :=
  bound_congr (chart_value q b J k c w).eqSymm (.eqRefl _) (.eqRefl _)
    (RetainedTaylorUniformValueBound.scheduled_bound q b J k _ h)

/-- Every exact unit sample is admissible when the physical center
has the full circle radius of room in the original evaluator disk. -/
theorem chart_source_on_circle (q b J c w C : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (GeneratedExponentTables.count q))
    (hc : Γ ⊢[PRAAx] bounded c C (num 128))
    (hroom : Γ ⊢[PRAAx] le (C+num 240) (RetainedTaylorDegreeBudget.innerNumerator J))
    (hw : Γ ⊢[PRAAx] qnormSq w ≐ fraction one one) :
    Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q b J (chartPoint c w) := by
  have h128 : Γ ⊢[PRAAx] le one (num 128) := Common.one_le_succ (num 127)
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have r : Γ ⊢[PRAAx] bounded (circleRadius : PTm n) (num 240) (num 128) :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ h8 h128
      (le_of_eq_add (d := zero) (by ipra_ring))
      (GaussianDominantPairAlgebra.radius_bounded (num 15) (num 8) h8)
  have cr : Γ ⊢[PRAAx] bounded (qmul circleRadius w) (num 240) (num 128) :=
    bound_congr (.eqRefl _) (Common.mul_one_right _) (Common.mul_one_right _)
      (bounded_product _ _ _ _ _ _ h128 (le_refl one) r (GaussianRationalPowerAlgebra.unit_bounded w hw))
  have inside : Γ ⊢[PRAAx] bounded (chartPoint c w) (RetainedTaylorDegreeBudget.innerNumerator J) (num 128) :=
    GaussianCoefficientNameBounds.bounded_radius_mono_same h128 hroom
      (GaussianRationalPowerDifference.bounded_sum_same c (qmul circleRadius w) C (num 240) (num 128) h128 hc cr)
  exact .andI hq (.andI hb (.andI (GaussianRationalHorner.qadd_canonical _ _) inside))

/-- Transfer the original value cap to every point of the normalized
rational circle under the common center guard. -/
theorem uniform_chart_cap (q b J k c w C : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (GeneratedExponentTables.count q))
    (hc : Γ ⊢[PRAAx] bounded c C (num 128))
    (hroom : Γ ⊢[PRAAx] le (C+num 240) (RetainedTaylorDegreeBudget.innerNumerator J))
    (hw : Γ ⊢[PRAAx] qnormSq w ≐ fraction one one) :
    Γ ⊢[PRAAx] bounded (evaluate (chartTable q b J k c) w) (RetainedTaylorUniformValueBound.cap q J) one :=
  chart_cap q b J k c w (chart_source_on_circle q b J c w C hq hb hc hroom hw)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskRetainedTaylorChart
