import IPRADerivations.Analysis.RationalArithmetic.Translations.GaussianRationalTranslation
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedTaylorUniformValueBound

/-! # The actual retained coefficient table on the counted disk chart -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskRetainedTaylorChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate canonical qzero qadd qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation)
open GaussianRationalTranslation (translated translated_length translation_evaluation evaluate_congr)
open GaussianRationalTravelScaling (radius)
open GaussianRationalReciprocal (bound_congr)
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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskRetainedTaylorChart
