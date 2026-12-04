import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelTaylorPrimeVertex
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.GeneratedVertexNormSamples

/-!
# Stage-independent bounds for the original retained Taylor values

Dilation by the report's outer radius makes every actual scheduled
coefficient bounded by the report magnitude. The inner query then has a
fixed contractive ratio, so its Horner value has a radius independent
of the degree, the precision, and the mesh denominator.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorUniformValueBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalMetric (bounded)
open GaussianRationalHorner (evaluate)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalTravelScaling (radius ratio)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation)
open RetainedTaylorDegreeBudget (innerNumerator outerNumerator magnitude)
open RetainedTaylorDegreeRefinement (table_length normalized_query recover_query)
open RetainedTaylorHornerRefinement (tableAt)
open RetainedTaylorOuterBudget (cycle_floor_le_coefficient_precision corrected_outer_cap_le_magnitude)
open QuarticTaylorBudgets (termCountFor termCountFor_positive coefficientPrecisionFor)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (values values_succ)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cap (q J : PTm n) : PTm n := magnitude q J*outerNumerator J

ipra_subst cap

/-- The actual polynomial at its scheduled degree and coefficient clock
has the uniform report bound on the whole inner disk. -/
theorem scheduled_bound (q b J k z : PTm n)
    (h : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q b J z) :
    Γ ⊢[PRAAx] bounded (RetainedTaylorEvaluationName.scheduled q b J k z) (cap q J) one := by
  let s := coefficientPrecisionFor q J k
  let C := tableAt q b J k s
  let N := pred (termCountFor q J k)
  let t := radius (outerNumerator J) (num 128)
  let w := ratio (outerNumerator J) (num 128) z
  let E := dilated C N t
  have hLen : Γ ⊢[PRAAx] length C ≐ succ N :=
    (table_length q b J k s).eqTrans (Common.pos_of_one_le (termCountFor_positive q J k))
  have hc := RetainedTaylorOuterBound.bounded_table q b J k s h.andE₁ h.andE₂.andE₁
    (cycle_floor_le_coefficient_precision q J k) (corrected_outer_cap_le_magnitude q J)
  have hw := normalized_query J z h.andE₂.andE₂.andE₂
  have hb : Γ ⊢[PRAAx] bounded (evaluate E w) (cap q J) one :=
    GaussianContractiveHornerTail.prefix_bound E w (magnitude q J) (innerNumerator J) (length E) hc hw (le_refl _)
  have back := (dilation_evaluation C N t w hLen).eqTrans
    (GaussianRationalTranslation.evaluate_congr (.eqRefl C) (recover_query J z h.andE₂.andE₂.andE₁))
  exact bound_congr back (.eqRefl _) (.eqRefl _) hb

/-- The regular name uses the very same scheduled table, so no extra
precision or radius allowance is needed for a name sample. -/
theorem name_bound (r q b J z : PTm n)
    (h : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q b J z) :
    Γ ⊢[PRAAx] bounded (ap2 RetainedTaylorEvaluationName.nameF r (RetainedTaylorEvaluationName.data q b J z))
      (cap q J) one :=
  bound_congr (RetainedTaylorEvaluationName.sample_at r q b J z).eqSymm (.eqRefl _) (.eqRefl _)
    (scheduled_bound q b J (RetainedTaylorEvaluationName.clock r) z h)

/-- The uniform bound reads directly at a live stored retained slot. -/
theorem stored_bound (q b J k z : PTm n)
    (h : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q b J z) :
    Γ ⊢[PRAAx] bounded (entry (values q J k z) (succ b)) (cap q J) one :=
  bound_congr (values_succ q J k z b h.andE₂.andE₁).eqSymm (.eqRefl _) (.eqRefl _)
    (scheduled_bound q b J k z h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorUniformValueBound
