import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorAnchorFold
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorEvaluationName
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterIntegralAnchor
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterGrowingWeightName
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameEquivalence

/-! # Agreement of the original raw and Taylor evaluations at the integral report anchor -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedAnchorEvaluatorAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GeneratedExponentTables (block count subst_count)
open GaussianRationalHorner (qzero subst_qzero positive_product)
open GaussianRationalMetric (bounded distanceBounded qnegative qnegative_canonical qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalDistanceOrder
  (distance_congr distance_symmetric distance_radius_mono_den distance_triangle_same distance_through_diagonal)
open GaussianRationalSlackRemoval (slack_removal)
open GaussianNameEquivalence (crossEquivalent point_at)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRootSchedule (binaryLength binary_length_minimal)
open RetainedCharacterDyadicCycle (cycleSamplePrecision cyclePrecision)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open ComplexQuarticDyadicTail (dyadic)
open RawCharacterPrecision (cutoffClock)
open RawCharacterWeightPrecision (cofinalWeightSample)
open RetainedTaylorAnchorFold (fold scheduled_against_fold)
open NonprincipalExponentCoefficient (valueTable)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open QuarticTaylorBudgets (anchor_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem raw_cutoff_lower (q t v : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hv : Γ ⊢[PRAAx] le v t) :
    Γ ⊢[PRAAx] le (unit v) (q*dyadic t) := by
  have ht : Γ ⊢[PRAAx] le t (two*t) :=
    le_congr (.eqRefl _) (by ipra_ring) (le_add_right t t)
  exact le_trans (pw_le_pw_exp Common.one_le_two (le_trans hv ht))
    (le_congr (one_mul _ ) (.eqRefl _) (mul_le_mul_right (dyadic t) hq))

private theorem raw_root_clock_pays (q t v : PTm n) (hv : Γ ⊢[PRAAx] le v t) :
    Γ ⊢[PRAAx] le (phasePrecisionFloor (binaryLength (q*dyadic t)+v))
      (cycleSamplePrecision q (cutoffClock q t)) := by
  let M := q*dyadic t
  let l := q+two*t
  let u := cutoffClock q t
  have bound : Γ ⊢[PRAAx] le M (unit l) :=
    le_congr (.eqRefl _) (pw_add two q (two*t)).eqSymm
      (mul_le_mul_right (dyadic t) (le_trans (le_succ_self q) (RationalClosure.succ_le_two_pow q)))
  have hlen : Γ ⊢[PRAAx] le (binaryLength M) l := by
    refine .orE (lt_or_le l (binaryLength M)) ?_ Prf.hyp0
    exact .botE _ (.impE (binary_length_minimal M l Prf.hyp0) bound.wk)
  have h : Γ ⊢[PRAAx] le (binaryLength M+v) u :=
    le_congr (.eqRefl _) (by dsimp only [u,l,cutoffClock]; ipra_ring) (add_le_add₂ hlen hv)
  unfold phasePrecisionFloor cycleSamplePrecision cyclePrecision
  exact add_le_add_right (num 526) (le_trans h (le_add_left u _))

private theorem zero_bound (A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] bounded (qzero : PTm n) A D := by
  apply GaussianRationalMetric.bounded_of_cleared _ _ one _ _ (le_refl one) hD
    (GaussianRationalHorner.zero_represents one)
  exact le_congr ((congrMul (.eqRefl _) ComplexLogarithmRemainder.normSq_zero).eqTrans
    (by ipra_ring)).eqSymm (.eqRefl _) (zero_le _)

/-- Only the ordinary positive-modulus and retained-packet guards are needed
to form the original coefficient evaluator at its center. -/
private theorem taylor_source (q b J : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q)) :
    Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q b J qzero :=
  .andI hq (.andI hb (.andI GaussianRationalSyntheticDivision.qzero_canonical
    (zero_bound _ _ (Common.one_le_succ (num 127)))))

private theorem raw_source (q b J : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q)) :
    Γ ⊢[PRAAx] RawCharacterCauchyName.source q b (anchor J) one zero zero one zero := by
  have hunit : Γ ⊢[PRAAx] le one (two*anchor J) :=
    Common.one_le_mul _ _ Common.one_le_two (anchor_positive J)
  have hz : Γ ⊢[PRAAx] ComplexPhase.coefficient zero zero one ≐ qzero :=
    (GaussianRationalSyntheticDivision.qzero_add (qnegative qzero) (qnegative_canonical qzero)).eqSymm.eqTrans
      (GaussianCoefficientNormOrder.qsub_self qzero)
  exact .andI (Common.one_le_of_pos hq) (.andI hb (.andI (le_refl one)
    (.andI hunit (.andI (le_refl one) (bound_congr hz.eqSymm (.eqRefl _) (.eqRefl _)
      (zero_bound zero one (le_refl one)))))))

def taylorData (q b J : PTm n) : PTm n := RetainedTaylorEvaluationName.data q b J qzero
def rawData (q b J : PTm n) : PTm n := RawCharacterGrowingWeightName.data q b (anchor J) one zero zero one zero

ipra_subst taylorData [subst_qzero]
ipra_subst rawData [subst_anchor,one]

def comparisonCost : PTm n :=
  let R : PTm n := pw (num 3) (num 8)
  productBudget+(R+(R+productBudget))+R

private theorem same_stage (q b J v : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q)) :
    Γ ⊢[PRAAx] distanceBounded (ap2 RetainedTaylorEvaluationName.nameF v (taylorData q b J))
      (ap2 RawCharacterGrowingWeightName.nameF v (rawData q b J)) comparisonCost (unit v) := by
  let t := RawCharacterGrowingWeightName.stage v q zero
  let M := q*dyadic t
  let r := cycleSamplePrecision q (cutoffClock q t)
  let k := RetainedTaylorEvaluationName.clock v
  have hv : Γ ⊢[PRAAx] le v t := le_add_right _ _
  have hk : Γ ⊢[PRAAx] le (phasePrecisionFloor v) k := by
    dsimp only [phasePrecisionFloor,k,RetainedTaylorEvaluationName.clock]
    exact le_congr (.eqRefl _) (by ipra_ring) (le_add_right (v+num 526) (num 17))
  have hTail := scheduled_against_fold q b J k M r v hq hb hk
    (raw_cutoff_lower q t v (Common.one_le_of_pos hq) hv) (raw_root_clock_pays q t v hv)
  have het := (RetainedTaylorEvaluationName.sample_at (Γ := Γ) v q b J qzero).eqTrans
    (RetainedTaylorEvaluationName.scheduled_at q b J k qzero)
  have her := RawCharacterGrowingWeightName.sample_at (Γ := Γ) v q b (anchor J) one zero zero one zero
  have hraw := RawCharacterIntegralAnchor.cofinal_anchor_against_fold t q b (anchor J)
    (Common.one_le_of_pos hq) hb
  have price : Γ ⊢[PRAAx] le (unit v) (unit (t+t)) :=
    pw_le_pw_exp Common.one_le_two (le_trans hv (le_add_right t t))
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive v)
    (distance_congr het.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) hTail)
    (distance_congr (.eqRefl _) her.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_symmetric _ _ _ _ (unit_positive v)
        (distance_radius_mono_den (unit_positive v) price hraw)))

private theorem agreement_with_slack (q b J s t m : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q)) :
    Γ ⊢[PRAAx] GaussianRationalSlackRemoval.slack
      (qsub (ap2 RetainedTaylorEvaluationName.nameF s (taylorData q b J))
        (ap2 RawCharacterGrowingWeightName.nameF t (rawData q b J)))
      (unit s+unit t) (unit s*unit t) (comparisonCost+two) m := by
  let f := RetainedTaylorEvaluationName.nameF
  let g := RawCharacterGrowingWeightName.nameF
  let x := taylorData q b J
  let y := rawData q b J
  have cf : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN f x :=
    RetainedTaylorEvaluationName.name_pointCN q b J qzero (taylor_source q b J hq hb)
  have cg : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN g y :=
    RawCharacterGrowingWeightName.name_pointCN q b (anchor J) one zero zero one zero (raw_source q b J hq hb)
  exact distance_through_diagonal s t m comparisonCost
    (point_at f x s m cf) (same_stage q b J m hq hb) (point_at g y m t cg)

private theorem agreement_at (q b J s t : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q)) :
    Γ ⊢[PRAAx] distanceBounded (ap2 RetainedTaylorEvaluationName.nameF s (taylorData q b J))
      (ap2 RawCharacterGrowingWeightName.nameF t (rawData q b J)) (unit s+unit t) (unit s*unit t) := by
  apply slack_removal _ _ _ (comparisonCost+two) (positive_product _ _ (unit_positive s) (unit_positive t))
  refine .allI ?_
  have hqs : Γ.map Fm.shift ⊢[PRAAx] Syn.shift q ≐ succ (pred (Syn.shift q)) := by
    simpa only [Fm.shift,Syn.shift,Fm.subst_eq,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hq.shift
  have hbs : Γ.map Fm.shift ⊢[PRAAx] lt (Syn.shift b) (count (Syn.shift q)) := by
    simpa only [Fm.shift,Syn.shift,subst_lt,subst_count] using hb.shift
  simpa only [Syn.shift,subst_ap2,GaussianRationalMetric.subst_qsub,subst_unit,PTm.subst_add,PTm.subst_mul,
    subst_taylorData,subst_rawData,comparisonCost,productBudget,pw,subst_ap2,PTm.subst_num,
    two,one,ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ] using
    agreement_with_slack (Syn.shift q) (Syn.shift b) (Syn.shift J) (Syn.shift s) (Syn.shift t) (var 0) hqs hbs

/-- The original Taylor and raw evaluators give the same Gaussian name at
the report's integral center, with independent observations at every pair of precisions. -/
theorem cross_agreement (q b J : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q)) :
    Γ ⊢[PRAAx] crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterGrowingWeightName.nameF
      (taylorData q b J) (rawData q b J) := by
  refine .allI (.allI ?_)
  let sh (u : PTm n) := Syn.shift (Syn.shift u)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  have hqs : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using
      hq.shift.shift
  have hbs : Δ ⊢[PRAAx] lt (sh b) (count (sh q)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,subst_count] using hb.shift.shift
  simpa only [sh,Δ,Syn.shift,subst_taylorData,subst_rawData,comparisonCost,productBudget,pw,subst_ap2,PTm.subst_num,
    two,one,ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ] using
    agreement_at (sh q) (sh b) (sh J) (var 1) (var 0) hqs hbs

theorem agreement_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (((var 0) ≐ succ (pred (var 0))) ⟶ (lt (var 1) (count (var 0)) ⟶
      crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterGrowingWeightName.nameF
        (taylorData (var 0) (var 1) (var 2)) (rawData (var 0) (var 1) (var 2)))) :=
  closeUniv 3 (.impI (.impI (cross_agreement _ _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedAnchorEvaluatorAgreement
