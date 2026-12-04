import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightRealForwardStep
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightTaylorDerivativeCofinality

/-! A fixed real step gives stage stability independently of the contour mesh denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightDerivativeUniformStage

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelPrimeFactor (sampleCost)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr distance_from_model_comparison
  distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (canonical positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalTravelScaling (inverse inverse_radius radius)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GeneratedExponentTables (count)
open RawCharacterPrunedSampling (stridedComparisonCost)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedFullReportEvaluatorAgreement (comparisonCost)
open RetainedRightOrdinateDifference (right_vertex_admitted)
open RetainedRightRealForwardStep (real_forward_step)
open RetainedRightScheduledEulerCofinality (reserve)
open RetainedRightStridedSchedule (stage)
open RetainedRightTaylorDerivativeCofinality (derivativeClock)
open RetainedRightTaylorDerivativeStability (derivative)
open RetainedTaylorDegreeBudget (magnitude outerNumerator)
open RetainedTaylorEvaluationName (clock later_observation scheduled source)
open RetainedTaylorRightDividedDifference (scheduled_derivative_error_at_step)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def derivativeBound (q J : PTm n) : PTm n :=
  let R := outerNumerator J
  magnitude q J*R*R*R

def stepPrecision (r q J : PTm n) : PTm n :=
  succ r+binaryLength (derivativeBound q J+derivativeBound q J)

private def valuePrecision (r q J : PTm n) : PTm n := stepPrecision r q J+succ r+num 2

/-- A mesh-independent lower bound for either original Taylor stage. -/
def uniformStage (r q J : PTm n) : PTm n := clock (valuePrecision r q J)

ipra_subst derivativeBound [RetainedTaylorDegreeBudget.subst_magnitude,RetainedTaylorDegreeBudget.subst_outerNumerator]
ipra_subst stepPrecision [GaussianRootSchedule.subst_binaryLength,PTm.subst_succ]
ipra_subst valuePrecision [PTm.subst_succ,PTm.subst_num]
ipra_subst uniformStage [RetainedTaylorEvaluationName.subst_clock]

theorem value_clock_le_uniform_stage (r q J : PTm n) :
    Γ ⊢[PRAAx] le (clock r) (uniformStage r q J) := by
  have hr : Γ ⊢[PRAAx] le r (valuePrecision r q J) :=
    le_trans (le_succ_self r) (le_trans (le_add_left _ (stepPrecision r q J)) (le_add_right _ _))
  exact add_le_add_right (num 543) hr

/-- The original canonical derivative observation already pays the new stage floor. -/
theorem uniform_stage_le_derivative_clock (s q J S H : PTm n) :
    Γ ⊢[PRAAx] le (uniformStage s q J) (derivativeClock s q J S H) := by
  let L := reserve s q J S H
  let M := derivativeBound q J
  let G := binaryLength q+(binaryLength H+binaryLength S)
  let C := binaryLength (comparisonCost q J H+stridedComparisonCost q H (num 16))+
    (binaryLength M+binaryLength sampleCost)
  have base : Γ ⊢[PRAAx] le (s+num 32) L := le_add_right _ (G+C)
  have h32 := le_trans (le_add_left (num 32) s) base
  have oneL := le_trans (Common.one_le_succ (num 31)) h32
  have hs : Γ ⊢[PRAAx] le (succ s) L :=
    le_trans (le_congr (succ_eq_add_one s).eqSymm (.eqRefl _)
      (add_le_add_left s (Common.one_le_succ (num 31)))) base
  have cost : Γ ⊢[PRAAx] le C L :=
    le_trans (le_add_left C G) (le_add_left (G+C) (s+num 32))
  have hm : Γ ⊢[PRAAx] le (binaryLength M) L :=
    le_trans (le_add_right _ (binaryLength sampleCost)) (le_trans (le_add_left _ _) cost)
  have sum : Γ ⊢[PRAAx] le (M+M) (unit (succ (binaryLength M))) := by
    have h := (binary_length_correct (Γ := Γ) M).andE₁
    exact le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx]
      pw two (binaryLength M)+pw two (binaryLength M) ≐ pw two (binaryLength M)*two).eqTrans
      (pw_succ two _).eqSymm) (Common.add_le_add h h)
  have size : Γ ⊢[PRAAx] le (binaryLength (M+M)) (succ (binaryLength M)) :=
    .orE (lt_or_le _ _) (.botE _ (.impE (binary_length_minimal (M+M) _ Prf.hyp0) sum.wk)) Prf.hyp0
  have bits : Γ ⊢[PRAAx] le (binaryLength (M+M)) (L+L) :=
    le_trans size (le_congr (succ_eq_add_one _).eqSymm (.eqRefl _) (Common.add_le_add hm oneL))
  have twoL : Γ ⊢[PRAAx] le (num 2) (two*L) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left two oneL)
  have fit : Γ ⊢[PRAAx] le (valuePrecision s q J) (stage L) :=
    le_trans (Common.add_le_add (Common.add_le_add (Common.add_le_add hs bits) hs) twoL)
      (le_of_eq_add (d := two*L) (by dsimp only [stage]; ipra_ring))
  exact add_le_add_right (num 543) fit

theorem scheduled_derivatives_at_real_step (r q o J k l z w : PTm n)
    (hz : Γ ⊢[PRAAx] source q o J z) (hw : Γ ⊢[PRAAx] source q o J w)
    (hstep : Γ ⊢[PRAAx] qsub w z ≐ radius one (unit (stepPrecision r q J)))
    (hk : Γ ⊢[PRAAx] le (uniformStage r q J) k) (hl : Γ ⊢[PRAAx] le (uniformStage r q J) l) :
    Γ ⊢[PRAAx] distanceBounded (derivative q o J k z) (derivative q o J l z) one (unit r) := by
  let M := derivativeBound q J
  let v := valuePrecision r q J
  let a := stepPrecision r q J
  let D := unit a
  let t := radius one D
  let u := inverse one D
  have hD := unit_positive (Γ := Γ) a
  have hv := unit_positive (Γ := Γ) v
  have obs (x : PTm n) (hx : Γ ⊢[PRAAx] source q o J x) : Γ ⊢[PRAAx]
      distanceBounded (scheduled q o J k x) (scheduled q o J l x) two (unit v) := by
    have left := later_observation v k q o J x hx hk
    have right := distance_symmetric _ _ _ _ hv (later_observation v l q o J x hx hl)
    exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ hv left right)
  let Q (s : PTm n) := qmul u (qsub (scheduled q o J s w) (scheduled q o J s z))
  have model : Γ ⊢[PRAAx] distanceBounded (Q k) (Q l) (num 4*D) (unit v) :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_mul_left_one hv (radius_bounded D one (le_refl one))
        (distance_difference_same _ _ _ _ _ _ _ hv (obs w hw) (obs z hz)))
  have near (s : PTm n) : Γ ⊢[PRAAx] distanceBounded (derivative q o J s z) (Q s) M D :=
    distance_symmetric _ _ _ _ hD
      (scheduled_derivative_error_at_step q o J s z w t u D hz.andE₁ hz.andE₂.andE₁ hD
        hz.andE₂.andE₂ hw.andE₂.andE₂ hstep (radius_bounded one D hD) (inverse_radius one D (le_refl one) hD))
  have total := distance_from_model_comparison (num 4*D) (unit v) D M M hv hD (near k) model (near l)
  have hM := (binary_length_correct (Γ := Γ) (M+M)).andE₁
  have order : Γ ⊢[PRAAx] unit (binaryLength (M+M))*unit (succ r) ≐ D :=
    (mul_comm _ _).eqTrans (pw_add two (succ r) (binaryLength (M+M))).eqSymm
  have errorPaid : Γ ⊢[PRAAx] le ((M+M)*unit (succ r)) D :=
    le_congr (.eqRefl _) order (mul_le_mul_right (unit (succ r)) hM)
  have modelEq : Γ ⊢[PRAAx] unit v ≐ num 4*D*unit (succ r) :=
    ((pw_add two (a+succ r) (num 2)).eqTrans
      (congrMul (pw_add two a (succ r)) (pw_numeral 2 2))).eqTrans (by dsimp only [D,unit]; ipra_ring)
  let A := num 4*D*D+(M+M)*unit v
  let denominator := unit v*D
  have paidTwice : Γ ⊢[PRAAx] le (A*unit (succ r)) (two*denominator) :=
    le_congr (by dsimp only [A]; ipra_ring) (by dsimp only [denominator]; ipra_ring)
      (Common.add_le_add (mul_le_mul_right D (le_congr modelEq (.eqRefl _) (le_refl (unit v))))
        (mul_le_mul_right (unit v) errorPaid))
  have paid : Γ ⊢[PRAAx] le (A*unit r) denominator :=
    Common.mul_cancel_le Common.one_le_two
      (le_congr ((congrMul (.eqRefl A) (pw_succ two r)).eqTrans (by dsimp only [unit]; ipra_ring)) (.eqRefl _) paidTwice)
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hv hD) (unit_positive r)
    (le_congr (.eqRefl _) (one_mul _).eqSymm paid) total

/-- At every original right vertex, either derivative can be sampled
at a stage given solely by the requested error and coefficient budget. -/
theorem scheduled_derivatives_at_uniform_stage (r q o J k l S H j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (uniformStage r q J) k) (hl : Γ ⊢[PRAAx] le (uniformStage r q J) l) :
    let z := centeredVertex J S H (two*S) j
    Γ ⊢[PRAAx] distanceBounded (derivative q o J k z) (derivative q o J l z) one (unit r) := by
  intro z
  let D := unit (stepPrecision r q J)
  let T := S*D
  let w := centeredVertex J T H (two*T+S) (j*D)
  have step := real_forward_step J S H j D hS (unit_positive _) hj hH
  exact scheduled_derivatives_at_real_step r q o J k l z w
    (.andI hq (.andI ho (right_vertex_admitted J S H j hS hj hH)))
    (.andI hq (.andI ho step.andE₁)) step.andE₂ hk hl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightDerivativeUniformStage
