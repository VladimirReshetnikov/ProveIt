import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightScheduledEulerQuotient

/-! The original returned Taylor split quotient approaches the original right-edge Euler sample. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightReturnedEulerQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (bounded_radius_mono_one unit unit_positive)
open GaussianExponentialReference (dyadic_rescale unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalWeightedApartness (lower_after_relative_error)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (block)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedRightNamedEulerDerivative (eulerVertex)
open RetainedRightOrdinateDifference (right_vertex_admitted)
open RetainedRightScheduledEulerQuotient (observationPrecision scheduled_quotient_euler_dyadic)
open RetainedRightDerivativeUniformStage (uniformStage subst_uniformStage value_clock_le_uniform_stage)
open RetainedTaylorEvaluationName (clock)
open RetainedRightTaylorDerivativeName (source)
open RetainedTaylorSplitQuotientError (logarithmicDerivative report_anchor_disk returnedBuffer sourceBuffer)
open RetainedTaylorUniformDerivativeBound (derivativeCap scheduled_quotient_error_uniform)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def splitCost (q J : PTm n) : PTm n :=
  RetainedTaylorSplitQuotientError.comparisonCost (num 32) (num 16) (derivativeCap q J)

ipra_subst splitCost [RetainedTaylorSplitQuotientError.subst_comparisonCost,
  RetainedTaylorUniformDerivativeBound.subst_derivativeCap,PTm.subst_num]

/-- Both the source-to-Euler and returned-to-source errors use an
explicit common stage floor independent of the right-edge vertex. -/
def comparisonStage (r q J : PTm n) : PTm n :=
  uniformStage (observationPrecision (succ r) q J) q J+
    (succ r+binaryLength (splitCost q J)+num 5)

ipra_subst comparisonStage [subst_uniformStage,
  RetainedRightScheduledEulerQuotient.subst_observationPrecision,GaussianRootSchedule.subst_binaryLength,
  PTm.subst_num]

/-- The comparison stage also meets the original root-fold readiness threshold. -/
theorem original_split_floor (r q J k : PTm n)
    (hk : Γ ⊢[PRAAx] le (comparisonStage r q J) (succ k)) :
    Γ ⊢[PRAAx] le (num 550) k := by
  let s := observationPrecision (succ r) q J
  let b := binaryLength (splitCost q J)
  have h6 : Γ ⊢[PRAAx] le (num 6) s :=
    le_trans (le_add_left _ (succ r)) (le_add_right _ _)
  have h3 : Γ ⊢[PRAAx] le (num 3) s :=
    le_trans (le_of_eq_add (d := num 3) (by ipra_ring)) h6
  have c3 : Γ ⊢[PRAAx] le (clock (num 3)) (uniformStage s q J) :=
    le_trans (add_le_add_right (num 543) h3) (value_clock_le_uniform_stage s q J)
  have h5 : Γ ⊢[PRAAx] le (num 5) (succ r+b+num 5) := le_add_left _ _
  exact Order.le_of_lt_succ (le_trans
    (le_congr (by unfold clock; ipra_ring) (.eqRefl _) (Common.add_le_add c3 h5)) hk)

/-- At every active original right vertex and a sufficiently late
successful split, the literal returned quotient agrees with the negative
original Euler observation within the requested dyadic tolerance. -/
theorem returned_quotient_euler_dyadic (r q o J k S H j : PTm n)
    (h : Γ ⊢[PRAAx] source q o J S H j)
    (hs : let T := entry (block q) o
      Γ ⊢[PRAAx] NonprincipalExponentTaylorSplit.status (sndT T) q (fstT T) J k ≐ one)
    (hk : Γ ⊢[PRAAx] le (comparisonStage r q J) (succ k)) :
    let s := observationPrecision (succ r) q J
    let z := centeredVertex J S H (two*S) j
    let C := returnedBuffer q o J k
    Γ ⊢[PRAAx] lower (evaluate C z) one (num 32) ⋏
      distanceBounded (logarithmicDerivative C z)
        (qnegative (ap2 RetainedPrimePowerEulerName.nameF s (eulerVertex q o S H j))) one (unit r) := by
  intro s z C
  let b := binaryLength (splitCost q J)
  let c := uniformStage s q J
  let p := succ k
  have hq := Common.pos_of_one_le h.andE₁.andE₁
  have ho := h.andE₁.andE₂
  have hz := (right_vertex_admitted J S H j h.andE₂.andE₁ (le_of_lt h.andE₂.andE₂.andE₁) h.andE₂.andE₂.andE₂).andE₂
  have hc : Γ ⊢[PRAAx] le c p := le_trans (le_add_right c (succ r+b+num 5)) hk
  have hCost : Γ ⊢[PRAAx] le (succ r+b+num 5) p :=
    le_trans (le_add_left (succ r+b+num 5) c) hk
  have h5 : Γ ⊢[PRAAx] le (num 5) p := le_trans (le_add_left _ (succ r+b)) hCost
  have hp := unit_positive (Γ := Γ) p
  have hr := unit_positive (Γ := Γ) (succ r)
  have h16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
  have h32 : Γ ⊢[PRAAx] le one (num 32) := Common.one_le_succ (num 31)
  have first := scheduled_quotient_euler_dyadic (succ r) q o J p S H j h hc
  have lowS : Γ ⊢[PRAAx] lower (evaluate (sourceBuffer q o J k) z) one (num 16) := first.andE₁
  have val := RetainedTaylorSplitValueError.scheduled_error q o J k z hq ho hs
    (bounded_radius_mono_one (le_succ_self _) (report_anchor_disk J z hz))
  have payValue : Γ ⊢[PRAAx] le (one*num 32) (one*unit p) :=
    le_congr (one_mul _).eqSymm (one_mul _).eqSymm
      (le_congr (pw_numeral 2 5) (.eqRefl _) (unit_monotone h5))
  have value32 := distance_radius_mono _ _ _ _ one (num 32) hp h32 payValue val
  have lowC : Γ ⊢[PRAAx] lower (evaluate C z) one (num 32) := by
    have lower := lower_after_relative_error _ _ one (num 16) one h16 (le_refl one) lowS
      (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (by ipra_ring) value32)
    exact lower_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) lower
  have near := scheduled_quotient_error_uniform q o J k z (num 32) (num 16) hq ho hs hz h32 h16 lowC lowS
  have bCap := (binary_length_correct (Γ := Γ) (splitCost q J)).andE₁
  have later : Γ ⊢[PRAAx] le (succ r+b) p := le_trans (le_add_right _ (num 5)) hCost
  have joined := distance_triangle_same _ _ _ _ _ _ hr
    (dyadic_rescale bCap later near) first.andE₂
  have twice : Γ ⊢[PRAAx] unit (succ r) ≐ unit r*two := pw_succ two r
  exact .andI lowC (distance_radius_mono _ _ _ _ one (unit r) hr (unit_positive r)
    (le_of_eq_add (d := zero) (by
      exact (congrMul (.eqRefl _) twice).eqTrans
        (by ipra_ring : Γ ⊢[PRAAx] one*(unit r*two) ≐ (one+one)*unit r+zero))) joined)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightReturnedEulerQuotient
