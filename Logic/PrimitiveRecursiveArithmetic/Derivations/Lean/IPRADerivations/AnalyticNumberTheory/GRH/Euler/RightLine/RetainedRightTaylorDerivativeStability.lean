import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorRightDividedDifference

/-! Compare two actual Taylor derivative stages through one forward quotient at the fixed original query. -/

set_option autoImplicit false
set_option maxHeartbeats 525000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightTaylorDerivativeStability

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr distance_from_model_comparison distance_symmetric distance_triangle_same)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GeneratedExponentTables (count)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RetainedRightOrdinateDifference (inverseOrdinateStep inverse_ordinate_step_bound right_vertex_admitted)
open RetainedTaylorDegreeBudget (magnitude outerNumerator)
open RetainedTaylorEvaluationName (clock later_observation scheduled source)
open RetainedTaylorHornerRefinement (tableAt)
open RetainedTaylorRightDividedDifference (scheduled_refined_right_derivative_error)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The derivative of the literal scheduled coefficient buffer. -/
def derivative (q o J k z : PTm n) : PTm n :=
  GaussianRationalHornerDerivative.evaluate (tableAt q o J k (coefficientPrecisionFor q J k)) z

ipra_subst derivative [GaussianRationalHornerDerivative.subst_evaluate]

/-- Any two sufficiently late derivative stages can be compared at the
identical original query. The two normalized forward quotients use the
same refined mesh, so one observed value tolerance suffices on each side. -/
theorem scheduled_derivatives_distance (v q o J k l S H j m : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hm : Γ ⊢[PRAAx] le one m)
    (hj : Γ ⊢[PRAAx] lt j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (clock v) k) (hl : Γ ⊢[PRAAx] le (clock v) l) :
    let T := S*m
    let R := outerNumerator J
    let M := magnitude q J*R*R*R
    let z := centeredVertex J S H (two*S) j
    Γ ⊢[PRAAx] distanceBounded (derivative q o J k z) (derivative q o J l z)
      (num 4*T*T+(M+M)*unit v) (unit v*T) := by
  intro T R M z
  let i := j*m
  let a := centeredVertex J T H (two*T) i
  let b := centeredVertex J T H (two*T) (succ i)
  have hT : Γ ⊢[PRAAx] le one T := positive_product S m hS hm
  have hi : Γ ⊢[PRAAx] lt i (two*(T*H)) :=
    lt_congr (.eqRefl _) (by dsimp only [T]; ipra_ring) (Order.mul_lt_mul_right hm hj)
  have admissible (r : PTm n) (hr : Γ ⊢[PRAAx] le r (two*(T*H))) :
      Γ ⊢[PRAAx] source q o J (centeredVertex J T H (two*T) r) :=
    .andI hq (.andI ho (right_vertex_admitted J T H r hT hr hH))
  have hv := unit_positive (Γ := Γ) v
  have observations (x : PTm n) (h : Γ ⊢[PRAAx] source q o J x) :
      Γ ⊢[PRAAx] distanceBounded (scheduled q o J k x) (scheduled q o J l x) two (unit v) := by
    have left := later_observation v k q o J x h hk
    have right := distance_symmetric _ _ _ _ hv (later_observation v l q o J x h hl)
    exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ hv left right)
  have atA := observations a (admissible i (le_of_lt hi))
  have atB := observations b (admissible (succ i) hi)
  let Q (stage : PTm n) := qmul (inverseOrdinateStep T)
    (qsub (scheduled q o J stage b) (scheduled q o J stage a))
  have model : Γ ⊢[PRAAx] distanceBounded (Q k) (Q l) (num 4*T) (unit v) :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_mul_left_one hv (inverse_ordinate_step_bound T)
        (distance_difference_same _ _ _ _ _ _ _ hv atB atA))
  have first := scheduled_refined_right_derivative_error q o J k S H j m hq ho hS hm hj hH
  have last := scheduled_refined_right_derivative_error q o J l S H j m hq ho hS hm hj hH
  exact distance_from_model_comparison (num 4*T) (unit v) T M M hv hT
    (distance_symmetric (Q k) (derivative q o J k z) _ _ hT first) model
    (distance_symmetric (Q l) (derivative q o J l z) _ _ hT last)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightTaylorDerivativeStability
