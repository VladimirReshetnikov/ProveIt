import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightStridedPrefixDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorRightDividedDifference

/-! Compare actual refined raw observations with the scheduled derivative at the original query. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightRawTaylorDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFastValueCut (distance_difference_same)
open GaussianNameEquivalence (cross_to_diagonal diagonal_at)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianReconstructionRoots (distance_triangle)
open GeneratedExponentTables (count)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RetainedFullReportEvaluatorAgreement (comparisonCost cross_agreement_at_vertex rawData same_precision source)
open RetainedLocalEvaluatorAgreement (taylorData)
open RetainedRightOrdinateDifference (inverseOrdinateStep inverse_ordinate_step_bound right_vertex_admitted)
open RetainedRightStridedPrefixDifference (rawVertex right_vertex_source)
open RetainedTaylorDegreeBudget (magnitude outerNumerator)
open RetainedTaylorEvaluationName (clock data later_observation nameF sample sample_at scheduled)
open RetainedTaylorHornerRefinement (tableAt)
open RetainedTaylorRightDividedDifference (scheduled_refined_right_derivative_error)
open RetainedWideVertexAgreement (query_eq_vertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem vertex_at_taylor_clock (u q o J S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] distanceBounded (rawVertex u q o S H j)
      (sample u q o J (centeredVertex J S H (two*S) j)) (comparisonCost q J H) (unit u) := by
  let z := centeredVertex J S H (two*S) j
  have eq := query_eq_vertex J S H (two*S) j hS
  have query := (right_vertex_admitted J S H j hS hj hH).andE₂
  have packet : Γ ⊢[PRAAx] source q o J (two*S) S j (S*H) S H :=
    .andI (right_vertex_source q o S H j hq ho hS hj)
      (bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) query)
  have dataEq : Γ ⊢[PRAAx] taylorData q o J (two*S) S j (S*H) S ≐ data q o J z :=
    congrPairT (.eqRefl _) (congrPairT (.eqRefl _) eq)
  have read := (congrAp2 nameF (.eqRefl u) dataEq).eqTrans (sample_at u q o J z)
  exact distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _)
    (same_precision q o J (two*S) S j (S*H) S H u packet)

/-- The normalized difference of two adjacent samples on the refined raw
mesh approaches the scheduled derivative at the fixed original vertex.
The bound includes both the value sampling error and the mesh error. -/
theorem raw_refined_against_scheduled_derivative (u q o J S H j m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hm : Γ ⊢[PRAAx] le one m)
    (hj : Γ ⊢[PRAAx] lt j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let T := S*m
    let i := j*m
    let k := clock u
    let C := tableAt q o J k (coefficientPrecisionFor q J k)
    let R := outerNumerator J
    Γ ⊢[PRAAx] distanceBounded
      (qmul (inverseOrdinateStep T) (qsub (rawVertex u q o T H (succ i)) (rawVertex u q o T H i)))
      (GaussianRationalHornerDerivative.evaluate C (centeredVertex J S H (two*S) j))
      ((two*T*comparisonCost q J H)*T+(magnitude q J*R*R*R)*unit u) (unit u*T) := by
  intro T i k C R
  have hT : Γ ⊢[PRAAx] le one T := positive_product S m hS hm
  have hi : Γ ⊢[PRAAx] lt i (two*(T*H)) :=
    lt_congr (.eqRefl _) (by dsimp only [T]; ipra_ring) (Order.mul_lt_mul_right hm hj)
  have hu := unit_positive (Γ := Γ) u
  have high := vertex_at_taylor_clock u q o J T H (succ i) hq ho hT hi hH
  have low := vertex_at_taylor_clock u q o J T H i hq ho hT (le_of_lt hi) hH
  have near := distance_mul_left_one hu (inverse_ordinate_step_bound T)
    (distance_difference_same _ _ _ _ _ _ _ hu high low)
  have read := distance_congr (.eqRefl _) (.eqRefl _)
    (by ipra_ring : Γ ⊢[PRAAx] T*(comparisonCost q J H+comparisonCost q J H) ≐ two*T*comparisonCost q J H)
    (.eqRefl _) near
  have derivative := scheduled_refined_right_derivative_error q o J k S H j m
    (Common.pos_of_one_le hq) ho hS hm hj hH
  exact distance_triangle _ _ _ _ _ _ _ hu hT read derivative

/-- The literal scheduled value at a later stage is within three
dyadic units of the original raw observation at the same right vertex. -/
theorem scheduled_value_against_raw_vertex (s q o J k S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (clock s) k) :
    let z := centeredVertex J S H (two*S) j
    Γ ⊢[PRAAx] distanceBounded (scheduled q o J k z) (rawVertex s q o S H j) (num 3) (unit s) := by
  intro z
  let i := two*S
  let x := data q o J z
  let y := rawData q o i S j (S*H) S H
  have left : Γ ⊢[PRAAx] le S (num 32*i) :=
    le_of_eq_add (d := num 63*S) (by dsimp only [i]; ipra_ring)
  have right : Γ ⊢[PRAAx] le i (num 4*S) :=
    le_of_eq_add (d := two*S) (by dsimp only [i]; ipra_ring)
  have named := cross_agreement_at_vertex q o J S H i j hq ho hS left right hj hH
  have near := diagonal_at nameF RawCharacterStridedName.nameF x y s
    (cross_to_diagonal nameF RawCharacterStridedName.nameF x y named)
  have read := distance_congr (sample_at s q o J z) (.eqRefl _) (.eqRefl _) (.eqRefl _) near
  have stage := later_observation s k q o J z
    (.andI (Common.pos_of_one_le hq) (.andI ho (right_vertex_admitted J S H j hS hj hH))) hk
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive s) stage read)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightRawTaylorDerivative
