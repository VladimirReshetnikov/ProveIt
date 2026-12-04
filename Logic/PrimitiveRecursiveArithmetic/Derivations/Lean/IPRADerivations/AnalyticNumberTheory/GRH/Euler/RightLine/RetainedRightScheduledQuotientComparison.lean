import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightRawApartness
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightRawTaylorDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightTaylorDerivativeName
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedRightDerivativeUniformStage
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalQuotientPerturbation
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalWeightedApartness

/-! Compare the actual scheduled quotient with the quotient of the original canonical observations. -/

set_option autoImplicit false
set_option maxHeartbeats 605000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightScheduledQuotientComparison

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalQuotientPerturbation (quotient quotient_distance)
open GaussianRationalWeightedApartness (lower_after_relative_error)
open GeneratedExponentTables (count)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedRightDerivativeUniformStage (scheduled_derivatives_at_uniform_stage uniformStage
  uniform_stage_le_derivative_clock value_clock_le_uniform_stage)
open RetainedRightOrdinateDifference (right_vertex_admitted)
open RetainedRightRawApartness (raw_lower)
open RetainedRightRawTaylorDerivative (scheduled_value_against_raw_vertex)
open RetainedRightStridedPrefixDifference (rawVertex)
open RetainedRightTaylorDerivativeCofinality (derivativeClock)
open RetainedRightTaylorDerivativeName (sample)
open RetainedRightTaylorDerivativeStability (derivative)
open RetainedTaylorEvaluationName (scheduled)
open RetainedTaylorUniformDerivativeBound (derivativeCap scheduled_derivative_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A sufficiently late scheduled denominator inherits a positive
margin from the original raw observation. At the same stage, the
literal scheduled quotient has a paid error from the canonical ratio. -/
theorem scheduled_quotient_against_observations (s q o J k S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] lt j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hs : Γ ⊢[PRAAx] le (num 6) s)
    (hk : Γ ⊢[PRAAx] le (uniformStage s q J) k) :
    let z := centeredVertex J S H (two*S) j
    let value := scheduled q o J k z
    Γ ⊢[PRAAx] lower value one (num 16) ⋏
      distanceBounded (quotient (derivative q o J k z) value)
        (quotient (sample s q o J S H j) (rawVertex s q o S H j))
        (num 16+derivativeCap q J*num 384) (unit s) := by
  intro z value
  let a := rawVertex s q o S H j
  have sat := le_of_lt hj
  have h5 : Γ ⊢[PRAAx] le (num 5) s := le_trans (le_succ_self (num 5)) hs
  have aLower := raw_lower s q o S H j hq ho hS sat h5
  have near := scheduled_value_against_raw_vertex s q o J k S H j hq ho hS sat hH
    (le_trans (value_clock_le_uniform_stage s q J) hk)
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have h16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
  have hu := unit_positive (Γ := Γ) s
  have hp : Γ ⊢[PRAAx] le (num 3*num 16) (one*unit s) :=
    le_trans (le_of_eq_add (d := num 16) (by ipra_ring))
      (le_congr (pw_numeral 2 6) (one_mul _).eqSymm (unit_monotone hs))
  have error := distance_radius_mono a value _ _ one (num 16) hu h16 hp
    (distance_symmetric _ _ _ _ hu near)
  have margin := lower_after_relative_error a value one (num 8) one h8 (le_refl one) aLower
    (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (by ipra_ring) error)
  have m : Γ ⊢[PRAAx] lower value one (num 16) :=
    lower_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) margin
  have derNear := scheduled_derivatives_at_uniform_stage s q o J k (derivativeClock s q J S H) S H j
    (Common.pos_of_one_le hq) ho hS sat hH hk (uniform_stage_le_derivative_clock s q J S H)
  have derCap := scheduled_derivative_bounded q o J (derivativeClock s q J S H) z
    (Common.pos_of_one_le hq) ho (right_vertex_admitted J S H j hS sat hH).andE₂
  exact .andI m (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (quotient_distance (derivative q o J k z) (sample s q o J S H j) value a
      one (num 3) (num 16) (num 8) (derivativeCap q J) (unit s) h16 h8 hu m aLower derCap derNear near))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightScheduledQuotientComparison
