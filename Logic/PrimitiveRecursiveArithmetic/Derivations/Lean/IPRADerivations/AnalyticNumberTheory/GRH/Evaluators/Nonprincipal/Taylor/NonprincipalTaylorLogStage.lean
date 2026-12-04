import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorWeightBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianPeriodicSums
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CharacterMeanZeroTable

/-!
# Logarithm-stage stability of the literal finite Taylor coefficient

At fixed cutoff and fixed character table, the original binary log clock
pays the error from changing to any later harmonic observation.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorLogStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open CharacterMeanZeroTable (rowBody row_body_at)
open GaussianPeriodicSums (rowRadius subst_rowRadius row_radius_at)
open NonprincipalTaylorCoefficientProgram (body body_at coefficient data subst_data)
open NonprincipalTaylorWeightBounds
  (weight summand_factor negative_log_bounded negative_unit_bounded reciprocal_bounded_one)
open QuarticTaylorCoefficientProgram (negativeLog logCost logStage log_stage_budget)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalRoundedPower (distance_mul_left_one multiply_distance_bound)
open GaussianRationalPowerDifference (power_distance_bound budget)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalHorner (positive_product)
open GaussianFactorBudget (power_positive)
open GaussianRationalPolynomialExponential (factorial_positive)

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem negative_log_distance (n p t : PTm k) (hn : Γ ⊢[PRAAx] le one n)
    (hpt : Γ ⊢[PRAAx] le p t) : Γ ⊢[PRAAx]
    distanceBounded (negativeLog t n) (negativeLog p n) two (unit p) := by
  have ht := GaussianGammaFiniteApproximantName.log_sample_at (Γ := Γ) t n
  have hp := GaussianGammaFiniteApproximantName.log_sample_at (Γ := Γ) p n
  have hname := GaussianGammaFiniteApproximantName.log_regular n hn
  have hraw := GaussianNameEquivalence.point_at_later _ n p t hname hpt
  exact multiply_distance_bound _ _ _ _ _ (unit_positive p) negative_unit_bounded
    (distance_congr ht hp (.eqRefl _) (.eqRefl _) hraw)

theorem weight_distance (n N a j p t : PTm k)
    (hn : Γ ⊢[PRAAx] le one n) (hN : Γ ⊢[PRAAx] le n N) (hpt : Γ ⊢[PRAAx] le p t) :
    Γ ⊢[PRAAx] distanceBounded (weight t a j n) (weight p a j n) (j*pw N j*two) (unit p) := by
  let D := pw n a*Products.fact j
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (power_positive n a hn) (factorial_positive j)
  have hUnit := unit_positive (Γ := Γ) p
  have hpower := power_distance_bound _ _ N two (unit p) j hUnit
    (bounded_radius_mono_one hN (negative_log_bounded t n hn))
    (bounded_radius_mono_one hN (negative_log_bounded p n hn))
    (negative_log_distance n p t hn hpt)
  have hpred : Γ ⊢[PRAAx] le (pred j) j :=
    le_congr ((monus_succ j zero).eqTrans (congrPred (monus_zero j))) (.eqRefl _)
      (Common.monus_le_self j one)
  have hbudget : Γ ⊢[PRAAx] le (budget N two j) (j*pw N j*two) :=
    mul_le_mul_right two (mul_le_mul_left j (pw_le_pw_exp (le_trans hn hN) hpred))
  exact distance_radius_mono _ _ _ _ _ _ hUnit hUnit (mul_le_mul_right _ hbudget)
    (multiply_distance_bound _ _ _ _ _ hUnit (reciprocal_bounded_one D hD) hpower)

private theorem coefficient_rows_log_distance (C q N a j p t R : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hpt : Γ ⊢[PRAAx] le p t)
    (hrows : Γ ⊢[PRAAx] rowRadius rowBody q C R one) :
    Γ ⊢[PRAAx] termsDistance body body N (data C t q a j) (data C p q a j)
      (R*(j*pw N j*two)) (unit p) := by
  refine .allI (.impI ?_)
  let Δ := Γ.map Fm.shift
  let sh (x : PTm k) := Syn.shift x
  let i : PTm (k+1) := var 0
  let Δi := lt i (sh N) :: Δ
  have hi : Δi ⊢[PRAAx] lt i (sh N) := Prf.hyp0
  have hqs : Δi ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
    simpa only [sh,Δi,Δ,Fm.shift,Fm.subst_eq,ConciseIPRA.PTm.subst_succ,PTm.subst_pred,Syn.shift]
      using (hq.shift : Δ ⊢[PRAAx] Fm.shift (q ≐ succ (pred q))).wk
  have hrs : Δ ⊢[PRAAx] rowRadius rowBody (sh q) (sh C) (sh R) one := by
    simpa only [sh,Δ,Fm.shift,Syn.shift,subst_rowRadius,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
      using hrows.shift
  let r := rem (succ i) (sh q)
  have hrow : Δi ⊢[PRAAx] bounded (entry (sh C) r) (sh R) one := by
    simpa only [row_body_at] using row_radius_at rowBody _ _ _ _ r hrs.wk (rem_lt' hqs (succ i))
  have hw := weight_distance (succ i) (sh N) (sh a) (sh j) (sh p) (sh t)
    (Common.one_le_succ i : Δi ⊢[PRAAx] le one (succ i)) hi (Order.shift_le hpt).wk
  have read (z : PTm k) : Δi ⊢[PRAAx]
      inst2 body i (data (sh C) (sh z) (sh q) (sh a) (sh j)) ≐
        GaussianRationalHorner.qmul (entry (sh C) r) (weight (sh z) (sh a) (sh j) (succ i)) :=
    (body_at i (sh C) (sh z) (sh q) (sh a) (sh j)).eqTrans
      (summand_factor (sh C) (sh z) (sh q) (sh a) (sh j) (succ i))
  simpa only [sh,Δi,Δ,i,Syn.shift,subst_data,PTm.subst_mul,pw,subst_ap2,
    GaussianCoefficientNameBounds.subst_unit,two,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
    distance_congr (read t).eqSymm (read p).eqSymm (.eqRefl _) (.eqRefl _)
      (distance_mul_left_one (unit_positive (sh p)) hrow hw)

/-- Change only the harmonic logarithm mesh of the literal finite fold. -/
theorem coefficient_log_distance (C q N a j p t R : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hpt : Γ ⊢[PRAAx] le p t)
    (hrows : Γ ⊢[PRAAx] rowRadius rowBody q C R one) :
    Γ ⊢[PRAAx] distanceBounded (coefficient C N t q a j) (coefficient C N p q a j)
      (two*R*logCost N j) (unit p) := by
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold logCost; ipra_ring) (.eqRefl _)
    (sum_distance body body N (data C t q a j) (data C p q a j)
      (R*(j*pw N j*two)) (unit p) (unit_positive p) (coefficient_rows_log_distance C q N a j p t R hq hpt hrows))

/-- The actual scheduled logarithm precision pays the full finite-fold error
against every later mesh, uniformly in the degree and the length. -/
theorem coefficient_log_stage_distance (C q N a j s t R : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ht : Γ ⊢[PRAAx] le (logStage N j s) t)
    (hrows : Γ ⊢[PRAAx] rowRadius rowBody q C R one) :
    Γ ⊢[PRAAx] distanceBounded (coefficient C N t q a j) (coefficient C N (logStage N j s) q a j)
      (two*R) (unit s) :=
  distance_radius_mono _ _ _ _ _ _ (unit_positive _) (unit_positive _)
    (le_congr (by dsimp only [unit]; ipra_ring) (.eqRefl _)
      (mul_le_mul_left (two*R) (log_stage_budget N j s)))
    (coefficient_log_distance C q N a j (logStage N j s) t R hq ht hrows)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorLogStage
