import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCommonPoleTable
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorDegreeBudget

/-! The unchanged principal coefficient schedule has extra evaluation
precision on the smaller integral disk used by the signed mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorInnerRetiming

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalAllCoefficientPerturbation (evaluation_bound)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRootSchedule (binary_length_correct)
open PrincipalTaylorCommonPoleTable (atSchedule table_errors_paid table_length)
open PrincipalTaylorPoleTable (correctedTable table_errors)
open PrincipalTaylorScheduledTable (scheduled_length scheduledTable)
open QuarticTaylorBudgets (coefficientPrecisionFor strictBinaryLength termCountFor termCountFor_positive anchor_positive)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedTaylorDegreeBudget (block_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem weighted_degree (q J k : PTm n) :
    let A := anchor J
    let N := termCountFor q J k
    let d := pred N
    Γ ⊢[PRAAx] le ((succ d*pw A d)*unit (succ (two*k))) (unit (coefficientPrecisionFor q J k)) := by
  intro A N d
  let R := succ A
  let W := succ N*pw R N
  let V := pw two (num 7)*A
  let M := pw two (num 11)*succ q*pw R two
  let t := k+strictBinaryLength (two*M*V)
  let p := strictBinaryLength W
  have hA : Γ ⊢[PRAAx] le one A := anchor_positive J
  have hv : Γ ⊢[PRAAx] le R V := by
    have target : Γ ⊢[PRAAx] le (succ A) (num 128*A) := by ipra_le sl hA + 126*sl (zero_le A)
    exact le_congr (.eqRefl _) (congrMul (pw_numeral 2 7).eqSymm (.eqRefl A)) target
  have nt : Γ ⊢[PRAAx] N ≐ V*t := .eqRefl _
  have gain : Γ ⊢[PRAAx] le (unit k*pw A N) (pw R N) :=
    le_trans (mul_le_mul_right (pw A N) (unit_monotone (le_add_right k _)))
      (le_congr (congrMul (.eqRefl _) (congrAp2 powF nt.eqSymm (.eqRefl A)))
        (congrAp2 powF nt.eqSymm (.eqRefl R)) (block_power A V t hv))
  have len : Γ ⊢[PRAAx] N ≐ succ d := Common.pos_of_one_le (termCountFor_positive q J k)
  have hd : Γ ⊢[PRAAx] le d N := le_congr (.eqRefl _) len.eqSymm (le_succ_self d)
  have small : Γ ⊢[PRAAx] le (unit k*pw A d) (pw R N) :=
    le_trans (mul_le_mul_left (unit k) (pw_le_pw_exp hA hd)) gain
  have hw : Γ ⊢[PRAAx] le ((succ d*pw A d)*unit k) W :=
    le_congr (by ipra_ring) (.eqRefl _) (PhiLower.le_mul_mono (le_congr len (.eqRefl _) (le_succ_self N)) small)
  have hb : Γ ⊢[PRAAx] le W (unit p) :=
    le_trans (le_trans (Common.le_add_monus W one) (add_le_add_right _ Common.one_le_two))
      (binary_length_correct _).andE₁
  have split : Γ ⊢[PRAAx] unit (succ (two*k)) ≐ unit k*unit (succ k) :=
    (congrAp2 powF (by ipra_ring) (.eqRefl two)).eqTrans
      (pw_add two k (succ k))
  let C := succ d*pw A d
  have fold : Γ ⊢[PRAAx] C*unit k*unit (succ k) ≐ C*unit (succ (two*k)) :=
    (by ipra_ring : Γ ⊢[PRAAx] C*unit k*unit (succ k) ≐
      C*(unit k*unit (succ k))).eqTrans (congrMul (.eqRefl C) split.eqSymm)
  exact le_congr fold ((mul_comm _ _).eqTrans (pw_add two (succ k) p).eqSymm)
    (mul_le_mul_right (unit (succ k)) (le_trans hw hb))

/-- Without retiming the stored Taylor stage, the exact common-clock
pole table is within five dyadic units at precision `2*k+1`. -/
theorem scheduled_inner_error (q J k z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hz : Γ ⊢[PRAAx] bounded z (anchor J) one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (atSchedule q J k) z) (evaluate (scheduledTable q J k) z)
      (num 5) (unit (succ (two*k))) := by
  let A := anchor J
  let N := termCountFor q J k
  let d := pred N
  let E := unit (succ (two*k))
  let s := coefficientPrecisionFor q J k
  have hA : Γ ⊢[PRAAx] le one A := anchor_positive J
  have hE : Γ ⊢[PRAAx] le one E := unit_positive _
  have len : Γ ⊢[PRAAx] N ≐ succ d := Common.pos_of_one_le (termCountFor_positive q J k)
  have hC : Γ ⊢[PRAAx] length (atSchedule q J k) ≐ succ d := table_length _ _ _ _ _
  have hP : Γ ⊢[PRAAx] length (correctedTable q J k) ≐ succ d :=
    (GaussianTaylorRows.table_length _ _ _ _ _).eqTrans len
  have hS : Γ ⊢[PRAAx] length (scheduledTable q J k) ≐ succ d := (scheduled_length _ _ _).eqTrans len
  have first := evaluation_bound _ _ z d A (num 4) (unit s) hC hP hA (unit_positive _)
    (table_errors_paid q J k hq) hz
  have second := evaluation_bound _ _ z d A one (unit (succ s)) hP hS hA (unit_positive _)
    (table_errors q J k hq) hz
  have paid : Γ ⊢[PRAAx] le ((succ d*pw A d)*E) (unit s) := weighted_degree q J k
  have p₁ : Γ ⊢[PRAAx] le ((succ d*pw A d*num 4)*E) (num 4*unit s) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 4) paid)
  have p₂ : Γ ⊢[PRAAx] le ((succ d*pw A d*one)*E) (one*unit (succ s)) :=
    le_congr (by ipra_ring) (one_mul _).eqSymm (le_trans paid (unit_monotone (le_succ_self s)))
  have u := distance_radius_mono _ _ _ _ _ _ (unit_positive _) hE p₁ first
  have v := distance_radius_mono _ _ _ _ _ _ (unit_positive _) hE p₂ second
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hE u v)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorInnerRetiming
