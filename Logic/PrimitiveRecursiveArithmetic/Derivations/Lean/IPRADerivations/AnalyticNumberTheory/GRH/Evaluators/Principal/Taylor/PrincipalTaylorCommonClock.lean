import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCommonHead
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorPoleCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorLogStage

/-! Both the finite principal head and its finite pole correction may
use a common later logarithm clock at the original scheduled cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCommonClock

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianNameArithmetic (sum_difference)
open GaussianCoefficientNameBounds (bounded_radius_mono_one unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open QuarticTaylorCoefficientProgram (anchor logStage logCost log_stage_budget)
open QuarticTaylorBudgets (anchor_positive)
open PrincipalTaylorCoefficientProgram (cutoff headStage coefficient scheduledCoefficient)
open PrincipalTaylorPoleCorrection
  (mean_bounded boundaryCoefficient correctedCoefficient)
open PrincipalTaylorCommonHead (unitSample unitTable unit_entry coefficient_eq subst_unitTable)
open NonprincipalTaylorLogStage (weight_distance coefficient_log_stage_distance)
open GaussianPeriodicSums (rowRadius)
open CharacterMeanZeroTable (rowBody row_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unit_sample_bounded (q i : PTm n) : Γ ⊢[PRAAx] bounded (unitSample q i) one one :=
  bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))

theorem unit_rows (q : PTm n) : Γ ⊢[PRAAx] rowRadius rowBody q (unitTable q) one one := by
  refine .allI (.impI ?_)
  let Q := Syn.shift q
  let i : PTm (n+1) := var 0
  let Δ := lt i Q :: Γ.map Fm.shift
  have b : Δ ⊢[PRAAx] bounded (entry (unitTable Q) i) one one :=
    bound_congr (unit_entry Q i Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _) (unit_sample_bounded Q i)
  simpa only [Δ,Q,i,Syn.shift,subst_unitTable,row_body_at,one,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using b

theorem coefficient_retimed (q N p a j s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hp : Γ ⊢[PRAAx] le (logStage N j s) p) :
    Γ ⊢[PRAAx] distanceBounded (coefficient N p q a j) (coefficient N (logStage N j s) q a j) two (unit s) :=
  distance_congr (coefficient_eq q N p a j hq) (coefficient_eq q N (logStage N j s) a j hq)
    (Common.mul_one_right two) (.eqRefl _)
    (coefficient_log_stage_distance (unitTable q) q N a j s p one hq hp (unit_rows q))

/-- The same logarithm reserve pays the additional factor N in the
pole correction, with the original cutoff and degree unchanged. -/
theorem boundary_retimed (q N p a j s : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le one N)
    (hp : Γ ⊢[PRAAx] le (logStage N j s) p) :
    Γ ⊢[PRAAx] distanceBounded (boundaryCoefficient q N p a j) (boundaryCoefficient q N (logStage N j s) a j)
      two (unit s) := by
  let t := logStage N j s
  have hU := unit_positive (Γ := Γ) t
  have dw := weight_distance N N a j t p hN (le_refl _) hp
  have d := distance_mul_left_one hU (mean_bounded q hq)
    (distance_mul_left_one hU (radius_bounded N one (le_refl _)) dw)
  exact distance_radius_mono _ _ _ _ _ _ hU (unit_positive s)
    (le_congr (by unfold logCost unit; ipra_ring) (.eqRefl _)
      (mul_le_mul_left two (log_stage_budget N j s))) d

/-- The principal coefficient with both head terms and the pole term
evaluated at the same logarithm clock. -/
def commonCoefficient (q N p a j : PTm n) : PTm n :=
  qadd (qadd
    (qmul (radiusPoint (monus a one) one) (coefficient N p q a j))
    (qmul (radiusPoint (monus one (eqb j zero)) one) (coefficient N p q a (monus j one))))
    (boundaryCoefficient q N p a j)

def retimingCost (a : PTm n) : PTm n := monus a one*two+two+two

ipra_subst commonCoefficient [GaussianDominantPairAlgebra.subst_radiusPoint,
  PrincipalTaylorCoefficientProgram.subst_coefficient,PrincipalTaylorPoleCorrection.subst_boundaryCoefficient]
ipra_subst retimingCost [two]

theorem add_distances {x y u v A B D : PTm n}
    (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded x y A D) (g : Γ ⊢[PRAAx] distanceBounded u v B D) :
    Γ ⊢[PRAAx] distanceBounded (qadd x u) (qadd y v) (A+B) D :=
  bound_congr (sum_difference x y u v).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_sum_same _ _ _ _ _ hD h g)

private theorem corrected_coefficient_at_head (q J s j p : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (h0 : Γ ⊢[PRAAx] le (logStage (cutoff J s) j (headStage J s)) p)
    (h1 : Γ ⊢[PRAAx] le (logStage (cutoff J s) (monus j one) (headStage J s)) p) :
    Γ ⊢[PRAAx] distanceBounded (commonCoefficient q (cutoff J s) p (anchor J) j)
      (correctedCoefficient q J s j) (retimingCost (anchor J)) (unit (headStage J s)) := by
  let a := anchor J
  let t := headStage J s
  let N := cutoff J s
  let bit := monus one (eqb j zero)
  have hq1 := Common.one_le_of_pos hq
  have ht := unit_positive (Γ := Γ) t
  have hN : Γ ⊢[PRAAx] le one N :=
    positive_product _ _ (le_trans (anchor_positive J) (le_add_right _ _)) (unit_positive (succ s))
  have scale : Γ ⊢[PRAAx] bounded (radiusPoint bit one) one one :=
    bounded_radius_mono_one (Common.monus_le_self _ _) (radius_bounded _ _ (le_refl _))
  have hd := distance_mul_left_one ht (radius_bounded (monus a one) one (le_refl _))
    (coefficient_retimed q N p a j t hq h0)
  have hs := distance_mul_left_one ht scale (coefficient_retimed q N p a (monus j one) t hq h1)
  have hb := boundary_retimed q N p a j t hq1 hN h0
  have total := add_distances ht (add_distances ht hd hs) hb
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold retimingCost; ipra_ring) (.eqRefl _) total

theorem corrected_coefficient_retimed (q J s j p : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (h0 : Γ ⊢[PRAAx] le (logStage (cutoff J s) j (headStage J s)) p)
    (h1 : Γ ⊢[PRAAx] le (logStage (cutoff J s) (monus j one) (headStage J s)) p) :
    Γ ⊢[PRAAx] distanceBounded (commonCoefficient q (cutoff J s) p (anchor J) j)
      (correctedCoefficient q J s j) (retimingCost (anchor J)) (unit s) :=
  distance_radius_mono_den (unit_positive s) (pw_le_pw_exp Common.one_le_two (le_add_right s _))
    (corrected_coefficient_at_head q J s j p hq h0 h1)

/-- The original head logarithm reserve absorbs the anchor-dependent
coefficient retiming cost. -/
theorem corrected_coefficient_retimed_paid (q J s j p : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (h0 : Γ ⊢[PRAAx] le (logStage (cutoff J s) j (headStage J s)) p)
    (h1 : Γ ⊢[PRAAx] le (logStage (cutoff J s) (monus j one) (headStage J s)) p) :
    Γ ⊢[PRAAx] distanceBounded (commonCoefficient q (cutoff J s) p (anchor J) j)
      (correctedCoefficient q J s j) (num 4) (unit s) := by
  let A := anchor J
  let B := GaussianRootSchedule.binaryLength A
  have hA := anchor_positive (Γ := Γ) J
  have cost : Γ ⊢[PRAAx] le (retimingCost A) (num 4*A) := by
    have identity := natEq (eq_add_of_le hA)
    unfold retimingCost
    ipra_le 2*sl hA using linear_combination 2*identity
  have bit : Γ ⊢[PRAAx] le A (unit B) := (GaussianRootSchedule.binary_length_correct A).andE₁
  have scale : Γ ⊢[PRAAx] num 4*unit (headStage J s) ≐ (num 4*unit B)*unit s :=
    (congrMul (.eqRefl (num 4)) (pw_add two s B)).eqTrans (by unfold unit; ipra_ring)
  have pay : Γ ⊢[PRAAx] le (retimingCost A*unit s) (num 4*unit (headStage J s)) :=
    le_congr (.eqRefl _) scale.eqSymm (mul_le_mul_right (unit s) (le_trans cost (mul_le_mul_left (num 4) bit)))
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive (headStage J s)) (unit_positive s) pay
    (corrected_coefficient_at_head q J s j p hq h0 h1)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCommonClock
