import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightStageDerivativeComparison

/-! Original report lengths give a cofinal schedule for the principal right quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightCofinalReport

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalRightScheduledQuotient (scheduledPrincipalRow)
open PrincipalRightStageDerivativeComparison (later_quotients_at_vertex quotientStage)
open PrincipalTaylorPrescribedBudget (majorantBits majorant_caps prescribedStage prescribed_stage_eq)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reportLength (t : PTm n) : PTm n := num 8*unit (succ t)

theorem stage_paid (q J t L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (reportLength t) L) :
    Γ ⊢[PRAAx] le (num 8) L ⋏ le t (succ (reportSplitStage q J L)) := by
  let u := unit t
  let v := unit (succ t)
  let x := num 128*L
  let b := binaryLength x
  let M := majorantBits q J
  let K := num 13+num 11*b
  have huv : Γ ⊢[PRAAx] lt u v :=
    le_congr (show Γ ⊢[PRAAx] u+one ≐ succ u by ipra_ring)
      ((show Γ ⊢[PRAAx] u+u ≐ u*two by ipra_ring).eqTrans (pw_succ two t).eqSymm)
      (add_le_add_left u (unit_positive t))
  have hL₀ : Γ ⊢[PRAAx] le (num 8) L :=
    le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 8) (unit_positive (succ t)))) hL
  have hvL : Γ ⊢[PRAAx] le v L :=
    le_trans (le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right v (Common.one_le_succ (num 7)))) hL
  have hx : Γ ⊢[PRAAx] le L x :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right L (Common.one_le_succ (num 127)))
  have hb : Γ ⊢[PRAAx] lt t b := (lt_or_le t b).orE Prf.hyp0 (by
    have hm := unit_monotone (Prf.hyp0 : (le b t :: Γ) ⊢[PRAAx] le b t)
    exact not_succ_le_self u _ (le_trans (le_trans (le_trans huv.wk hvL.wk) hx.wk)
      (le_trans (binary_length_correct (Γ := le b t :: Γ) x).andE₁ hm)))
  have hK : Γ ⊢[PRAAx] le b K :=
    le_trans (le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right b (Common.one_le_succ (num 10)))) (le_add_left _ _)
  have hM : Γ ⊢[PRAAx] le one M :=
    le_trans (Common.one_le_succ (num 17)) (majorant_caps q J hq).andE₁
  have large : Γ ⊢[PRAAx] le K (prescribedStage q J L) :=
    le_congr (.eqRefl _) (prescribed_stage_eq q J L).eqSymm
      (le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right K hM)) (le_add_right _ _))
  have positive : Γ ⊢[PRAAx] le one (prescribedStage q J L) :=
    le_trans (le_trans (Common.one_le_succ (num 12)) (le_add_right (num 13) (num 11*b))) large
  exact .andI hL₀ (le_congr (.eqRefl _) (Common.pos_of_one_le positive)
    (le_trans (le_of_lt hb) (le_trans hK large)))

/-- All original reports past one explicit level agree to the chosen
precision in their scheduled principal quotient at the fixed vertex. -/
theorem later_reports_quotients_at_vertex (q J r S H j L L' : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hL : Γ ⊢[PRAAx] le (reportLength (quotientStage q J r S H j)) L)
    (hL' : Γ ⊢[PRAAx] le (reportLength (quotientStage q J r S H j)) L') :
    let z := centeredVertex J S H (two*S) j
    Γ ⊢[PRAAx] distanceBounded (scheduledPrincipalRow q J L z) (scheduledPrincipalRow q J L' z)
      one (unit r) :=
  let first := stage_paid q J (quotientStage q J r S H j) L hq hL
  let second := stage_paid q J (quotientStage q J r S H j) L' hq hL'
  later_quotients_at_vertex q J r S H j L L' hq hS hj hH first.andE₁ second.andE₁ first.andE₂ second.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightCofinalReport
