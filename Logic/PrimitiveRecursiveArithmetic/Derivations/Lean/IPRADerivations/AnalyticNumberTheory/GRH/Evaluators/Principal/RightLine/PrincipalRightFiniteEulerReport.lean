import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightCofinalReport
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightLiteralPrefix

/-! A later original report pays any required finite Euler cutoff and precision. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightFiniteEulerReport

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalRawRightStripReport (original_precision)
open PrincipalRightCofinalReport (reportLength stage_paid)
open PrincipalRightLiteralPrefix (sourcePhaseClock sourceWeightClock phase_clock_le_source)
open PrincipalRightUnitPrefix (cutoff cutoff_pays_report)
open PrincipalTaylorActiveAgreement (sampling_denominator)
open PrincipalTaylorPrescribedBudget (prescribedStage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The report length can be chosen after fixing any natural bound on
the cutoff and source observation denominators. -/
def paidReport (M : PTm n) : PTm n := reportLength (binaryLength M)

theorem later_report_pays_split (q J M L : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (paidReport M) L) :
    Γ ⊢[PRAAx] le M (unit (succ (reportSplitStage q J L))) :=
  le_trans (binary_length_correct M).andE₁ (unit_monotone (stage_paid q J (binaryLength M) L hq hL).andE₂)

theorem later_report_pays (q J M L : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (paidReport M) L) :
    let D := num 16*resolutionT q L (J+num 8)
    Γ ⊢[PRAAx] le (num 8) L ⋏ le M D ⋏ le M (unit (sourcePhaseClock q J L)) ⋏ le M (cutoff q J L) := by
  intro D
  let k := prescribedStage q J L
  let E := resolutionT q L (J+num 8)
  have hk0 := (original_precision q J L hq).andE₁
  have hk1 := le_trans (Common.one_le_succ (num 6)) hk0
  have stage : Γ ⊢[PRAAx] succ (reportSplitStage q J L) ≐ k := (Common.pos_of_one_le hk1).eqSymm
  have report := stage_paid q J (binaryLength M) L hq hL
  have early : Γ ⊢[PRAAx] le (binaryLength M) k := le_congr (.eqRefl _) stage report.andE₂
  have observed := le_trans (binary_length_correct M).andE₁ (unit_monotone early)
  have pay : Γ ⊢[PRAAx] le M D := le_trans
    (le_congr (.eqRefl _) (sampling_denominator q J L) observed)
    (mul_le_mul_right E (le_of_eq_add (d := num 8) (by ipra_ring)))
  have clock : Γ ⊢[PRAAx] le k (sourcePhaseClock q J L) := le_trans (le_add_right _ _) (le_add_right _ _)
  exact .andI report.andE₁ (.andI pay (.andI (le_trans observed (unit_monotone clock))
    (le_trans pay (cutoff_pays_report q J L hq))))

/-- Pick the common observation precision after fixing the original
report and physical real step, allowing any separate dyadic floor. -/
theorem later_clocks_pay (q J L S f : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    let p := sourceWeightClock q J L S+f
    Γ ⊢[PRAAx] le (sourceWeightClock q J L S) p ⋏ le (sourcePhaseClock q J L) p ⋏ le f p :=
  .andI (le_add_right _ _) (.andI (le_trans (phase_clock_le_source q J L S hS) (le_add_right _ _)) (le_add_left _ _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightFiniteEulerReport
