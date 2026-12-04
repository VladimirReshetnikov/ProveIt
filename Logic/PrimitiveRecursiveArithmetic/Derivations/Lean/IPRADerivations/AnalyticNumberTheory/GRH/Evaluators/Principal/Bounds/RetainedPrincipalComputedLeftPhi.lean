import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftComputedPhiBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.RetainedPrincipalLeftBinMark
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.PrincipalHorizontalPassingMark
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorDiskError

/-! # Read the principal logarithmic derivative cost at the actual left mark -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 3000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalComputedLeftPhi

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength)
open OneSidedLeftMesh (abscissa abscissa_mem meshDivisions)
open OneSidedLocalMajorant (phi)
open OneSidedSplitPolynomial (splitPolynomial)
open PrincipalHorizontalPassingMark (report_polynomial_from_raw_roots)
open PrincipalTaylorDiskError (report_disk_inputs)
open PrincipalTaylorPrescribedBudget (prescribed_stage_eq majorantBits)
open PrincipalTaylorSplit (leading reportPolynomial)
open QuarticTaylorContour (bins bottom weight)
open RetainedLeftBinMask (mask dataTable)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftComputedBinMask (radiusTable)
open RetainedLeftComputedPhiBudget (phi_budget_of_computed_score)
open RetainedLeftMarkAggregate (findMark)
open RetainedLeftWeightedScore (reportScoreBody reportScoreData reportBudget)
open RetainedPrincipalLeftBinMark (principalRoots computed_principal_left_mark)
open RetainedRectangleRootSelection (leftNumerator meshDenominator physicalRoot)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator read_report_divisions)
open RetainedVerticalContourClearance (realGuard)
open StandardArithmetic (eval_add holds_le)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)
open scoped Fm BigOperators Interval

variable {n : ℕ}

private theorem report_stage_at_least_three (q J L : PTm n) (e : Fin n → ℕ) :
    3 ≤ termValue (reportSplitStage q J L) e := by
  let E := majorantBits q J*(num 13+num 11*binaryLength (num 128*L))
  have step : ([] : List (Fm PTm n)) ⊢[PRAAx] E+num 4 ≐ succ (E+num 3) := by ipra_ring
  have eq : ([] : List (Fm PTm n)) ⊢[PRAAx] reportSplitStage q J L ≐ E+num 3 :=
    (congrPred ((prescribed_stage_eq q J L).eqTrans step)).eqTrans (pred_succ _)
  rw [StandardArithmetic.eval_eq e eq,eval_add,eval_numeral]
  omega

/-- Read the actual computed principal mark, its real guard, and its
weighted logarithmic derivative on the exact same signed bins. -/
theorem computed_principal_phi_budget (q J H L y h : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hL : 8 ≤ termValue L e) :
    let k := reportSplitStage q J L
    let R := principalRoots q J L
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let p (top : Bool) := dataTable J R (radiusTable J R top) top
    let A := reportScoreBody mask chargeBody
    let x := reportScoreData J H R N chargeDenominator q (p true) (p false)
    let a := findMark A x J R N (reportBudget chargeBody J H R q)
    let c := abscissa (termValue N e) (termValue a e)
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => physicalRoot (entry R (num i)) J e
    let lead := readGaussian (leading q J k) e
    termValue a e ≤ termValue N e ∧ c ∈ Set.Icc (1/4 : ℝ) (3/8) ∧
      naturalTerms.Holds (realGuard R J (leftNumerator N M a) (meshDenominator N M) one (safetyDenominator R)) e ∧
      (∑ b ∈ bins (termValue J e), weight (termValue H e) b.1*
        (∫ t in bottom b..(bottom b+1), ‖phi ids α lead 1 ⟨c,t⟩‖)) ≤
        2250*(∑ b ∈ bins (termValue J e), weight (termValue H e) b.1*
          Real.log (1600*(termValue q e : ℝ)*(b.1+8)^2)) := by
  intro k R N M p A x a c ids α lead
  let qpos := le one q
  let Lpos := le (num 8) L
  have Q : naturalTerms.Holds qpos e := (holds_le one q e).2 hq
  have F : naturalTerms.Holds Lpos e := (holds_le _ _ e).2 (by simpa only [eval_numeral] using hL)
  have object := computed_principal_left_mark (Γ := [qpos,Lpos]) q J H L y h Prf.hyp0 Prf.hyp1
  have proof := naturalTerms_sound object e (by simp [Q,F])
  have ha := (holds_le a N e).1 proof.1
  have hp := (holds_le (inst2 A a x) (reportBudget chargeBody J H R q) e).1 proof.2.2
  have hN : 0 < termValue N e := by
    rw [(read_report_divisions R J y h e).1,meshDivisions]
    have base := Nat.mul_pos (by decide : 0 < 1024) (Nat.succ_pos (termValue (length R) e))
    have size := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 10000) (Nat.succ_pos (termValue J e+1)))
      (pow_pos (Nat.succ_pos (termValue y e+termValue h e)) 2)
    exact Nat.mul_pos (pow_pos base 2) (Nat.mul_pos size (Nat.succ_pos _))
  refine ⟨ha,abscissa_mem hN ha,proof.2.1,?_⟩
  refine phi_budget_of_computed_score q J H R N a e lead 1 hq hN ha (by rw [norm_one]) proof.2.1 hp ?_
  intro b hb
  have j := Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_product.1 hb).1)
  have disk_height : |bottom b+1/2| ≤ (b.1 : ℝ)+1/2 := by
    have nonnegative := Nat.cast_nonneg (α := ℝ) b.1
    unfold bottom
    split <;> apply abs_le.2 <;> constructor <;> linarith
  have align : splitPolynomial ids α lead = reportPolynomial q J k e := report_polynomial_from_raw_roots q J k e
  rw [align]
  exact report_disk_inputs q J k e hq (report_stage_at_least_three q J L e) b.1 j _ rfl disk_height

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalComputedLeftPhi
