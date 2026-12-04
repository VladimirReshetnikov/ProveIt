import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.PrincipalHorizontalPassingMark
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRadiusMark

/-! # The three computed principal horizontal marks -/

set_option autoImplicit false
set_option maxRecDepth 2200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalComputedHorizontalMark

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrincipalTaylorSplit (roots leading reportPolynomial)
open PrincipalTaylorDiskError (report_disk_inputs)
open PrincipalHorizontalPassingMark (report_polynomial_from_raw_roots)
open RetainedHorizontalCostDiskMask (physicalCenter)
open RetainedHorizontalPassingMark (quadratureCount valueRounding exists_passing_mark_at_radii)
open RetainedHorizontalExactChargeBudget (budget_sound)
open RetainedHorizontalCostFold (picked)
open OneSidedHorizontalMean (horizontalCost)
open OneSidedHorizontalMesh (height horizontalDivisions)
open OneSidedLeftMesh (safetyRadius)
open StandardArithmetic (eval_mul eval_succ)
open StandardGaussianFiniteFolds (eval_numeral)
open RetainedHorizontalMarkSearch (eligible findMark read_find_mark_of_witness)
open RetainedRadiusMark (radiusMark read_radius_mark)
open RetainedRectangleRootSelection (physicalRoot)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open OneSidedSplitPolynomial (splitPolynomial)
open OneSidedRadiusChoice (radiusChoice)
open StandardGaussian (readGaussian)

variable {n : ℕ}

/-- The actual principal split gives success of the computed radius and
height programs, with all three indices on their prescribed meshes. -/
theorem read_principal_horizontal_marks (q J k : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hk : 3 ≤ termValue k e) :
    let R := roots q J k
    let rootCount := termValue (length R) e
    let α := fun i => physicalRoot (entry R (num i)) J e
    let center := fun top => physicalCenter (termValue J e) top
    let a := radiusMark J R true
    let c := radiusMark J R false
    let b := findMark q J R a c
    termValue a e ≤ rootCount ∧ termValue c e ≤ rootCount ∧
      (∀ i < rootCount, ‖center true-α i‖ ≠ radiusChoice rootCount (termValue a e) ∧
        ‖center false-α i‖ ≠ radiusChoice rootCount (termValue c e)) ∧
      termValue b e ≤ termValue (reportHeightDivisions R) e ∧ naturalTerms.Holds (eligible q J R a c b) e := by
  intro R rootCount α center a c b
  let j := termValue J e
  let p := splitPolynomial (Finset.range rootCount) α (readGaussian (leading q J k) e)
  have align : p = reportPolynomial q J k e := report_polynomial_from_raw_roots q J k e
  have disk (top : Bool) :
      (∀ z ∈ Metric.sphere (center top) (63/32), ‖p.eval z‖ ≤ 200*(termValue q e : ℝ)*(j+8)^2) ∧
      1/8 ≤ ‖p.eval (center top)‖ := by
    have him : |(center top).im| ≤ (j : ℝ)+1/2 := by
      cases top <;> simp only [center,physicalCenter,Bool.false_eq_true,if_false,if_true,abs_neg] <;>
        exact (abs_of_nonneg (by positivity)).le
    rw [align]
    exact report_disk_inputs q J k e hq hk j le_rfl (center top) rfl him
  have ha := read_radius_mark J R true e
  have hc := read_radius_mark J R false e
  obtain ⟨i, hi, cost, top, bottom⟩ :=
    exists_passing_mark_at_radii q J R (leading q J k) a c e hq ha.1 hc.1
      (fun sign => (disk sign).1) (fun sign => (disk sign).2)
  refine ⟨ha.1, hc.1, fun j hj => ⟨ha.2 j hj, hc.2 j hj⟩, ?_⟩
  exact (read_find_mark_of_witness q J R a c e i hi ⟨top, bottom, cost⟩).2

/-- The computed principal marks satisfy the original paired horizontal
integral bound, with the quadrature and charge enclosure computed internally. -/
theorem principal_computed_horizontal_cost (q J k : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hk : 3 ≤ termValue k e) :
    let R := roots q J k
    let rootCount := termValue (length R) e
    let a := radiusMark J R true
    let c := radiusMark J R false
    let b := findMark q J R a c
    let T := height (termValue J e) (horizontalDivisions rootCount) (termValue b e)
    let α := fun i => physicalRoot (entry R (num i)) J e
    let d := Real.log (1600*(termValue q e : ℝ)*((termValue J e : ℝ)+8)^2)
    horizontalCost (picked J R a true e) α d (safetyRadius rootCount) T +
      horizontalCost (picked J R c false e) α d (safetyRadius rootCount) (-T) ≤ 7200*d := by
  intro R rootCount a c b T α d
  have valid := read_principal_horizontal_marks q J k e hq hk
  have hw : 0 < termValue (valueRounding R) e := by
    rw [valueRounding, eval_succ]
    exact Nat.succ_pos _
  have hg : 0 < termValue (safetyDenominator R) e := by
    rw [safetyDenominator, eval_mul, eval_numeral, eval_succ]
    exact Nat.mul_pos (by decide) (Nat.succ_pos _)
  have hQ : 0 < termValue (quadratureCount R) e := by
    simp only [quadratureCount, eval_mul]
    exact Nat.mul_pos (Nat.mul_pos hw hg) hg
  exact budget_sound q J R a c b (quadratureCount R) (valueRounding R) (num 16) e hq hQ hw
    (by rw [eval_numeral]; decide) valid.2.2.2.2.2.2

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalComputedHorizontalMark
