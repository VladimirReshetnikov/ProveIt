import IPRADerivations.AnalyticNumberTheory.GRH.PrincipalHorizontalPassingMark
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedRadiusMark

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
open RetainedHorizontalPassingMark (exists_passing_mark_at_radii)
open RetainedHorizontalMarkSearch (eligible findMark read_find_mark_of_witness)
open RetainedRadiusMark (radiusMark read_radius_mark)
open RetainedRectangleRootSelection (physicalRoot)
open RetainedSelectedMeshSchedule (reportHeightDivisions)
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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalComputedHorizontalMark
