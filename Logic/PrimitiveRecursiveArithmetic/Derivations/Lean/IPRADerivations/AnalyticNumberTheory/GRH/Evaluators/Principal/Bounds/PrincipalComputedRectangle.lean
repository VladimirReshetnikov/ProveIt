import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.PrincipalComputedHorizontalMark
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.PrincipalLeftPassingMark
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalMarkedResidual

/-!
# Principal contour with the computed radii and height

The native principal report now supplies success of the same radius and
height programs used by the contour checker. The left witness uses the
unchanged left mesh and weighted integral. These checks share the same
raw split and common contour denominator.
-/

set_option autoImplicit false
set_option maxRecDepth 2200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalComputedRectangle

open_ipra
open Set
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrincipalTaylorSplit (roots leading)
open PrincipalComputedHorizontalMark (read_principal_horizontal_marks)
open PrincipalLeftPassingMark (exists_principal_left_mark)
open RetainedRectangleRootSelection (physicalRoot meshDenominator leftNumerator heightNumerator)
open RetainedSelectedMeshSchedule (reportLeftDivisions reportHeightDivisions safetyDenominator)
open RetainedHorizontalCostDiskMask (physicalCenter)
open RetainedRadiusMark (radiusMark)
open RetainedHorizontalMarkSearch (findMark)
open RetainedHorizontalPassingMark (accepts)
open RetainedHorizontalMarkedResidual (marked_height_guards)
open RetainedVerticalContourClearance (realGuard)
open RetainedHorizontalContourClearance (heightGuard)
open StandardGaussian (readGaussian)
open OneSidedRadiusChoice (radiusChoice)
open OneSidedLeftMesh (abscissa)
open QuarticTaylorContour (bins bottom weight)
open OneSidedLocalMajorant (phi)
open StandardArithmetic (holds_le)
open scoped BigOperators Interval

variable {n : ℕ}

/-- One common principal rectangle has the original left bound and the exact
guards and cost comparison from the computed horizontal marks. -/
theorem read_principal_computed_rectangle (q J k y h : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hk : 3 ≤ termValue k e) :
    let R := roots q J k
    let jMax := termValue J e
    let rootCount := termValue (length R) e
    let ids := Finset.range rootCount
    let α := fun i => physicalRoot (entry R (num i)) J e
    let lead := readGaussian (leading q J k) e
    let center := fun top => physicalCenter jMax top
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let S := meshDenominator N M
    let G := safetyDenominator R
    let u := radiusMark J R true
    let v := radiusMark J R false
    let b := findMark q J R u v
    termValue u e ≤ rootCount ∧ termValue v e ≤ rootCount ∧ termValue b e ≤ termValue M e ∧
      (∀ i < rootCount, ‖center true-α i‖ ≠ radiusChoice rootCount (termValue u e) ∧
        ‖center false-α i‖ ≠ radiusChoice rootCount (termValue v e)) ∧
      ∃ a ≤ termValue N e,
        let c := abscissa (termValue N e) a
        let L := leftNumerator N M (num a)
        let U := heightNumerator J N M b
        c ∈ Icc (1/4 : ℝ) (3/8) ∧
        naturalTerms.Holds (realGuard R J L S one G) e ∧
        naturalTerms.Holds (heightGuard R S U zero one G) e ∧
        naturalTerms.Holds (heightGuard R S zero U one G) e ∧
        naturalTerms.Holds (accepts q J R u v b) e ∧
        (∑ i ∈ bins jMax, weight (termValue h e) i.1 *
          (∫ t in bottom i..(bottom i+1), ‖phi ids α lead 1 ⟨c,t⟩‖)) ≤
          2800*(∑ i ∈ bins jMax, weight (termValue h e) i.1 *
            Real.log (1600*(termValue q e : ℝ)*(i.1+8)^2)) := by
  intro R jMax rootCount ids α lead center N M S G u v b
  obtain ⟨hu, hv, apart, hb, accepted⟩ := read_principal_horizontal_marks q J k e hq hk
  obtain ⟨a, ha, window, left, cost⟩ := exists_principal_left_mark q J k y h e hq hk
  let P := le b M
  have hp : naturalTerms.Holds P e := (holds_le _ _ e).2 hb
  have sides := naturalTerms_sound
    (marked_height_guards (Γ := [P]) q J R u v N Prf.hyp0) e (by simp [hp])
  exact ⟨hu, hv, hb, apart, a, ha, window, left, sides.2, sides.1, accepted.2.2, cost⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalComputedRectangle
