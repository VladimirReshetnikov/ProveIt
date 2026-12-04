import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalMarkSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorDiskError

/-! # Passing horizontal marks for the actual principal report split -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalHorizontalPassingMark

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrincipalTaylorSplit (roots leading reportPolynomial reportRoots)
open PrincipalTaylorDiskError (report_disk_inputs)
open QuarticTaylorDiskProgram (translated_length)
open QuarticTaylorReturnedFactors (read_translated_entry)
open RetainedRectangleRootSelection (physicalRoot)
open RetainedHorizontalCostDiskMask (physicalCenter)
open RetainedHorizontalPassingMark (accepts exists_passing_mark_of_disks)
open RetainedHorizontalMarkSearch (findMark eligible read_find_mark_of_witness)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open RetainedHorizontalContourClearance (heightGuard)
open OneSidedRadiusChoice (radiusChoice)
open OneSidedSplitPolynomial (splitPolynomial)
open StandardGaussian (readGaussian)
open scoped BigOperators

variable {n : ℕ}

private theorem raw_translation (R L J : PTm n) (e : Fin n → ℕ) :
    let T := QuarticTaylorDiskProgram.translated R (QuarticTaylorCoefficientProgram.anchor J)
    splitPolynomial (Finset.range (termValue (length R) e))
      (fun i => physicalRoot (entry R (num i)) J e) (readGaussian L e) =
    splitPolynomial (Finset.range (termValue (length T) e))
      (fun i => readGaussian (entry T (num i)) e) (readGaussian L e) := by
  intro T
  let a := QuarticTaylorCoefficientProgram.anchor J
  have hlen : termValue (length T) e = termValue (length R) e :=
    StandardArithmetic.eval_eq e (translated_length (Γ := []) R a)
  rw [hlen]
  unfold splitPolynomial
  apply congrArg (fun v : Polynomial ℂ => Polynomial.C (readGaussian L e)*v)
  apply Finset.prod_congr rfl
  intro i hi
  have entry_read := read_translated_entry R a i e (Finset.mem_range.mp hi)
  have root_eq : readGaussian (entry T (num i)) e = physicalRoot (entry R (num i)) J e :=
    entry_read.trans (congrArg (fun t : ℕ => readGaussian (entry R (num i)) e+(t : ℂ))
      (QuarticTaylorCoefficientReading.eval_anchor J e))
  exact congrArg (fun z : ℂ => Polynomial.X-Polynomial.C z) root_eq.symm

/-- The literal centered roots and their physical readings give the same
split polynomial as the translated report root table. -/
theorem report_polynomial_from_raw_roots (q J k : PTm n) (e : Fin n → ℕ) :
    let R := roots q J k
    splitPolynomial (Finset.range (termValue (length R) e))
      (fun i => physicalRoot (entry R (num i)) J e) (readGaussian (leading q J k) e) =
        reportPolynomial q J k e :=
  raw_translation (roots q J k) (leading q J k) J e

/-- The prescribed original principal report grid has a passing height
mark, computed by the same signed budget and checked against its raw
split-root table. The disk bounds are provided by the actual report. -/
theorem exists_principal_passing_mark (q J k : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hk : 3 ≤ termValue k e) :
    let R := roots q J k
    let n := termValue (length R) e
    let α := fun j => physicalRoot (entry R (num j)) J e
    let center := fun top => physicalCenter (termValue J e) top
    let M := reportHeightDivisions R
    let G := safetyDenominator R
    ∃ a ≤ n, ∃ c ≤ n,
      (∀ j < n, ‖center true-α j‖ ≠ radiusChoice n a ∧ ‖center false-α j‖ ≠ radiusChoice n c) ∧
      ∃ b ≤ termValue M e,
        let U := J*M+num b
        naturalTerms.Holds (accepts q J R (num a) (num c) (num b)) e ∧
        naturalTerms.Holds (heightGuard R M U zero one G) e ∧
        naturalTerms.Holds (heightGuard R M zero U one G) e := by
  intro R rootCount α center M G
  let j := termValue J e
  have disk (top : Bool) :
      (∀ z ∈ Metric.sphere (center top) (63/32),
        ‖(reportPolynomial q J k e).eval z‖ ≤ 200*(termValue q e : ℝ)*(j+8)^2) ∧
      1/8 ≤ ‖(reportPolynomial q J k e).eval (center top)‖ := by
    have him : |(center top).im| ≤ (j : ℝ)+1/2 := by
      cases top <;> simp only [center,physicalCenter,Bool.false_eq_true,if_false,if_true,abs_neg] <;>
        exact abs_of_nonneg (by positivity) |>.le
    exact report_disk_inputs q J k e hq hk j le_rfl (center top) rfl him
  have align : splitPolynomial (Finset.range rootCount) α (readGaussian (leading q J k) e) =
      reportPolynomial q J k e := report_polynomial_from_raw_roots q J k e
  exact exists_passing_mark_of_disks q J R (leading q J k) e hq
    (by intro top z hz; rw [align]; exact (disk top).1 z hz)
    (by intro top; rw [align]; exact (disk top).2)

/-- At the original radius choices the computed horizontal mark for the
actual principal report is in range and passes the exact checker. -/
theorem read_principal_computed_mark (q J k : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hk : 3 ≤ termValue k e) :
    let R := roots q J k
    let n := termValue (length R) e
    let α := fun j => physicalRoot (entry R (num j)) J e
    let center := fun top => physicalCenter (termValue J e) top
    ∃ a ≤ n, ∃ c ≤ n,
      (∀ j < n, ‖center true-α j‖ ≠ radiusChoice n a ∧ ‖center false-α j‖ ≠ radiusChoice n c) ∧
      let b := findMark q J R (num a) (num c)
      termValue b e ≤ termValue (reportHeightDivisions R) e ∧
        naturalTerms.Holds (eligible q J R (num a) (num c) b) e := by
  intro R n α center
  obtain ⟨a, ha, c, hc, apart, b, hb, budget, top, bottom⟩ := exists_principal_passing_mark q J k e hq hk
  exact ⟨a, ha, c, hc, apart,
    (read_find_mark_of_witness q J R (num a) (num c) e b hb ⟨top, bottom, budget⟩).2⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalHorizontalPassingMark
