import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.PrincipalHorizontalPassingMark
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedVerticalContourClearanceReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorContour
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourGuardScaling

/-! # The original weighted left mark for the actual principal report -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLeftPassingMark

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrincipalTaylorSplit (roots leading reportPolynomial)
open PrincipalTaylorDiskError (report_disk_inputs)
open PrincipalHorizontalPassingMark (report_polynomial_from_raw_roots exists_principal_passing_mark)
open RetainedHorizontalPassingMark (accepts)
open RetainedHorizontalCostDiskMask (physicalCenter)
open RetainedContourGuardScaling (height_guard_scale)
open RetainedHorizontalContourClearance (heightGuard)
open QuarticTaylorContour (bins bottom weight)
open RetainedRectangleRootSelection (physicalRoot meshDenominator leftNumerator heightNumerator read_selected_mesh)
open RetainedSelectedMeshSchedule (reportLeftDivisions reportHeightDivisions safetyDenominator read_report_divisions)
open RetainedVerticalContourClearance (realGuard)
open RetainedVerticalContourClearanceReading (report_real_guard)
open OneSidedLeftMesh (abscissa abscissa_mem meshDivisions safetyRadius)
open OneSidedHorizontalMesh (horizontalDivisions)
open OneSidedSplitPolynomial (splitPolynomial)
open OneSidedRadiusChoice (select_weighted_phi_from_disks radiusChoice)
open OneSidedLocalMajorant (phi)
open StandardArithmetic (eval_zero)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardGaussian (readGaussian)
open Set
open scoped BigOperators Interval Fm

variable {n : ℕ}

private theorem report_bin_index (J : ℕ) (b : ℕ × Bool) (hb : b ∈ bins J) : b.1 ≤ J := by
  exact Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_product.1 hb).1)

private theorem report_bin_height (b : ℕ × Bool) : |bottom b+1/2| ≤ (b.1 : ℝ)+1/2 := by
  have h : (0 : ℝ) ≤ (b.1 : ℝ) := Nat.cast_nonneg _
  unfold bottom
  split <;> exact abs_le.2 ⟨by linarith,by linarith⟩

private theorem report_weight_nonneg (H j : ℕ) : 0 ≤ weight H j := by
  unfold weight
  split
  · norm_num
  · split <;> positivity

/-- At the report's prescribed left division count the actual principal
split supplies a left mark, its exact object clearance at the original
safety radius on the common report mesh, and the original weighted bound. -/
theorem exists_principal_left_mark (q J k y h : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hk : 3 ≤ termValue k e) :
    let R := roots q J k
    let jMax := termValue J e
    let ids := Finset.range (termValue (length R) e)
    let α := fun j => physicalRoot (entry R (num j)) J e
    let lead := readGaussian (leading q J k) e
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let S := meshDenominator N M
    let G := safetyDenominator R
    ∃ a ≤ termValue N e,
      let c := abscissa (termValue N e) a
      let L := leftNumerator N M (num a)
      c ∈ Icc (1/4 : ℝ) (3/8) ∧
      naturalTerms.Holds (realGuard R J L S one G) e ∧
      (∑ b ∈ bins jMax, weight (termValue h e) b.1 *
        (∫ t in bottom b..(bottom b+1), ‖phi ids α lead 1 ⟨c,t⟩‖)) ≤
        2800*(∑ b ∈ bins jMax, weight (termValue h e) b.1 *
          Real.log (1600*(termValue q e : ℝ)*(b.1+8)^2)) := by
  intro R jMax ids α lead N M S G
  let center := fun b : ℕ × Bool => (⟨2,bottom b+1/2⟩ : ℂ)
  let Y := termValue y e+termValue h e
  have align : splitPolynomial ids α lead = reportPolynomial q J k e :=
    report_polynomial_from_raw_roots q J k e
  have disk (b : ℕ × Bool) (hb : b ∈ bins jMax) :
      (∀ z ∈ Metric.sphere (center b) (63/32),
        ‖(splitPolynomial ids α lead).eval z‖ ≤ 200*(termValue q e : ℝ)*(b.1+8)^2) ∧
      (1/8 : ℝ) ≤ ‖(splitPolynomial ids α lead).eval (center b)‖ := by
    rw [align]
    exact report_disk_inputs q J k e hq hk b.1 (report_bin_index jMax b hb)
      (center b) rfl (report_bin_height b)
  obtain ⟨a,ha,separated,cheap⟩ := select_weighted_phi_from_disks ids (bins jMax) α lead 1
    (termValue q e) jMax Y hq (by simp) bottom (fun b => weight (termValue h e) b.1)
    Prod.fst center (fun b _ => report_weight_nonneg _ b.1) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun b hb => (disk b hb).1) (fun b hb => (disk b hb).2)
  have Nread : termValue N e = meshDivisions ids.card jMax Y := by
    simpa only [N,ids,jMax,Y,Finset.card_range] using (read_report_divisions R J y h e).1
  have hN : 0 < termValue N e := by
    rw [Nread,meshDivisions]
    have base : 0 < 1024*(ids.card+1) := Nat.mul_pos (by decide) (Nat.succ_pos _)
    have size : 0 < 10000*(jMax+2)*(Y+1)^2*(ids.card+1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _))
        (pow_pos (Nat.succ_pos _) _)) (Nat.succ_pos _)
    exact Nat.mul_pos (pow_pos base _) size
  have hM : 0 < termValue M e := by
    rw [show termValue M e = horizontalDivisions (termValue (length R) e) from
      (read_report_divisions R J y h e).2.1,horizontalDivisions]
    exact Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos _) _)
  have mesh := read_selected_mesh J N M (num a) zero e hN hM
  have clearance :
      naturalTerms.Holds (realGuard R J (leftNumerator N M (num a)) S one G) e := by
    apply report_real_guard R J (leftNumerator N M (num a)) S e mesh.1
    intro i hi
    have hsep := (separated i (Finset.mem_range.2 hi)).le
    rw [show (termValue (leftNumerator N M (num a)) e : ℝ)/termValue S e =
        abscissa (termValue N e) (termValue (num a : PTm n) e) from mesh.2.1,
        Nread,eval_numeral]
    simpa only [ids,Finset.card_range,α] using hsep
  have mark : a ≤ termValue N e := by rwa [Nread]
  exact ⟨a,mark,abscissa_mem hN mark,clearance,by rwa [Nread]⟩

private theorem checked_height_scale (R F M u v u' v' G : PTm n) (e : Fin n → ℕ)
    (hu : ([] : List (Fm PTm n)) ⊢[PRAAx] F*u ≐ u')
    (hv : ([] : List (Fm PTm n)) ⊢[PRAAx] F*v ≐ v')
    (ht : naturalTerms.Holds (heightGuard R M u v one G) e) :
    naturalTerms.Holds (heightGuard R (F*M) u' v' one G) e := by
  let A := heightGuard R M u v one G
  let P : Fm PTm 6 := heightGuard (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
  have scaled := height_guard_scale (Γ := [A]) F R M u v one G Prf.hyp0
  have moved : [A] ⊢[PRAAx] heightGuard R (F*M) u' v' one G := by
    simpa [P] using (Prf.eqSubst P ![R,F*M,F*u,F*v,one,G] ![R,F*M,u',v',one,G]
      (fun i => by fin_cases i <;> first | exact hu.wk | exact hv.wk | exact .eqRefl _)
      (by simpa [P] using scaled))
  exact naturalTerms_sound moved e (by simpa [A] using ht)

private theorem lift_report_height_guards (R J N M b G : PTm n) (e : Fin n → ℕ)
    (ht : naturalTerms.Holds (heightGuard R M (J*M+b) zero one G) e)
    (hb : naturalTerms.Holds (heightGuard R M zero (J*M+b) one G) e) :
    let U := heightNumerator J N M b
    let S := meshDenominator N M
    naturalTerms.Holds (heightGuard R S U zero one G) e ∧
      naturalTerms.Holds (heightGuard R S zero U one G) e := by
  intro U S
  let F := num 8*N
  have hu : ([] : List (Fm PTm n)) ⊢[PRAAx] F*(J*M+b) ≐ U := mul_comm _ _
  have hz : ([] : List (Fm PTm n)) ⊢[PRAAx] F*zero ≐ zero := mul_zero _
  exact ⟨checked_height_scale R F M (J*M+b) zero U zero G e hu hz ht,
    checked_height_scale R F M zero (J*M+b) zero U G e hz hu hb⟩

/-- Both original marks can be used on a single principal report rectangle,
with all three checked side clearances, the exact horizontal budget, and the
original weighted left integral bound. -/
theorem exists_principal_marked_rectangle (q J k y h : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hk : 3 ≤ termValue k e) :
    let R := roots q J k
    let jMax := termValue J e
    let rootCount := termValue (length R) e
    let ids := Finset.range rootCount
    let α := fun j => physicalRoot (entry R (num j)) J e
    let lead := readGaussian (leading q J k) e
    let center := fun top => physicalCenter jMax top
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let S := meshDenominator N M
    let G := safetyDenominator R
    ∃ a ≤ termValue N e, ∃ u ≤ rootCount, ∃ v ≤ rootCount, ∃ b ≤ termValue M e,
      let c := abscissa (termValue N e) a
      let L := leftNumerator N M (num a)
      let U := heightNumerator J N M (num b)
      c ∈ Icc (1/4 : ℝ) (3/8) ∧
      (∀ i < rootCount, ‖center true-α i‖ ≠ radiusChoice rootCount u ∧
        ‖center false-α i‖ ≠ radiusChoice rootCount v) ∧
      naturalTerms.Holds (realGuard R J L S one G) e ∧
      naturalTerms.Holds (heightGuard R S U zero one G) e ∧
      naturalTerms.Holds (heightGuard R S zero U one G) e ∧
      naturalTerms.Holds (accepts q J R (num u) (num v) (num b)) e ∧
      (∑ j ∈ bins jMax, weight (termValue h e) j.1 *
        (∫ t in bottom j..(bottom j+1), ‖phi ids α lead 1 ⟨c,t⟩‖)) ≤
        2800*(∑ j ∈ bins jMax, weight (termValue h e) j.1 *
          Real.log (1600*(termValue q e : ℝ)*(j.1+8)^2)) := by
  intro R jMax rootCount ids α lead center N M S G
  obtain ⟨a,ha,ac,hl,wcost⟩ := exists_principal_left_mark q J k y h e hq hk
  obtain ⟨u,hu,v,hv,separated,b,hb,packet,top,bot⟩ := exists_principal_passing_mark q J k e hq hk
  have sides := lift_report_height_guards R J N M (num b) G e top bot
  exact ⟨a,ha,u,hu,v,hv,b,hb,ac,separated,hl,sides.1,sides.2,packet,wcost⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLeftPassingMark
