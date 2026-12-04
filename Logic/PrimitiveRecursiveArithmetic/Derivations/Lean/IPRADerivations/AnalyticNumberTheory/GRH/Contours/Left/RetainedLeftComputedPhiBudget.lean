import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftComputedBinReading
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftOriginalChargeBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedSelectedLeftBound

/-! # The actual logarithmic derivative at the computed weighted left mark -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 3600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftComputedPhiBudget

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open OneSidedHorizontalMesh (horizontalDivisions)
open OneSidedLeftMesh (abscissa abscissa_mem safetyRadius safetyRadius_pos binCost)
open OneSidedLocalMajorant (phi)
open OneSidedPoleAverage (leftMajorant truncatedPole)
open OneSidedRadiusChoice (radius_between radiusChoice)
open OneSidedSelectedLeftBound (integral_phi_le_binCost)
open OneSidedSplitPolynomial (splitPolynomial)
open QuarticTaylorContour (bins bottom weight)
open RetainedLeftBinMask (mask dataTable)
open RetainedLeftCommonCharge (chargeBody chargeDenominator charge_body_at read_common_charge)
open RetainedLeftComputedBinMask (radiusTable)
open RetainedLeftComputedBinReading (read_computed_bin_mask read_report_real_guard)
open RetainedLeftMaskedBinReading (picked)
open RetainedLeftOriginalChargeBudget (weighted_cost_le_original_charge)
open RetainedLeftWeightedBinCost (chargedBinCost)
open RetainedLeftWeightedScore (reportScoreBody reportScoreData reportBudget)
open RetainedRectangleRootSelection (leftNumerator meshDenominator physicalRoot read_selected_mesh)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator read_report_divisions)
open RetainedVerticalContourClearance (realGuard)
open StandardGaussianFiniteFolds (eval_numeral)
open scoped BigOperators Interval

variable {n : ℕ}

private theorem binCost_mono_charge {ι : Type*} (P : Finset ι) (α : ι → ℂ) (u d E η x : ℝ)
    (hη : 0 < η) (h : d ≤ E) : binCost P α u d η x ≤ binCost P α u E η x := by
  let w := fun t : ℝ => (⟨x,t⟩ : ℂ)
  have hw : Continuous w := Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have cont (v : ℝ) : Continuous (fun t => leftMajorant P α v η (w t)) :=
    continuous_const.add (continuous_finsetSum P fun i _ =>
      (((hw.sub continuous_const).norm).max continuous_const).inv₀
        (fun t => (hη.trans_le (le_max_right ‖w t-α i‖ η)).ne'))
  refine intervalIntegral.integral_mono_on (by linarith) ((cont d).intervalIntegrable _ _) ((cont E).intervalIntegrable _ _) ?_
  intro t _
  unfold leftMajorant
  gcongr

private theorem weight_nonnegative (H j : ℕ) : 0 ≤ weight H j := by
  unfold weight
  split
  · norm_num
  · split <;> positivity

private theorem sum_signed_bins (J : ℕ) (f : ℕ × Bool → ℝ) :
    (∑ b ∈ bins J, f b) = ∑ j ∈ Finset.range (J+1), (f (j,true)+f (j,false)) := by
  calc
    _ = ∑ j ∈ Finset.range (J+1), ∑ top ∈ (Finset.univ : Finset Bool), f (j,top) :=
      Finset.sum_product' _ _ (fun j top => f (j,top))
    _ = _ := Finset.sum_congr rfl fun j _ => by simp

/-- For the given computed mask tables and the same weighted score,
the actual regularized logarithmic derivative pays the original signed
logarithm sum. No new left abscissa or disk radius is selected. -/
theorem phi_budget_of_computed_score (q J H R N a : PTm n) (e : Fin n → ℕ) (leading δ : ℂ)
    (hq : 0 < termValue q e) (hN : 0 < termValue N e) (ha : termValue a e ≤ termValue N e)
    (hδ : ‖δ‖ ≤ 1)
    (hguard : naturalTerms.Holds (realGuard R J (leftNumerator N (reportHeightDivisions R) a)
      (meshDenominator N (reportHeightDivisions R)) one (safetyDenominator R)) e)
    (hpaid : termValue (inst2 (reportScoreBody mask chargeBody) a
      (reportScoreData J H R N chargeDenominator q (dataTable J R (radiusTable J R true) true)
        (dataTable J R (radiusTable J R false) false))) e ≤ termValue (reportBudget chargeBody J H R q) e) :
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => physicalRoot (entry R (num i)) J e
    let x := abscissa (termValue N e) (termValue a e)
    (∀ b ∈ bins (termValue J e),
      let center : ℂ := ⟨2,bottom b+1/2⟩
      (∀ z ∈ Metric.sphere center (63/32),
        ‖(splitPolynomial ids α leading).eval z‖ ≤ 200*(termValue q e : ℝ)*(b.1+8)^2) ∧
      (1/8 : ℝ) ≤ ‖(splitPolynomial ids α leading).eval center‖) →
    (∑ b ∈ bins (termValue J e), weight (termValue H e) b.1*
      (∫ t in bottom b..(bottom b+1), ‖phi ids α leading δ ⟨x,t⟩‖)) ≤
      2250*(∑ b ∈ bins (termValue J e), weight (termValue H e) b.1*
        Real.log (1600*(termValue q e : ℝ)*(b.1+8)^2)) := by
  intro ids α x hdisk
  let jMax := termValue J e
  let w := weight (termValue H e)
  let d (j : ℕ) := Real.log (1600*(termValue q e : ℝ)*(j+8)^2)
  let p (top : Bool) := dataTable J R (radiusTable J R top) top
  let E (j : ℕ) := (termValue (inst2 chargeBody (num j) q) e : ℝ)/termValue (chargeDenominator : PTm n) e
  let cost (b : ℕ × Bool) := chargedBinCost mask chargeBody J R N chargeDenominator q (p b.2) a b.1 b.2 e
  let P (b : ℕ × Bool) := picked mask R (entry (p b.2) (num b.1)) e
  let η := safetyRadius (termValue (length R) e)
  let M := reportHeightDivisions R
  have hM : 0 < termValue M e := by
    rw [(read_report_divisions R J zero zero e).2.1,horizontalDivisions]
    exact Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos _) _)
  have mesh := read_selected_mesh J N M a zero e hN hM
  have sep (i : ℕ) (hi : i ∈ ids) : η ≤ |x-(α i).re| := by
    have clear := read_report_real_guard R J (leftNumerator N M a) (meshDenominator N M) e mesh.1 hguard i
      (Finset.mem_range.1 hi)
    rw [mesh.2.1] at clear
    exact clear
  have binary (top : Bool) (j : ℕ) (hj : j ≤ jMax) (i : ℕ) (_hi : i < termValue (length R) e) :
      termValue (inst2 mask (num i) (entry (p top) (num j))) e = 0 ∨
        termValue (inst2 mask (num i) (entry (p top) (num j))) e = 1 :=
    (read_computed_bin_mask J R j i top e hj).2.1
  have charge (j : ℕ) : d j ≤ E j := by
    dsimp only [E]
    rw [StandardArithmetic.eval_eq e (charge_body_at q (num j))]
    simpa only [d,chargeDenominator,eval_numeral,Nat.cast_ofNat] using (read_common_charge q (num j) e hq).1
  have hcost (b : ℕ × Bool) (hb : b ∈ bins jMax) :
      (∫ t in bottom b..(bottom b+1), ‖phi ids α leading δ ⟨x,t⟩‖) ≤ cost b := by
    rcases b with ⟨j,top⟩
    have hj := Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_product.1 hb).1)
    let c : ℂ := ⟨2,bottom (j,top)+1/2⟩
    let v := entry (radiusTable J R top) (num j)
    let rho := radiusChoice (termValue (length R) e) (termValue v e)
    have radius := radius_between (read_computed_bin_mask J R j 0 top e hj).1
    have picked_read (i : ℕ) : i ∈ P (j,top) ↔ i ∈ ids ∧ ‖c-α i‖ < rho := by
      unfold P picked
      rw [Finset.mem_filter, (read_computed_bin_mask J R j i top e hj).2.2]
    have inside (i : ℕ) (hi : i ∈ P (j,top)) : ‖c-α i‖ ≤ rho := ((picked_read i).1 hi).2.le
    have outside (i : ℕ) (hi : i ∈ ids) (hnot : i ∉ P (j,top)) : rho ≤ ‖c-α i‖ :=
      le_of_not_gt fun hit => hnot ((picked_read i).2 ⟨hi,hit⟩)
    have binBound := integral_phi_le_binCost ids (P (j,top)) α leading δ c (termValue q e) j hq
      radius.1 radius.2 (fun i hi => ((picked_read i).1 hi).1) inside outside
      (hdisk (j,top) hb).1 (hdisk (j,top) hb).2 x (bottom (j,top)) (abscissa_mem hN ha) rfl rfl hδ
      (safetyRadius_pos _) sep
    exact binBound.trans (binCost_mono_charge (P (j,top)) α (bottom (j,top)) (d j) (E j) η x
      (safetyRadius_pos _) (charge j))
  have total := weighted_cost_le_original_charge mask q J H R N (p true) (p false) a e hq hN
    (binary true) (binary false) hpaid
  calc
    _ ≤ ∑ b ∈ bins jMax, w b.1*cost b :=
      Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hcost b hb) (weight_nonnegative _ _)
    _ = ∑ j ∈ Finset.range (jMax+1), w j*(cost (j,true)+cost (j,false)) := by
      rw [sum_signed_bins]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 2250*(2*∑ j ∈ Finset.range (jMax+1), w j*d j) := total
    _ = _ := by
      rw [sum_signed_bins,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftComputedPhiBudget
