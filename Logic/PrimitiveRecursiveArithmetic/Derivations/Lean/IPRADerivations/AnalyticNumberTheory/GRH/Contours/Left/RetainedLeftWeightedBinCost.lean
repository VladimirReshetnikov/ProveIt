import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftWeightedScoreReading

/-!
# The original weighted integral paid by a passing score

The score at a single marked abscissa pays the unit-bin integrals for
both signs. The charge enclosure is kept as a source hypothesis.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftWeightedBinCost

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open RetainedSelectedMeshSchedule (reportHeightDivisions)
open RetainedHorizontalPassingMark (valueRounding)
open RetainedRectangleRootSelection (physicalRoot)
open RetainedLeftPoleQuadrature (report_bin_cost_error)
open RetainedLeftMaskedBinReading (picked read_marked_pole_mask)
open RetainedLeftWeightedScore (reportScoreBody reportScoreData reportBudget)
open RetainedLeftWeightedScoreReading
  (scoreScale score_scale_positive binUpper read_report_score read_report_budget)
open OneSidedLeftMesh (abscissa binCost safetyRadius)
open QuarticTaylorContour (bottom weight)
open StandardGaussianFiniteFolds (eval_numeral)
open scoped BigOperators

variable {n : ℕ}

noncomputable def chargedBinCost (mask charge : PTm 2) (J R N C u p a : PTm n) (j : ℕ)
    (top : Bool) (e : Fin n → ℕ) : ℝ :=
  binCost (picked mask R (entry p (num j)) e)
    (fun r => physicalRoot (entry R (num r)) J e) (bottom (j,top))
    ((termValue (inst2 charge (num j) u) e : ℝ)/termValue C e)
    (safetyRadius (termValue (length R) e)) (abscissa (termValue N e) (termValue a e))

/-- At a single mark, the extra unit in the cleared score pays the
quadrature error on the literal signed bin. -/
theorem charged_bin_cost_le_upper (mask charge : PTm 2) (J R N C u p a : PTm n) (j : ℕ)
    (top : Bool) (e : Fin n → ℕ) (hN : 0 < termValue N e)
    (binary : ∀ r < termValue (length R) e,
      termValue (inst2 mask (num r) (entry p (num j))) e = 0 ∨
      termValue (inst2 mask (num r) (entry p (num j))) e = 1) :
    chargedBinCost mask charge J R N C u p a j top e ≤ binUpper mask charge J R N C u p a j top e := by
  let P := picked mask R (entry p (num j)) e
  have card : P.card ≤ termValue (length R) e := by
    classical
    unfold P picked
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  let E := (termValue (inst2 charge (num j) u) e : ℝ)/termValue C e
  have approx := (report_bin_cost_error J (num j) R N a top P e E hN card).1
  have fold := read_marked_pole_mask mask J (num j) R N (entry p (num j)) a top e binary
  have paid : (termValue (inst2 (RetainedLeftMaskedBinArea.markedPoleBody mask top) a
      (RetainedLeftMaskedBinArea.markedData J (num j) R N (entry p (num j)))) e : ℝ)/
      (termValue (reportHeightDivisions R) e*termValue (valueRounding R) e : ℝ) =
      (1/(termValue (reportHeightDivisions R) e : ℝ))*∑ i ∈ Finset.range (termValue (reportHeightDivisions R) e),
        ∑ r ∈ P, (termValue (RetainedLeftPoleGrid.poleAt J (num j) R N a (num i) (entry R (num r)) top) e : ℝ)/
          termValue (valueRounding R) e := by
    rw [fold]
    push_cast
    simp_rw [← Finset.sum_div]
    ring
  unfold chargedBinCost binUpper
  rw [paid]
  simpa only [eval_numeral, P, E] using (show
    binCost P (fun r => physicalRoot (entry R (num r)) J e) (bottom (termValue (num j) e,top)) E
      (safetyRadius (termValue (length R) e)) (abscissa (termValue N e) (termValue a e)) ≤
      850*E+3+(1/(termValue (reportHeightDivisions R) e : ℝ))*∑ i ∈ Finset.range (termValue (reportHeightDivisions R) e),
        ∑ r ∈ P, (termValue (RetainedLeftPoleGrid.poleAt J (num j) R N a (num i) (entry R (num r)) top) e : ℝ)/
          termValue (valueRounding R) e from by linarith [approx])

private theorem weight_nonnegative (H j : ℕ) : 0 ≤ weight H j := by
  unfold weight
  split
  · norm_num
  · split <;> positivity

/-- The shared marked score pays both weighted signed-bin integral sums. -/
theorem weighted_bin_cost_le_budget (mask charge : PTm 2) (J H R N C u pTop pBot a : PTm n)
    (e : Fin n → ℕ) (hN : 0 < termValue N e) (hC : 0 < termValue C e)
    (maskTop : ∀ j ≤ termValue J e, ∀ r < termValue (length R) e,
      termValue (inst2 mask (num r) (entry pTop (num j))) e = 0 ∨
      termValue (inst2 mask (num r) (entry pTop (num j))) e = 1)
    (maskBot : ∀ j ≤ termValue J e, ∀ r < termValue (length R) e,
      termValue (inst2 mask (num r) (entry pBot (num j))) e = 0 ∨
      termValue (inst2 mask (num r) (entry pBot (num j))) e = 1)
    (paid : termValue (inst2 (reportScoreBody mask charge) a (reportScoreData J H R N C u pTop pBot)) e ≤
      termValue (reportBudget charge J H R u) e) :
    (∑ j ∈ Finset.range (termValue J e+1), weight (termValue H e) j*
      (chargedBinCost mask charge J R N C u pTop a j true e+
        chargedBinCost mask charge J R N C u pBot a j false e)) ≤
      2000*(2*∑ j ∈ Finset.range (termValue J e+1),
        weight (termValue H e) j*((termValue (inst2 charge (num j) u) e : ℝ)/termValue C e)) := by
  have numeric : (termValue (inst2 (reportScoreBody mask charge) a (reportScoreData J H R N C u pTop pBot)) e : ℝ) ≤
      termValue (reportBudget charge J H R u) e := Nat.cast_le.mpr paid
  have normalized := div_le_div_of_nonneg_right numeric (score_scale_positive J R C e hC).le
  rw [read_report_score mask charge J H R N C u pTop pBot a e hC,
    read_report_budget charge J H R C u e hC] at normalized
  refine _root_.le_trans (Finset.sum_le_sum fun j hj => ?_) normalized
  have hi := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  have aTop := charged_bin_cost_le_upper mask charge J R N C u pTop a j true e hN (maskTop j hi)
  have aBot := charged_bin_cost_le_upper mask charge J R N C u pBot a j false e hN (maskBot j hi)
  exact mul_le_mul_of_nonneg_left (_root_.add_le_add aTop aBot) (weight_nonnegative _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftWeightedBinCost
