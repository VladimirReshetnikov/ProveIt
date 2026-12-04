import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftCommonCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftWeightedBinCost

/-!
# Passing left mark with the original logarithm charge

Native per-bin disk count bounds imply the common-scale search
certificate. The actual standard-model integrals paid by that score
fit within the original logarithm budget for both signs.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftOriginalChargeBudget

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open RetainedHorizontalReportCharge (denominator upperNumerator)
open RetainedSelectedMeshSchedule (reportLeftDivisions reportHeightDivisions safetyDenominator)
open RetainedRectangleRootSelection (leftNumerator meshDenominator)
open RetainedVerticalContourClearance (realGuard)
open RetainedLeftCommonCharge (chargeBody chargeDenominator charge_body_at bin_caps_of_native_count read_common_charge)
open RetainedLeftWeightedScore
  (reportScoreBody reportScoreData reportBudget find_weighted_mark_of_bin_caps)
open RetainedLeftMarkAggregate (findMark)
open RetainedLeftWeightedBinCost (chargedBinCost weighted_bin_cost_le_budget)
open StandardGaussianFiniteFolds (eval_numeral)
open QuarticTaylorContour (weight)
open scoped BigOperators

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact native disk count premise for every live absolute bin
index, using its original logarithm enclosure. -/
def nativeCountCaps (mask : PTm 2) (q J R p : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift J)) ⟶ le
    (denominator (Syn.shift q) (var 0) (num 16)*
      ap2 (sumF mask) (length (Syn.shift R)) (entry (Syn.shift p) (var 0)))
    (num 45*upperNumerator (Syn.shift q) (var 0) (num 16)))

/-- One actual left mark passes both the original guard and the weighted
rounded score, from the source count bounds for the two signs. -/
theorem find_mark_of_native_count_caps (mask : PTm 2) (q J H R y h pTop pBot : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (top : Γ ⊢[PRAAx] nativeCountCaps mask q J R pTop)
    (bot : Γ ⊢[PRAAx] nativeCountCaps mask q J R pBot) :
    let N := reportLeftDivisions R J y h
    let A := reportScoreBody mask chargeBody
    let x := reportScoreData J H R N chargeDenominator q pTop pBot
    let B := reportBudget chargeBody J H R q
    let a := findMark A x J R N B
    Γ ⊢[PRAAx] le a N ⋏ (realGuard R J (leftNumerator N (reportHeightDivisions R) a)
      (meshDenominator N (reportHeightDivisions R)) one (safetyDenominator R) ⋏ le (inst2 A a x) B) :=
  find_weighted_mark_of_bin_caps mask chargeBody J H R y h chargeDenominator q pTop pBot
    (bin_caps_of_native_count mask q J R pTop hq top) (bin_caps_of_native_count mask q J R pBot hq bot)

private theorem charge_at (q : PTm n) (j : ℕ) (e : Fin n → ℕ) (hq : 0 < termValue q e) :
    (termValue (inst2 chargeBody (num j) q) e : ℝ)/termValue (chargeDenominator : PTm n) e ≤
      (9/8)*Real.log (1600*(termValue q e : ℝ)*((j : ℝ)+8)^2) := by
  rw [StandardArithmetic.eval_eq e (charge_body_at q (num j))]
  simpa only [chargeDenominator, eval_numeral, Nat.cast_ofNat] using (read_common_charge q (num j) e hq).2.2

private theorem weight_nonnegative (H j : ℕ) : 0 ≤ weight H j := by
  unfold weight
  split
  · norm_num
  · split <;> positivity

/-- The weighted integrals at the same marked abscissa pay at most 2250
times the original logarithm sum over both signed bins. -/
theorem weighted_cost_le_original_charge (mask : PTm 2) (q J H R N pTop pBot a : PTm n)
    (e : Fin n → ℕ) (hq : 0 < termValue q e) (hN : 0 < termValue N e)
    (maskTop : ∀ j ≤ termValue J e, ∀ r < termValue (length R) e,
      termValue (inst2 mask (num r) (entry pTop (num j))) e = 0 ∨
      termValue (inst2 mask (num r) (entry pTop (num j))) e = 1)
    (maskBot : ∀ j ≤ termValue J e, ∀ r < termValue (length R) e,
      termValue (inst2 mask (num r) (entry pBot (num j))) e = 0 ∨
      termValue (inst2 mask (num r) (entry pBot (num j))) e = 1)
    (paid : termValue (inst2 (reportScoreBody mask chargeBody) a
      (reportScoreData J H R N chargeDenominator q pTop pBot)) e ≤ termValue (reportBudget chargeBody J H R q) e) :
    (∑ j ∈ Finset.range (termValue J e+1), weight (termValue H e) j*
      (chargedBinCost mask chargeBody J R N chargeDenominator q pTop a j true e+
        chargedBinCost mask chargeBody J R N chargeDenominator q pBot a j false e)) ≤
      2250*(2*∑ j ∈ Finset.range (termValue J e+1), weight (termValue H e) j*
        Real.log (1600*(termValue q e : ℝ)*((j : ℝ)+8)^2)) := by
  have den : 0 < termValue (chargeDenominator : PTm n) e := by
    rw [chargeDenominator, eval_numeral]
    decide
  have h := weighted_bin_cost_le_budget mask chargeBody J H R N chargeDenominator q pTop pBot a e hN den
    maskTop maskBot paid
  refine _root_.le_trans h ?_
  let d (j : ℕ) := Real.log (1600*(termValue q e : ℝ)*((j : ℝ)+8)^2)
  let U (j : ℕ) := (termValue (inst2 chargeBody (num j) q) e : ℝ)/termValue (chargeDenominator : PTm n) e
  have smaller : (∑ j ∈ Finset.range (termValue J e+1), weight (termValue H e) j*U j) ≤
      (9/8)*(∑ j ∈ Finset.range (termValue J e+1), weight (termValue H e) j*d j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    exact (mul_le_mul_of_nonneg_left (charge_at q j e hq) (weight_nonnegative _ _)).trans_eq (by
      change weight (termValue H e) j*((9/8)*d j) = _
      ring)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left smaller (by norm_num : (0 : ℝ) ≤ 2))
    (by norm_num : (0 : ℝ) ≤ 2000)).trans_eq (by ring)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftOriginalChargeBudget
