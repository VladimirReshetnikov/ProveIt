import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftWeightedScore
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftMaskedBinReading
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftPoleQuadrature

/-!
# The weighted score at an actual report mark

Read the natural folded score and budget at the common positive scale.
Each sign then has the original report weight and the literal rounded
unit-bin score, with its quadrature allowance already included.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1250000
set_option maxRecDepth 2800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftWeightedScoreReading

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open RetainedSelectedMeshSchedule (reportHeightDivisions)
open RetainedHorizontalPassingMark (valueRounding)
open RetainedHorizontalCostGridBounds (mesh_positive)
open RetainedLeftBinWeights (weightDenominator weightNumerator weight_denominator_positive read_weight)
open RetainedLeftWeightedScore
  (binScore matrixData scoreMatrix signedData score_cell_at reportScoreBody reportScoreData reportBudget
   weightedChargeBody weightedChargeMass weighted_charge_at)
open RetainedLeftMaskedBinReading (read_sumF_cells)
open RetainedLeftMaskedBinArea (markedPoleBody markedData)
open StandardArithmetic (eval_add eval_mul eval_succ holds_le)
open StandardGaussianFiniteFolds (eval_numeral)
open QuarticTaylorContour (weight)
open scoped BigOperators

variable {n : ℕ}

noncomputable def scoreScale (J R C : PTm n) (e : Fin n → ℕ) : ℝ :=
  (termValue (weightDenominator J) e : ℝ)*termValue C e*
    (termValue (reportHeightDivisions R) e*termValue (valueRounding R) e : ℝ)

private theorem denominator_pos (J : PTm n) (e : Fin n → ℕ) :
    (0 : ℝ) < termValue (weightDenominator J) e := by
  exact Nat.cast_pos.mpr ((holds_le one _ e).1
    (naturalTerms_sound (weight_denominator_positive (Γ := []) J) e (by simp)))

private theorem height_pos (R : PTm n) (e : Fin n → ℕ) :
    (0 : ℝ) < termValue (reportHeightDivisions R) e := by
  exact Nat.cast_pos.mpr ((holds_le one _ e).1
    (naturalTerms_sound (mesh_positive (Γ := []) R) e (by simp)))

private theorem rounding_pos (R : PTm n) (e : Fin n → ℕ) :
    (0 : ℝ) < termValue (valueRounding R) e := by
  apply Nat.cast_pos.mpr
  simp only [valueRounding, eval_succ]
  exact Nat.succ_pos _

theorem score_scale_positive (J R C : PTm n) (e : Fin n → ℕ) (hC : 0 < termValue C e) :
    0 < scoreScale J R C e :=
  mul_pos (mul_pos (denominator_pos J e) (Nat.cast_pos.mpr hC))
    (mul_pos (height_pos R e) (rounding_pos R e))

noncomputable def binUpper (mask charge : PTm 2) (J R N C u p a : PTm n) (j : ℕ) (top : Bool)
    (e : Fin n → ℕ) : ℝ :=
  850*((termValue (inst2 charge (num j) u) e : ℝ)/termValue C e)+3+
    (termValue (inst2 (markedPoleBody mask top) a (markedData J (num j) R N (entry p (num j)))) e : ℝ)/
      (termValue (reportHeightDivisions R) e*termValue (valueRounding R) e : ℝ)

private theorem normalize_bin (w D C Q W E P : ℝ)
    (d : D ≠ 0) (c : C ≠ 0) (q : Q ≠ 0) (r : W ≠ 0) :
    w*((850*E+3*C)*Q*W+C*P)/(D*C*(Q*W)) =
      (w/D)*(850*(E/C)+3+P/(Q*W)) := by
  field_simp [d, c, q, r]

private theorem normalize_budget (M D C Q W : ℝ)
    (d : D ≠ 0) (c : C ≠ 0) (q : Q ≠ 0) (r : W ≠ 0) :
    2000*(Q*W)*(M+M)/(D*C*(Q*W)) = 2000*(2*(M/(D*C))) := by
  field_simp [d, c, q, r]
  ring

private theorem read_bin_score (mask charge : PTm 2) (J H R N C u p a : PTm n)
    (j : ℕ) (top : Bool) (e : Fin n → ℕ) (hi : j ≤ termValue J e) (hC : 0 < termValue C e) :
    (termValue (binScore mask charge J H R N C u p a (num j) top) e : ℝ)/scoreScale J R C e =
      weight (termValue H e) j*binUpper mask charge J R N C u p a j top e := by
  have read := read_weight J H (num j) e (by simpa only [eval_numeral] using hi)
  rw [eval_numeral] at read
  rw [← read]
  simp only [binScore, scoreScale, binUpper, eval_mul, eval_add, eval_numeral,
    Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  exact normalize_bin _ _ _ _ _ _ _
    (denominator_pos J e).ne' (Nat.cast_pos.mpr hC : (0 : ℝ) < termValue C e).ne'
    (height_pos R e).ne' (rounding_pos R e).ne'

private theorem read_signed_score_nat (mask charge : PTm 2) (J H R N C u p a : PTm n)
    (top : Bool) (e : Fin n → ℕ) :
    termValue (inst2 (oB (scoreMatrix mask charge top)) a (signedData J H R N C u p)) e =
      ∑ j ∈ Finset.range (termValue J e+1), termValue (binScore mask charge J H R N C u p a (num j) top) e := by
  change termValue (inst2 (oB (scoreMatrix mask charge top)) a
    (pairT (succ J) (matrixData J H R N C u p))) e = _
  rw [StandardArithmetic.eval_eq e
    (oB_at (scoreMatrix mask charge top) a (succ J) (matrixData J H R N C u p)),
    read_sumF_cells, eval_succ]
  refine Finset.sum_congr rfl ?_
  intro j _
  apply StandardArithmetic.eval_eq e
  rw [inst2_rowB]
  exact (congrInst3 _ (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
    (score_cell_at mask charge J H R N C u p a (num j) top)

theorem read_report_score (mask charge : PTm 2) (J H R N C u pTop pBot a : PTm n)
    (e : Fin n → ℕ) (hC : 0 < termValue C e) :
    (termValue (inst2 (reportScoreBody mask charge) a (reportScoreData J H R N C u pTop pBot)) e : ℝ)/
      scoreScale J R C e =
      ∑ j ∈ Finset.range (termValue J e+1),
        weight (termValue H e) j *
          (binUpper mask charge J R N C u pTop a j true e+binUpper mask charge J R N C u pBot a j false e) := by
  have pair := PairedSum.mix_at (Γ := []) (oB (scoreMatrix mask charge true))
    (oB (scoreMatrix mask charge false)) a (signedData J H R N C u pTop) (signedData J H R N C u pBot)
  change (termValue (inst2 (PairedSum.mixB (oB (scoreMatrix mask charge true))
    (oB (scoreMatrix mask charge false))) a
    (pairT (signedData J H R N C u pTop) (signedData J H R N C u pBot))) e : ℝ)/scoreScale J R C e = _
  rw [StandardArithmetic.eval_eq e pair, eval_add, read_signed_score_nat, read_signed_score_nat]
  push_cast
  rw [add_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hi := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  rw [read_bin_score mask charge J H R N C u pTop a j true e hi hC,
    read_bin_score mask charge J H R N C u pBot a j false e hi hC]
  ring

private theorem read_charge_nat (charge : PTm 2) (J H u : PTm n) (e : Fin n → ℕ) :
    termValue (weightedChargeMass charge J H u) e =
      ∑ j ∈ Finset.range (termValue J e+1),
        termValue (weightNumerator J H (num j)) e * termValue (inst2 charge (num j) u) e := by
  rw [weightedChargeMass, read_sumF_cells, eval_succ]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [StandardArithmetic.eval_eq e (weighted_charge_at charge J H u (num j)), eval_mul]

theorem read_report_budget (charge : PTm 2) (J H R C u : PTm n)
    (e : Fin n → ℕ) (hC : 0 < termValue C e) :
    (termValue (reportBudget charge J H R u) e : ℝ)/scoreScale J R C e =
      2000*(2*∑ j ∈ Finset.range (termValue J e+1),
        weight (termValue H e) j*((termValue (inst2 charge (num j) u) e : ℝ)/termValue C e)) := by
  let m := (termValue (weightedChargeMass charge J H u) e : ℝ)
  let D := (termValue (weightDenominator J) e : ℝ)
  let c := (termValue C e : ℝ)
  have hm : m/(D*c) =
      ∑ j ∈ Finset.range (termValue J e+1),
        weight (termValue H e) j*((termValue (inst2 charge (num j) u) e : ℝ)/c) := by
    dsimp only [m]
    rw [read_charge_nat]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have read := read_weight J H (num j) e
      (by simpa only [eval_numeral] using Nat.le_of_lt_succ (Finset.mem_range.1 hj))
    rw [eval_numeral] at read
    rw [← read]
    dsimp only [D, c]
    ring
  rw [← hm]
  simp only [reportBudget, scoreScale, eval_mul, eval_add, eval_numeral, Nat.cast_mul,
    Nat.cast_add, Nat.cast_ofNat]
  dsimp only [m, D, c]
  exact normalize_budget _ _ _ _ _
    (denominator_pos J e).ne' (Nat.cast_pos.mpr hC : (0 : ℝ) < termValue C e).ne'
    (height_pos R e).ne' (rounding_pos R e).ne'

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftWeightedScoreReading
