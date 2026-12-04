import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftMaskedBinArea
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardArithmetic

/-!
# Standard reading of the masked left-bin score

The natural fold at a marked abscissa is the literal sum of its rounded
unit-bin samples over the selected original occurrences.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 950000
set_option maxRecDepth 2400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftMaskedBinReading

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open StandardArithmetic (eval_sumF eval_inst2 holds_lt eval_mul)
open StandardGaussianFiniteFolds (eval_numeral)
open RetainedSelectedMeshSchedule (reportHeightDivisions)
open RetainedLeftPoleGrid (poleAt)
open RetainedLeftMaskedBinArea
  (sampleMatrix gridData markedData markedPoleBody marked_cell_at)
open scoped BigOperators

variable {n : ℕ}

theorem read_sumF_cells (A : PTm 2) (N z : PTm n) (e : Fin n → ℕ) :
    termValue (ap2 (sumF A) N z) e =
      ∑ i ∈ Finset.range (termValue N e), termValue (inst2 A (num i) z) e := by
  simp only [eval_sumF, eval_inst2, eval_numeral]

theorem read_marked_pole_weighted (mask : PTm 2) (J j R N p a : PTm n) (top : Bool) (e : Fin n → ℕ) :
    termValue (inst2 (markedPoleBody mask top) a (markedData J j R N p)) e =
      ∑ i ∈ Finset.range (termValue (reportHeightDivisions R) e),
        ∑ r ∈ Finset.range (termValue (length R) e),
          termValue (inst2 mask (num r) p) e *
            termValue (poleAt J j R N a (num i) (entry R (num r)) top) e := by
  let A := sampleMatrix mask top
  let Q := reportHeightDivisions R
  let x := gridData J j R N p
  let L := length R
  change termValue (inst2 (BlockSum.blkB (oB A)) a (pairT Q (pairT L x))) e = _
  rw [StandardArithmetic.eval_eq e (BlockSum.blk_at (oB A) a Q (pairT L x)), read_sumF_cells]
  apply Finset.sum_congr rfl
  intro i hi
  rw [StandardArithmetic.eval_eq e (inst2_offB_pair (oB A) (num i) (a*Q) (pairT L x)),
    StandardArithmetic.eval_eq e (oB_at A (a*Q+num i) L x), read_sumF_cells]
  apply Finset.sum_congr rfl
  intro r _
  have live : LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA.naturalTerms.Holds
      (lt (num i) Q) e := by
    apply (holds_lt _ _ e).2
    simpa only [eval_numeral] using Finset.mem_range.1 hi
  have read : [lt (num i) Q] ⊢[PRAAx]
      inst2 (rowB A) (num r) (pairT (a*Q+num i) x) ≐
        inst2 mask (num r) p*poleAt J j R N a (num i) (entry R (num r)) top := by
    rw [inst2_rowB]
    exact (congrInst3 A (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
      (marked_cell_at mask J j R N p a (num i) (num r) top Prf.hyp0)
  rw [StandardArithmetic.eval_eq_single e live read, eval_mul]

/-- The selected occurrences read from the literal mask bits. -/
noncomputable def picked (mask : PTm 2) (R p : PTm n) (e : Fin n → ℕ) : Finset ℕ :=
  (Finset.range (termValue (length R) e)).filter
    (fun r => termValue (inst2 mask (num r) p) e = 1)

theorem read_mask_count (mask : PTm 2) (R p : PTm n) (e : Fin n → ℕ)
    (binary : ∀ r < termValue (length R) e,
      termValue (inst2 mask (num r) p) e = 0 ∨ termValue (inst2 mask (num r) p) e = 1) :
    termValue (ap2 (sumF mask) (length R) p) e = (picked mask R p e).card := by
  classical
  rw [read_sumF_cells, picked, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro r hr
  rcases binary r (Finset.mem_range.1 hr) with h | h <;> simp [h]

theorem read_marked_pole_mask (mask : PTm 2) (J j R N p a : PTm n) (top : Bool) (e : Fin n → ℕ)
    (binary : ∀ r < termValue (length R) e,
      termValue (inst2 mask (num r) p) e = 0 ∨ termValue (inst2 mask (num r) p) e = 1) :
    termValue (inst2 (markedPoleBody mask top) a (markedData J j R N p)) e =
      ∑ i ∈ Finset.range (termValue (reportHeightDivisions R) e),
        ∑ r ∈ picked mask R p e,
          termValue (poleAt J j R N a (num i) (entry R (num r)) top) e := by
  classical
  simp only [read_marked_pole_weighted, picked, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl ?_)
  intro r hr
  rcases binary r (Finset.mem_range.1 hr) with h | h <;> simp [h]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftMaskedBinReading
