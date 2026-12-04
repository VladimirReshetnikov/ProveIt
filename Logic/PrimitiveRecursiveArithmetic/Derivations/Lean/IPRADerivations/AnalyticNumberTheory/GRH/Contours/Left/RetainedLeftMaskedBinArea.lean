import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftPoleArea
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftClearanceCount

/-!
# Masked pole score on the original left selection mesh

At each mark, the score sums the original signed unit-bin samples over
the selected occurrences. Exchange the flattened grid and occurrence
sums to pay each occurrence with its own checked area bound.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftMaskedBinArea

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions)
open RetainedHorizontalForbiddenHeight (subst_reportHeightDivisions)
open RetainedLeftClearanceCount (subst_reportLeftDivisions)
open RetainedHorizontalPassingMark (valueRounding)
open RetainedHorizontalCostBoxCount (subst_valueRounding)
open RetainedHorizontalCostGridBounds (mesh_positive)
open RetainedLeftPoleGrid (poleAt subst_poleAt)
open RetainedLeftPoleDyadicLayers (costData costMatrix subst_costData cost_matrix_at poleMass)
open RetainedLeftPoleArea (report_pole_grid_mass_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gridData (J j R N p : PTm n) : PTm n := pairT (pairT J j) (pairT (pairT R N) p)

ipra_subst gridData

def sampleMatrix (mask : PTm 2) (top : Bool) : PTm 3 :=
  let x := fstT (var 2)
  let y := sndT (var 2)
  let z := fstT y
  let R := fstT z
  let Q := reportHeightDivisions R
  inst2 mask (var 1) (sndT y)*
    poleAt (fstT x) (sndT x) R (sndT z) (quo (var 0) Q) (rem (var 0) Q) (entry R (var 1)) top

theorem sample_cell_at (mask : PTm 2) (J j R N p k r : PTm n) (top : Bool) :
    let Q := reportHeightDivisions R
    Γ ⊢[PRAAx] inst3 (sampleMatrix mask top) k r (gridData J j R N p) ≐
      inst2 mask r p*poleAt J j R N (quo k Q) (rem k Q) (entry R r) top := by
  intro Q
  simp only [sampleMatrix, inst3, PTm.subst_mul, subst_inst2, subst_poleAt, subst_fstT, subst_sndT,
    subst_entry, subst_reportHeightDivisions, quo, rem, subst_ap2, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have b := fst_pair (Γ := Γ) (pairT J j) (pairT (pairT R N) p)
  have c := snd_pair (Γ := Γ) (pairT J j) (pairT (pairT R N) p)
  refine congrMul (congrInst2 mask (.eqRefl r) c.sndE) ?_
  ipra_congr (poleAt (var 0) (var 1) (var 2) (var 3)
      (quo (var 4) (reportHeightDivisions (var 2))) (rem (var 4) (reportHeightDivisions (var 2)))
      (entry (var 2) (var 5)) top : PTm 6)
    with [b.fstE, b.sndE, c.fstE.fstE, c.fstE.sndE, .eqRefl k, .eqRefl r]
    using [gridData, subst_poleAt, subst_reportHeightDivisions, quo, rem, subst_ap2]

/-- At the block index of a literal ordinate sample, the exact quotient
and remainder read back its prescribed marked abscissa and ordinate. -/
theorem marked_cell_at (mask : PTm 2) (J j R N p a i r : PTm n) (top : Bool)
    (hi : Γ ⊢[PRAAx] lt i (reportHeightDivisions R)) :
    Γ ⊢[PRAAx] inst3 (sampleMatrix mask top) (a*reportHeightDivisions R+i) r (gridData J j R N p) ≐
      inst2 mask r p*poleAt J j R N a i (entry R r) top := by
  have qr := BlockSum.qr_block (Common.pos_of_one_le (mesh_positive R)) hi
    (i := a)
  refine (sample_cell_at mask J j R N p _ r top).eqTrans (congrMul (.eqRefl _) ?_)
  ipra_congr (poleAt (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) top : PTm 7)
    with [.eqRefl J, .eqRefl j, .eqRefl R, .eqRefl N, qr.andE₁, qr.andE₂, .eqRefl (entry R r)]
    using [subst_poleAt]

/-- The pole part of the score at a single mark, with the mask unchanged
across the grid. -/
def markedPoleBody (mask : PTm 2) (top : Bool) : PTm 2 :=
  BlockSum.blkB (oB (sampleMatrix mask top))

def markedData (J j R N p : PTm n) : PTm n :=
  pairT (reportHeightDivisions R) (pairT (length R) (gridData J j R N p))

ipra_subst markedData [subst_reportHeightDivisions, subst_length, subst_gridData]

def maskedPoleMass (mask : PTm 2) (J j R N p : PTm n) (top : Bool) : PTm n :=
  ap2 (sumF (markedPoleBody mask top)) (succ N) (markedData J j R N p)

private theorem column_mass (mask : PTm 2) (J j R N p r : PTm n) (top : Bool) :
    let H := succ N*reportHeightDivisions R
    Γ ⊢[PRAAx] inst2 (pB (sampleMatrix mask top)) r (pairT H (gridData J j R N p)) ≐
      inst2 mask r p*poleMass J j R N (entry R r) top := by
  intro H
  let x := gridData J j R N p
  let Q := reportHeightDivisions R
  let y := costData J j R N (entry R r)
  let A := sampleMatrix mask top
  let B := BlockSum.flatB (costMatrix top)
  refine (pB_at A r H x).eqTrans ?_
  refine (sum_scale_bounded (colB A) B H (inst2 mask r p) (pairT Q y) (pairT r x)
    (.allI (.impI ?_))).eqTrans (congrMul (.eqRefl _) (BlockSum.flatten (costMatrix top) (m := succ N)
      (N := Q) (x := y) (Common.pos_of_one_le (mesh_positive R))))
  let s (u : PTm n) := Syn.shift u
  let Δ := lt (var 0) (s H) :: Γ.map Fm.shift
  let X := gridData (s J) (s j) (s R) (s N) (s p)
  let Y := costData (s J) (s j) (s R) (s N) (entry (s R) (s r))
  let Q' := reportHeightDivisions (s R)
  have cost := (BlockSum.flat_at (Γ := Δ) (costMatrix top) (var 0) Q' Y).eqTrans
    (cost_matrix_at (s J) (s j) (s R) (s N) (quo (var 0) Q') (rem (var 0) Q') (entry (s R) (s r)) top)
  have left : Δ ⊢[PRAAx] inst2 (colB A) (var 0) (pairT (s r) X) ≐
      inst2 mask (s r) (s p)*
        poleAt (s J) (s j) (s R) (s N) (quo (var 0) Q') (rem (var 0) Q') (entry (s R) (s r)) top := by
    rw [inst2_colB]
    exact (congrInst3 A (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans
      (sample_cell_at mask (s J) (s j) (s R) (s N) (s p) (var 0) (s r) top)
  simpa only [Δ, s, A, B, Q, Q', x, y, X, Y, Syn.shift, subst_pairT, subst_gridData,
    subst_costData, subst_reportHeightDivisions, subst_entry, subst_inst2] using
    left.eqTrans (congrMul (.eqRefl _) cost.eqSymm)

private def capBody (mask : PTm 2) : PTm 2 := fstT (var 1)*inst2 mask (var 0) (sndT (var 1))

private theorem cap_at (mask : PTm 2) (i C p : PTm n) :
    Γ ⊢[PRAAx] inst2 (capBody mask) i (pairT C p) ≐ C*inst2 mask i p := by
  have e : inst2 (capBody mask) i (pairT C p) =
      fstT (pairT C p)*inst2 mask i (sndT (pairT C p)) := by
    change Syn.subst ![i, pairT C p] (fstT (var 1)*inst2 mask (var 0) (sndT (var 1))) = _
    simp only [PTm.subst_mul, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [e]
  exact congrMul (fst_pair C p) (congrInst2 mask (.eqRefl _) (snd_pair C p))

/-- The entire marked-grid score pays each included root once, with its
own per-root area allowance. The actual mask count is the sum of the
same occurrence bits used in the sample fold. -/
theorem masked_report_pole_mass_le (mask : PTm 2) (J j R y h p : PTm n) (top : Bool) :
    let N := reportLeftDivisions R J y h
    Γ ⊢[PRAAx] le (maskedPoleMass mask J j R N p top)
      ((num 21*(succ N*reportHeightDivisions R*valueRounding R))*ap2 (sumF mask) (length R) p) := by
  intro N
  let A := sampleMatrix mask top
  let Q := reportHeightDivisions R
  let L := length R
  let H := succ N*Q
  let x := gridData J j R N p
  let C := num 21*(succ N*Q*valueRounding R)
  have order : Γ ⊢[PRAAx] maskedPoleMass mask J j R N p top ≐
      ap2 (sumF (pB A)) L (pairT H x) :=
    (BlockSum.block_sum (oB A) (succ N) Q (pairT L x)).eqSymm.eqTrans (fubini A H L x)
  have cap : Γ ⊢[PRAAx] ap2 (sumF (capBody mask)) L (pairT C p) ≐ C*ap2 (sumF mask) L p := by
    refine sum_scale_bounded (capBody mask) mask L C p (pairT C p) (.allI (.impI ?_))
    simpa only [Syn.shift, subst_pairT] using cap_at mask (var 0) (Syn.shift C) (Syn.shift p)
  refine le_congr order.eqSymm cap (sum_le_params (pB A) (capBody mask)
    (pairT H x) (pairT C p) L (.allI (.impI ?_)))
  let s (u : PTm n) := Syn.shift u
  let Δ := lt (var 0) (s L) :: Γ.map Fm.shift
  let N' := reportLeftDivisions (s R) (s J) (s y) (s h)
  let C' := num 21*(succ N'*reportHeightDivisions (s R)*valueRounding (s R))
  have paid := report_pole_grid_mass_le (Γ := Δ) (s J) (s j) (s R) (s y) (s h) (entry (s R) (var 0)) top
  have left := column_mass (Γ := Δ) mask (s J) (s j) (s R) N' (s p) (var 0) top
  have right := (mul_comm (inst2 mask (var 0) (s p)) C').eqTrans
    ((cap_at (Γ := Δ) mask (var 0) C' (s p)).eqSymm)
  simpa only [A, Q, H, x, C, C', N, N', Δ, s, Syn.shift, subst_pairT, subst_gridData,
    subst_reportLeftDivisions, subst_reportHeightDivisions, subst_valueRounding,
    PTm.subst_mul, PTm.subst_num, PTm.subst_succ] using
    le_congr left.eqSymm right (mul_le_mul_left (inst2 mask (var 0) (s p)) paid)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftMaskedBinArea
