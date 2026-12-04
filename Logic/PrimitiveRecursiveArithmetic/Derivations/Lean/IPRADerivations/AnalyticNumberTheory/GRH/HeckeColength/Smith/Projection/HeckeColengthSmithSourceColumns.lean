import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithBasisPrefix

/-! Carry original selected-column addresses through the same ordered
deletions as the actual packed Smith program. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithSourceColumns

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot subst_slot)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthSmithBasisPrefix (smithBasisPivotColumn subst_smithBasisPivotColumn)
open HeckeColengthSmithElimination (smithElimination subst_smithElimination smithStateField subst_smithStateField)

set_option autoImplicit false
set_option maxHeartbeats 840000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def deleteBody : PTm 2 := entry (fstT (var 1)) (slot (sndT (var 1)) (var 0))

/-- Carry the original column address of each surviving active slot. -/
def smithColumnAdvance (P p H state previous : PTm k) : PTm k :=
  let c := smithBasisPivotColumn P p H state
  sequence deleteBody (pred (smithStateField state 1)) (pairT previous c)
ipra_subst smithColumnAdvance [subst_sequence, subst_smithStateField,
  subst_smithBasisPivotColumn, PTm.subst_pred, subst_pairT]

/-- Every retained column address follows the same ordered deletion. -/
theorem smith_column_advance_at (P p H state previous j : PTm k)
    (live : Γ ⊢[PRAAx] lt j (pred (smithStateField state 1))) :
    Γ ⊢[PRAAx] entry (smithColumnAdvance P p H state previous) j ≐
      entry previous (slot (smithBasisPivotColumn P p H state) j) := by
  let c := smithBasisPivotColumn P p H state
  refine (sequence_decode deleteBody live).eqTrans ?_
  simp only [deleteBody, inst2, subst_entry, subst_slot, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (entry (var 0) (slot (var 1) (var 2)) : PTm 3)
    with [fst_pair previous c, snd_pair previous c, .eqRefl j]

private def inputData (P C p H A n U : PTm k) : PTm k := pairVector 6 ![P,C,p,H,A,n,U]
ipra_subst inputData [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 7) : PTm k := pairVectorField 6 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 7) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 6 x i

private theorem field_at (P C p H A n U : PTm k) (i : Fin 7) :
    Γ ⊢[PRAAx] field (inputData P C p H A n U) i ≐ ![P,C,p,H,A,n,U] i :=
  pairVectorField_eq 6 ![P,C,p,H,A,n,U] (.eqRefl _) i

private def firstColumns (n : PTm k) : PTm k := sequence (var 0 : PTm 2) n zero
ipra_subst firstColumns [subst_sequence, ConciseIPRA.PTm.subst_zero]

private def prefixBase : PTm 1 := firstColumns (field (var 0) 5)

private def prefixStep : PTm 3 :=
  let z := var 2
  let P := field z 0
  let p := field z 2
  let H := field z 3
  let source := smithElimination P (field z 1) p H (field z 4) (field z 5) (field z 6) (var 0)
  smithColumnAdvance P p H source (var 1)

/-- The current active source-column addresses in their original order. -/
def smithColumnPrefix (P C p H A n U N : PTm k) : PTm k :=
  ap2 (rec2 prefixBase prefixStep) N (inputData P C p H A n U)
ipra_subst smithColumnPrefix [subst_ap2, subst_inputData]

/-- Before elimination, a live column address is its own original index. -/
theorem smith_column_prefix_zero_at (P C p H A n U j : PTm k) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] entry (smithColumnPrefix P C p H A n U zero) j ≐ j := by
  have start : Γ ⊢[PRAAx] smithColumnPrefix P C p H A n U zero ≐ firstColumns n := by
    refine (rec2_zero prefixBase prefixStep (inputData P C p H A n U)).eqTrans ?_
    simp only [prefixBase, subst_firstColumns, subst_field, Syn.subst_var, Matrix.cons_val_zero]
    ipra_congr (firstColumns (var 0) : PTm 1) with [field_at P C p H A n U 5]
  refine (entry_congr start (.eqRefl j)).eqTrans ?_
  simpa only [firstColumns, inst2, Syn.subst_var, Matrix.cons_val_zero] using (sequence_decode (var 0 : PTm 2) hj (x := zero))

theorem smith_column_prefix_succ (P C p H A n U i : PTm k) :
    Γ ⊢[PRAAx] smithColumnPrefix P C p H A n U (succ i) ≐
      smithColumnAdvance P p H (smithElimination P C p H A n U i) (smithColumnPrefix P C p H A n U i) := by
  refine (rec2_succ prefixBase prefixStep i (inputData P C p H A n U)).eqTrans ?_
  simp only [prefixStep, subst_smithColumnAdvance, subst_smithElimination, subst_field, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let z := inputData P C p H A n U
  let B := smithColumnPrefix P C p H A n U i
  change Γ ⊢[PRAAx] smithColumnAdvance (field z 0) (field z 2) (field z 3)
    (smithElimination (field z 0) (field z 1) (field z 2) (field z 3) (field z 4) (field z 5) (field z 6) i) B ≐
      smithColumnAdvance P p H (smithElimination P C p H A n U i) B
  ipra_congr (smithColumnAdvance (var 0) (var 2) (var 3)
    (smithElimination (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)) (var 8) : PTm 9)
    with [field_at P C p H A n U 0, field_at P C p H A n U 1, field_at P C p H A n U 2,
      field_at P C p H A n U 3, field_at P C p H A n U 4, field_at P C p H A n U 5,
      field_at P C p H A n U 6, .eqRefl i, .eqRefl B]

/-- The original column selected by the current pivot. -/
def smithEmittedColumn (P C p H A n U i : PTm k) : PTm k :=
  let state := smithElimination P C p H A n U i
  entry (smithColumnPrefix P C p H A n U i) (smithBasisPivotColumn P p H state)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithSourceColumns
