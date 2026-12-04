import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithBasisPrefix
import IPRADerivations.Foundations.RuntimePermutationInsertion

/-! Reinsert the actual emitted basis row at its original pivot
position before applying the inverse arithmetic row coefficients. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBasisInsertion

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot slot_bound slot_different)
open LeanProofs.IPRA.Foundations.RuntimePermutationInsertion
  (compressed subst_compressed inverse_after_skip inverse_before_skip)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthSmithBasisPrefix (deleteBasisRow delete_basis_row_at)

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def insertRowValue (B row r i : PTm k) : PTm k :=
  sel (eqb i r) row (entry B (compressed r i))
ipra_subst insertRowValue [sel, subst_eqb, subst_entry, subst_compressed]

private def insertBody : PTm 2 :=
  let data := var 1
  insertRowValue (fstT data) (fstT (sndT data)) (sndT (sndT data)) (var 0)

/-- Insert a row at the same addressed pivot without changing the
original ambient column entries of any other row. -/
def insertBasisRow (B row m r : PTm k) : PTm k :=
  sequence insertBody (succ m) (pairT B (pairT row r))
ipra_subst insertBasisRow [subst_sequence, subst_pairT, ConciseIPRA.PTm.subst_succ]

private theorem insert_basis_row_at (B row m r i : PTm k) (live : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] entry (insertBasisRow B row m r) i ≐ insertRowValue B row r i := by
  refine (sequence_decode insertBody live).eqTrans ?_
  simp only [insertBody, inst2, subst_insertRowValue, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let data := pairT B (pairT row r)
  have rest := snd_pair (Γ := Γ) B (pairT row r)
  change Γ ⊢[PRAAx] insertRowValue (fstT data) (fstT (sndT data)) (sndT (sndT data)) i ≐ insertRowValue B row r i
  ipra_congr (insertRowValue (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair B (pairT row r), rest.fstE, rest.sndE, .eqRefl i]

/-- The emitted row is recovered exactly at the pivot address. -/
theorem insert_basis_row_pivot (B row m r : PTm k) (live : Γ ⊢[PRAAx] lt r (succ m)) :
    Γ ⊢[PRAAx] entry (insertBasisRow B row m r) r ≐ row :=
  (insert_basis_row_at B row m r r live).eqTrans (sel_one (eqb_of_eq (.eqRefl r)))

/-- Every surviving row is read at the expected compressed index. -/
theorem insert_basis_row_other (B row m r i : PTm k)
    (live : Γ ⊢[PRAAx] lt i (succ m)) (other : Γ ⊢[PRAAx] neg (i ≐ r)) :
    Γ ⊢[PRAAx] entry (insertBasisRow B row m r) i ≐ entry B (compressed r i) :=
  (insert_basis_row_at B row m r i live).eqTrans (sel_zero (eqb_of_ne other))

/-- Reading past the reinserted row recovers the exact residual row. -/
theorem insert_basis_row_slot (B row m r i : PTm k) (live : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (insertBasisRow B row m r) (slot r i) ≐ entry B i :=
  (insert_basis_row_other B row m r (slot r i) (slot_bound m r i live) (slot_different r i)).eqTrans
    (entry_congr (.eqRefl B) (inverse_after_skip r i))

/-- Reinserting the actual pivot row after its ordered deletion
recovers every original ambient coefficient vector. -/
theorem insert_deleted_basis_row_at (B m n r i j : PTm k)
    (pivot : Γ ⊢[PRAAx] lt r (succ m)) (hi : Γ ⊢[PRAAx] lt i (succ m)) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] cell (insertBasisRow (deleteBasisRow B m n r) (entry B r) m r) i j ≐ cell B i j := by
  let D := deleteBasisRow B m n r
  let X := insertBasisRow D (entry B r) m r
  refine .orE (eq_or_ne i r) ?_ ?_
  · have same : (i ≐ r) :: Γ ⊢[PRAAx] i ≐ r := Prf.hyp0
    have insert := (entry_congr (.eqRefl X) same).eqTrans (insert_basis_row_pivot D (entry B r) m r pivot.wk)
    exact entry_congr (insert.eqTrans (entry_congr (.eqRefl B) same.eqSymm)) (.eqRefl j)
  · let Δ := neg (i ≐ r) :: Γ
    have other : Δ ⊢[PRAAx] neg (i ≐ r) := Prf.hyp0
    have read := insert_basis_row_other D (entry B r) m r i hi.wk other
    have inv := inverse_before_skip m r i pivot.wk hi.wk other
    exact (entry_congr read (.eqRefl j)).eqTrans
      ((delete_basis_row_at B m n r (compressed r i) j inv.andE₁ hj.wk).eqTrans
        (entry_congr (entry_congr (.eqRefl B) inv.andE₂) (.eqRefl j)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBasisInsertion
