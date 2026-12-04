import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueRowLayout
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueAlgebra
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantLastRowProduct

/-!
# The ordered residue minor at any chosen row and column

Move the deleted row to the end and then take the original last-row
minor. Its packed table is exactly the ordered deletion from the
original rows and columns.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueOrderedMinor

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde
  (table subst_table table_lookup table_row row subst_row)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantLastRowProduct (minorTable minorBody minor_lookup cell_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot subst_slot slot_bound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueRowMovement (moveResidueRow)
open HeckeColengthResidueRowLayout (moved_residue_other_row)

set_option autoImplicit false
set_option maxHeartbeats 550000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def deletionCellBody : PTm 3 :=
  let x := var 2
  cell (fstT x) (slot (fstT (sndT x)) (var 0)) (slot (sndT (sndT x)) (var 1))

/-- Delete one row and one column in the original order. -/
def orderedResidueMinor (A m p c : PTm k) : PTm k :=
  table deletionCellBody m m (pairT A (pairT p c))

ipra_subst orderedResidueMinor [subst_table, subst_pairT]

/-- Read a live cell of that exact packed deletion table. -/
theorem ordered_residue_minor_cell_at (A m p c i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (orderedResidueMinor A m p c) i j ≐ cell A (slot p i) (slot c j) := by
  refine (table_lookup deletionCellBody m m (pairT A (pairT p c)) i j hi hj).eqTrans ?_
  simp only [deletionCellBody, subst_cell, subst_slot, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  have indices := snd_pair (Γ := Γ) A (pairT p c)
  ipra_congr (cell (var 0) (slot (var 1) (var 2)) (slot (var 3) (var 4)) : PTm 5)
    with [fst_pair A (pairT p c), indices.fstE, .eqRefl i, indices.sndE, .eqRefl j]

private theorem tables_eq_of_cells (f g : PTm 3) (m x y : PTm k)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
        cell (Syn.shift (Syn.shift (table f m m x))) (var 1) (var 0) ≐
          cell (Syn.shift (Syn.shift (table g m m y))) (var 1) (var 0)))) :
    Γ ⊢[PRAAx] table f m m x ≐ table g m m y := by
  refine packed_vectors_eq_of_entries m _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let m' := Syn.shift m
  let x' := Syn.shift x
  let y' := Syn.shift y
  let i : PTm (k+1) := var 0
  let Δ := lt i m' :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i m' := Prf.hyp0
  have equal : Δ ⊢[PRAAx] row f m' x' i ≐ row g m' y' i := by
    refine packed_vectors_eq_of_entries m' _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
    let m'' := Syn.shift m'
    let x'' := Syn.shift x'
    let y'' := Syn.shift y'
    let i' := Syn.shift i
    let j : PTm (k+2) := var 0
    let Λ := lt j m'' :: Δ.map Fm.shift
    have liveI : Λ ⊢[PRAAx] lt i' m'' := (Order.shift_lt hi).wk
    have left := table_row f m'' m'' x'' i' liveI
    have right := table_row g m'' m'' y'' i' liveI
    have same : Λ ⊢[PRAAx] cell (table f m'' m'' x'') i' j ≐ cell (table g m'' m'' y'') i' j := by
      have core := (h.allOpen.wk.impE hi).allOpen.wk.impE (Prf.hyp0 : Λ ⊢[PRAAx] lt j m'')
      simpa only [Λ, Δ, m'', x'', y'', i', j, m', x', y', i, Syn.shift, subst_var, subst_table, Fin.succ_zero_eq_one] using core
    simpa only [Λ, m'', x'', y'', i', j, Syn.shift, subst_row, subst_entry] using
      (entry_congr left.eqSymm (.eqRefl j)).eqTrans (same.eqTrans (entry_congr right (.eqRefl j)))
  simpa only [Δ, m', x', y', i, Syn.shift, subst_table] using
    (table_row f m' m' x' i hi).eqTrans (equal.eqTrans (table_row g m' m' y' i hi).eqSymm)

/-- Taking the existing last-row minor after moving a prescribed row
gives the actual ordered row-and-column deletion table. -/
theorem moved_residue_minor_is_ordered (A m p c : PTm k) (hp : Γ ⊢[PRAAx] lt p (succ m)) :
    Γ ⊢[PRAAx] minorTable (moveResidueRow A (succ m) p (monus m p)) m c ≐ orderedResidueMinor A m p c := by
  let B := moveResidueRow A (succ m) p (monus m p)
  refine tables_eq_of_cells minorBody deletionCellBody m (pairT B c) (pairT A (pairT p c))
    (.allI (.impI (.allI (.impI ?_))))
  let m'' := Syn.shift (Syn.shift m)
  let A'' := Syn.shift (Syn.shift A)
  let p'' := Syn.shift (Syn.shift p)
  let c'' := Syn.shift (Syn.shift c)
  let i : PTm (k+2) := var 1
  let j : PTm (k+2) := var 0
  let Δ := lt j m'' :: (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift).map Fm.shift
  let B'' := moveResidueRow A'' (succ m'') p'' (monus m'' p'')
  have hi : Δ ⊢[PRAAx] lt i m'' := by
    simpa only [Δ, i, m'', List.map_cons, Fm.shift, Syn.shift, Syn.subst_var, subst_lt, Fin.succ_zero_eq_one] using
      (Prf.hyp1 : Δ ⊢[PRAAx] (lt (var 0) (Syn.shift m)).shift)
  have hj : Δ ⊢[PRAAx] lt j m'' := Prf.hyp0
  have hp'' : Δ ⊢[PRAAx] lt p'' (succ m'') := by
    simpa only [Δ, p'', m'', Syn.shift, ConciseIPRA.PTm.subst_succ] using (Order.shift_lt (Order.shift_lt hp).wk).wk
  have left := minor_lookup B'' m'' c'' i j hi hj
  have middle := moved_residue_other_row A'' m'' p'' i (slot c'' j) hp'' hi (slot_bound m'' c'' j hj)
  have right := ordered_residue_minor_cell_at A'' m'' p'' c'' i j hi hj
  simpa only [Δ, B, B'', A'', p'', c'', m'', i, j, Syn.shift, subst_table, subst_pairT,
    HeckeColengthResidueRowMovement.subst_moveResidueRow, PTm.subst_monus, ConciseIPRA.PTm.subst_succ,
    minorTable, orderedResidueMinor] using
    left.eqTrans (middle.eqTrans right.eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueOrderedMinor
