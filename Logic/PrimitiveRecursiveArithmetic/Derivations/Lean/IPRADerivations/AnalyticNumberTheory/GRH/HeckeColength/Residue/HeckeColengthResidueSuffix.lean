import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueOrderedMinor
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixRelation

/-! The trailing principal square retains the original row and column
addresses. Removing its first row and column advances both offsets. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSuffix

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot slot_after)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueMatrixCongruence (equalResidueMatrices)
open HeckeColengthResidueMatrixRelation (matrixEntryContext shiftThree matrix_entry_row_bound
  matrix_entry_column_bound equal_residue_matrices_intro)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor subst_orderedResidueMinor ordered_residue_minor_cell_at)

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def suffixBody : PTm 3 :=
  let x := var 2
  let o := sndT x
  cell (fstT x) (o + var 0) (o + var 1)

/-- The trailing principal square at a specified original start index. -/
def residueSquareSuffix (A o m : PTm k) : PTm k := table suffixBody m m (pairT A o)
ipra_subst residueSquareSuffix [subst_table, subst_pairT]

/-- A live suffix cell is the original cell at the two shifted addresses. -/
theorem residue_square_suffix_at (A o m i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (residueSquareSuffix A o m) i j ≐ cell A (o+i) (o+j) := by
  refine (table_lookup suffixBody m m (pairT A o) i j hi hj).eqTrans ?_
  simp only [suffixBody, subst_cell, PTm.subst_add, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ipra_congr (cell (var 0) (var 1 + var 2) (var 1 + var 3) : PTm 4)
    with [fst_pair A o, snd_pair A o, .eqRefl i, .eqRefl j]

/-- Deleting the first row and column of one suffix yields the next suffix
at every remaining coordinate. -/
theorem residue_square_suffix_deleted_at (A o m i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (orderedResidueMinor (residueSquareSuffix A o (succ m)) m zero zero) i j ≐
      cell (residueSquareSuffix A (succ o) m) i j := by
  let B := residueSquareSuffix A o (succ m)
  let C := residueSquareSuffix A (succ o) m
  let s := slot zero i
  let t := slot zero j
  have si := slot_after (Γ := Γ) zero i (zero_le i)
  have sj := slot_after (Γ := Γ) zero j (zero_le j)
  have hs : Γ ⊢[PRAAx] lt s (succ m) := lt_congr si.eqSymm (.eqRefl _) (Order.succ_le_succ hi)
  have ht : Γ ⊢[PRAAx] lt t (succ m) := lt_congr sj.eqSymm (.eqRefl _) (Order.succ_le_succ hj)
  have i' := (congrAdd (.eqRefl o) si).eqTrans ((add_succ o i).eqTrans (succ_add o i).eqSymm)
  have j' := (congrAdd (.eqRefl o) sj).eqTrans ((add_succ o j).eqTrans (succ_add o j).eqSymm)
  have moved : Γ ⊢[PRAAx] cell A (o+s) (o+t) ≐ cell A (succ o+i) (succ o+j) :=
    entry_congr (entry_congr (.eqRefl A) i') j'
  exact (ordered_residue_minor_cell_at B m zero zero i j hi hj).eqTrans
    ((residue_square_suffix_at A o (succ m) s t hs ht).eqTrans
      (moved.eqTrans (residue_square_suffix_at A (succ o) m i j hi hj).eqSymm))

/-- The first-column minor of the exact suffix and the next suffix have
the same residue entries, as required by the determinant fold. -/
theorem residue_square_suffix_deleted (Q d A o m : PTm k) :
    Γ ⊢[PRAAx] equalResidueMatrices Q d m
      (orderedResidueMinor (residueSquareSuffix A o (succ m)) m zero zero)
      (residueSquareSuffix A (succ o) m) := by
  let B := orderedResidueMinor (residueSquareSuffix A o (succ m)) m zero zero
  let C := residueSquareSuffix A (succ o) m
  refine equal_residue_matrices_intro Q d m B C ?_
  let Δ := matrixEntryContext d m Γ
  let u : PTm (k+3) := var 2
  let v : PTm (k+3) := var 1
  let l : PTm (k+3) := var 0
  have eq := residue_square_suffix_deleted_at (Γ := Δ) (shiftThree A) (shiftThree o) (shiftThree m)
    u v (matrix_entry_row_bound d m) (matrix_entry_column_bound d m)
  simpa only [Δ, u, v, l, B, C, shiftThree, Syn.shift, subst_residueSquareSuffix, subst_orderedResidueMinor,
    ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using
    congrAp2 remF (entry_congr eq (.eqRefl l)) (.eqRefl (shiftThree Q))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSuffix
