import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPivotQuotient
import IPRADerivations.Foundations.GuardedTotalization

/-!
# The colength carrying matrix for one residue pivot

The source update replaces one identity column. Its diagonal entry is
the prescribed scalar, and the other entries in that column are the
negatives of the quotients selected from the same residue packet.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPivotMatrix

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_entry subst_sequence)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthQuotientWitness (scaledUnit)
open HeckeColengthPivotQuotient (findQuotient subst_findQuotient clearedCoordinate cleared_coordinate_zero)
open HeckeColengthQuotientSearch (quotientBound)

set_option autoImplicit false
set_option maxHeartbeats 550000

variable {k : ℕ} {Γ : List (Fm PTm k)}

def sourceColumnBody : PTm 2 := cell (fstT (var 1)) (var 0) (sndT (var 1))

/-- The chosen source coordinate functional on all rows of the matrix. -/
def sourceColumn (A n c : PTm k) : PTm k := sequence sourceColumnBody n (pairT A c)

ipra_subst sourceColumn [subst_sequence, subst_pairT]

theorem source_column_at (A n c i : PTm k) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] entry (sourceColumn A n c) i ≐ cell A i c := by
  refine (sequence_decode sourceColumnBody hi).eqTrans ?_
  simp only [sourceColumnBody, inst2, subst_cell, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair A c, .eqRefl i, snd_pair A c]

abbrev unitVector (P : PTm k) : PTm k := residueWordVector (modulus P) (width P) (unitWord P)
abbrev zeroVector (P : PTm k) : PTm k := residueWordVector (modulus P) (width P) zero

private def negDigit (q W l : PTm k) : PTm k := rem (monus q (digit q W l)) q

ipra_subst negDigit [subst_digit, subst_ap2]

private def negBody : PTm 2 := negDigit (fstT (var 1)) (sndT (var 1)) (var 0)

/-- The negative of the quotient word in the original residue basis. -/
def negativeWord (P W : PTm k) : PTm k := sequence negBody (width P) (pairT (modulus P) W)

ipra_subst negativeWord [subst_sequence, subst_pairT, subst_fstT, subst_sndT]

theorem negative_word_at (P W l : PTm k) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (negativeWord P W) l ≐ negDigit (modulus P) W l := by
  refine (sequence_decode negBody hl).eqTrans ?_
  simp only [negBody, inst2, subst_negDigit, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (negDigit (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair (modulus P) W, snd_pair (modulus P) W, .eqRefl l]

/-- The quotient of the actual row coordinate by the pivot coordinate. -/
def rowQuotient (P C F p i : PTm k) : PTm k := findQuotient P C (entry F p) (entry F i)

ipra_subst rowQuotient [subst_findQuotient, subst_entry]

def pivotCell (P C F a p i j : PTm k) : PTm k :=
  sel (eqb j p) (sel (eqb i p) (scaledUnit P a) (negativeWord P (rowQuotient P C F p i)))
    (sel (eqb i j) (unitVector P) (zeroVector P))

ipra_subst pivotCell [sel, scaledUnit, residueWordVector, TerminalRowMultiplicity.subst_digitRows,
  HeckeColengthPackedMinor.subst_augmentedCell, subst_negativeWord, subst_rowQuotient,
  subst_eqb, subst_fstT, subst_sndT]

private def pivotData (P C F a p : PTm k) : PTm k := pairT (pairT P C) (pairT F (pairT a p))

ipra_subst pivotData [subst_pairT]

private def pivotBody : PTm 3 :=
  pivotCell (fstT (fstT (var 2))) (sndT (fstT (var 2))) (fstT (sndT (var 2)))
    (fstT (sndT (sndT (var 2)))) (sndT (sndT (sndT (var 2)))) (var 0) (var 1)

/-- The square carrying matrix with a single replaced column. -/
def pivotMatrix (P C F a p n : PTm k) : PTm k := table pivotBody n n (pivotData P C F a p)

ipra_subst pivotMatrix [subst_table, subst_pivotData]

theorem pivot_matrix_cell_at (P C F a p n i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] cell (pivotMatrix P C F a p n) i j ≐ pivotCell P C F a p i j := by
  refine (table_lookup pivotBody _ _ _ i j hi hj).eqTrans ?_
  simp only [pivotBody, pivotData, subst_pivotCell, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have pc := fst_pair (Γ := Γ) (pairT P C) (pairT F (pairT a p))
  have fap := snd_pair (Γ := Γ) (pairT P C) (pairT F (pairT a p))
  have ap := fap.sndE
  ipra_congr (pivotCell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [pc.fstE, pc.sndE, fap.fstE, ap.fstE, ap.sndE, .eqRefl i, .eqRefl j]

theorem pivot_diagonal_at (P C F a p n : PTm k) (hp : Γ ⊢[PRAAx] lt p n) :
    Γ ⊢[PRAAx] cell (pivotMatrix P C F a p n) p p ≐ scaledUnit P a :=
  (pivot_matrix_cell_at P C F a p n p p hp hp).eqTrans
    ((sel_one (eqb_of_eq (.eqRefl p))).eqTrans (sel_one (eqb_of_eq (.eqRefl p))))

theorem pivot_column_at (P C F a p n i : PTm k)
    (hp : Γ ⊢[PRAAx] lt p n) (hi : Γ ⊢[PRAAx] lt i n) (hne : Γ ⊢[PRAAx] neg (i ≐ p)) :
    Γ ⊢[PRAAx] cell (pivotMatrix P C F a p n) i p ≐ negativeWord P (rowQuotient P C F p i) :=
  (pivot_matrix_cell_at P C F a p n i p hi hp).eqTrans
    ((sel_one (eqb_of_eq (.eqRefl p))).eqTrans (sel_zero (eqb_of_ne hne)))

theorem pivot_other_column_at (P C F a p n i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) (hne : Γ ⊢[PRAAx] neg (j ≐ p)) :
    Γ ⊢[PRAAx] cell (pivotMatrix P C F a p n) i j ≐ sel (eqb i j) (unitVector P) (zeroVector P) :=
  (pivot_matrix_cell_at P C F a p n i j hi hj).eqTrans (sel_zero (eqb_of_ne hne))

/-- The analyzed source coordinate after applying one carrying row. -/
def updatedCoordinate (P C F a p i l : PTm k) : PTm k :=
  sel (eqb i p) (rem (a * entry (entry F p) l) (modulus P))
    (clearedCoordinate P C (entry F p) (entry F i) l)

theorem updated_nonpivot_coordinate_zero (P C F a p i l : PTm k)
    (hQ : Γ ⊢[PRAAx] le one (modulus P)) (hne : Γ ⊢[PRAAx] neg (i ≐ p))
    (hs : Γ ⊢[PRAAx] lt (rowQuotient P C F p i) (quotientBound P))
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] updatedCoordinate P C F a p i l ≐ zero :=
  (sel_zero (eqb_of_ne hne)).eqTrans (cleared_coordinate_zero _ _ _ _ _ hQ hs hl)

theorem updated_pivot_coordinate (P C F a p l : PTm k) :
    Γ ⊢[PRAAx] updatedCoordinate P C F a p p l ≐ rem (a * entry (entry F p) l) (modulus P) :=
  sel_one (eqb_of_eq (.eqRefl p))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPivotMatrix
