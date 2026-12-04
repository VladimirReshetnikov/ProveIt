import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithRowMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Inverse.HeckeColengthSmithUndoCorrection

/-! Undo the literal first-side shear using coefficients recovered from
the same original source column and pivot. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithRowInverse

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryPrefix (fixedCarryShearPrefix subst_fixedCarryShearPrefix)
open HeckeColengthCarryPrefixCells (fixed_carry_shear_pivot_cell_at fixed_carry_shear_nonpivot_cell_at
  fixed_carry_shear_prefix_pivot_cell_at fixed_carry_shear_prefix_nonpivot_cell_at)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn source_column_at pivot_column_at
  subst_pivotMatrix unitVector zeroVector rowQuotient subst_rowQuotient negativeWord)
open HeckeColengthPivotQuotient (findQuotient)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAdd (sumVector)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthSmithClearing (smithRowClear smith_row_clear_pivot_at smith_row_clear_nonpivot_at)
open HeckeColengthSmithRowMatrix (smithRowMatrix)
open HeckeColengthSmithUndoCorrection (smith_undo_correction_at)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 790000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def inverseCell (P C Z r i j : PTm k) : PTm k :=
  sel (eqb j r) (sel (eqb i r) (unitVector P)
    (residueWordVector (modulus P) (width P) (rowQuotient P C Z r i)))
    (sel (eqb i j) (unitVector P) (zeroVector P))

ipra_subst inverseCell [sel, subst_eqb, unitVector, zeroVector, unitWord, modulus, width,
  residueWordVector, subst_digitRows, subst_rowQuotient, subst_fstT, subst_sndT,
  ConciseIPRA.PTm.subst_zero]

private def invData (P C Z r : PTm k) : PTm k := pairVector 3 ![P,C,Z,r]
ipra_subst invData [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 4) : PTm k := pairVectorField 3 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 4) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 3 x i

private theorem field_at (P C Z r : PTm k) (i : Fin 4) :
    Γ ⊢[PRAAx] field (invData P C Z r) i ≐ ![P,C,Z,r] i :=
  pairVectorField_eq 3 ![P,C,Z,r] (.eqRefl _) i

private def inverseBody : PTm 3 :=
  let x := var 2
  inverseCell (field x 0) (field x 1) (field x 2) (field x 3) (var 0) (var 1)

/-- The inverse coefficient matrix has the original diagonal units
and the original positive quotient words in the pivot column. -/
def smithRowInverseMatrix (P C A r c n : PTm k) : PTm k :=
  table inverseBody n n (invData P C (sourceColumn A n c) r)

ipra_subst smithRowInverseMatrix [subst_table, subst_invData, subst_sourceColumn]

private theorem inverse_cell_at (P C A r c n i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] cell (smithRowInverseMatrix P C A r c n) i j ≐
      inverseCell P C (sourceColumn A n c) r i j := by
  let Z := sourceColumn A n c
  refine (table_lookup inverseBody n n (invData P C Z r) i j hi hj).eqTrans ?_
  simp only [inverseBody, subst_inverseCell, subst_field, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  ipra_congr (inverseCell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [field_at P C Z r 0, field_at P C Z r 1, field_at P C Z r 2, field_at P C Z r 3, .eqRefl i, .eqRefl j]

/-- The inverse row coefficient matrix has the unit at every diagonal entry. -/
theorem smith_row_inverse_diagonal_at (P C A r c n i : PTm k) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] cell (smithRowInverseMatrix P C A r c n) i i ≐ unitVector P := by
  refine (inverse_cell_at P C A r c n i i hi hi).eqTrans (.orE (eq_or_ne i r) ?_ ?_)
  · exact (sel_one (eqb_of_eq Prf.hyp0)).eqTrans (sel_one (eqb_of_eq Prf.hyp0))
  · exact (sel_zero (eqb_of_ne Prf.hyp0)).eqTrans (sel_one (eqb_of_eq (.eqRefl i)))

/-- All off-diagonal inverse coefficients outside the actual pivot column are zero. -/
theorem smith_row_inverse_off_at (P C A r c n i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n)
    (offDiagonal : Γ ⊢[PRAAx] neg (i ≐ j)) (offPivot : Γ ⊢[PRAAx] neg (j ≐ r)) :
    Γ ⊢[PRAAx] cell (smithRowInverseMatrix P C A r c n) i j ≐ zeroVector P :=
  (inverse_cell_at P C A r c n i j hi hj).eqTrans
    ((sel_zero (eqb_of_ne offPivot)).eqTrans (sel_zero (eqb_of_ne offDiagonal)))

private theorem inverse_quotient_at (P C A r c n i : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hr : Γ ⊢[PRAAx] lt r n) (hne : Γ ⊢[PRAAx] neg (i ≐ r)) :
    Γ ⊢[PRAAx] cell (smithRowInverseMatrix P C A r c n) i r ≐
      residueWordVector (modulus P) (width P) (findQuotient P C (cell A r c) (cell A i c)) := by
  let Z := sourceColumn A n c
  have select := (inverse_cell_at P C A r c n i r hi hr).eqTrans
    ((sel_one (eqb_of_eq (.eqRefl r))).eqTrans (sel_zero (eqb_of_ne hne)))
  refine select.eqTrans ?_
  unfold rowQuotient
  ipra_congr (residueWordVector (var 0) (var 1) (findQuotient (var 2) (var 3) (var 4) (var 5)) : PTm 6)
    with [.eqRefl (modulus P), .eqRefl (width P), .eqRefl P, .eqRefl C,
      source_column_at A n c r hr, source_column_at A n c i hi]

/-- Undo the actual first-side Smith operation with the same pivot and
source word. The inverse word is computed from the original matrix. -/
def smithRowUndo (P C A r c n : PTm k) : PTm k :=
  fixedCarryShearPrefix P C (smithRowClear P C A r c n) (smithRowInverseMatrix P C A r c n) n r n

/-- The exact inverse shear recovers every original live residue without
a separately supplied inverse certificate. -/
theorem smith_row_undo_at (P C A r c n i j l : PTm k)
    (positive : Γ ⊢[PRAAx] le one (modulus P))
    (hr : Γ ⊢[PRAAx] lt r n) (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n)
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] rem (entry (cell (smithRowUndo P C A r c n) i j) l) (modulus P) ≐
      rem (entry (cell A i j) l) (modulus P) := by
  let Q := modulus P
  let d := width P
  let T := productTable P C
  let B := smithRowClear P C A r c n
  let L := smithRowInverseMatrix P C A r c n
  let H := smithRowUndo P C A r c n
  let W := findQuotient P C (cell A r c) (cell A i c)
  let X := cell A i j
  let Y := cell A r j
  let plus := productVector Q T d (residueWordVector Q d W) Y
  let minus := productVector Q T d (negativeWord P W) Y
  have forward := smith_row_clear_pivot_at P C A r c n j hr hj
  refine .orE (eq_or_ne i r) ?_ ?_
  · let Δ := (i ≐ r) :: Γ
    have same : Δ ⊢[PRAAx] i ≐ r := Prf.hyp0
    have atPivot := (fixed_carry_shear_pivot_cell_at P C B L n r j hr hj).eqTrans forward
    have between : Δ ⊢[PRAAx] cell H i j ≐ X :=
      (entry_congr (entry_congr (.eqRefl H) same) (.eqRefl j)).eqTrans
        (atPivot.wk.eqTrans (entry_congr (entry_congr (.eqRefl A) same.eqSymm) (.eqRefl j)))
    exact congrAp2 remF (entry_congr between (.eqRefl l)) (.eqRefl Q)
  · let Δ := neg (i ≐ r) :: Γ
    have hne : Δ ⊢[PRAAx] neg (i ≐ r) := Prf.hyp0
    have first := smith_row_clear_nonpivot_at P C A r c n i j hr.wk hi.wk hj.wk hne
    have second := fixed_carry_shear_nonpivot_cell_at P C B L n r i j hr.wk hi.wk hj.wk hne
    have coef := inverse_quotient_at P C A r c n i hi.wk hr.wk hne
    have result : Δ ⊢[PRAAx] cell H i j ≐ sumVector Q d (sumVector Q d X minus) plus := by
      refine second.eqTrans ?_
      ipra_congr (sumVector (var 0) (var 1) (var 2)
        (productVector (var 0) (var 3) (var 1) (var 4) (var 5)) : PTm 6)
        with [.eqRefl Q, .eqRefl d, first, .eqRefl T, coef, forward.wk]
    have restored := (entry_congr result (.eqRefl l)).eqTrans
      (smith_undo_correction_at P C W X Y l positive hl).wk
    exact (congrAp2 remF restored (.eqRefl Q)).eqTrans (rem_rem' _ (Common.pos_of_one_le positive.wk))

/-- Apply, then undo, the exact same source-dependent row coefficients
on a separate rectangular basis or coefficient operand. -/
def smithRectangularRowUndo (P C A B r c n N : PTm k) : PTm k :=
  let forward := fixedCarryShearPrefix P C B (smithRowMatrix P C A r c n) N r n
  fixedCarryShearPrefix P C forward (smithRowInverseMatrix P C A r c n) N r n

ipra_subst smithRectangularRowUndo [subst_fixedCarryShearPrefix, subst_smithRowInverseMatrix,
  smithRowMatrix, subst_pivotMatrix, subst_sourceColumn, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- The same computed inverse row coefficients undo the forward step
on every retained ambient coordinate of an arbitrary basis operand. -/
theorem smith_rectangular_row_undo_at (P C A B r c n N i j l : PTm k)
    (positive : Γ ⊢[PRAAx] le one (modulus P)) (capacity : Γ ⊢[PRAAx] le n N)
    (hr : Γ ⊢[PRAAx] lt r n) (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j N)
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] rem (entry (cell (smithRectangularRowUndo P C A B r c n N) i j) l) (modulus P) ≐
      rem (entry (cell B i j) l) (modulus P) := by
  let Q := modulus P
  let d := width P
  let T := productTable P C
  let L := smithRowMatrix P C A r c n
  let G := fixedCarryShearPrefix P C B L N r n
  let V := smithRowInverseMatrix P C A r c n
  let H := smithRectangularRowUndo P C A B r c n N
  let W := findQuotient P C (cell A r c) (cell A i c)
  let X := cell B i j
  let Y := cell B r j
  let plus := productVector Q T d (residueWordVector Q d W) Y
  let minus := productVector Q T d (negativeWord P W) Y
  have hrN := lt_of_lt_of_le hr capacity
  have hiN := lt_of_lt_of_le hi capacity
  have pivot : Γ ⊢[PRAAx] cell G r j ≐ Y := fixed_carry_shear_prefix_pivot_cell_at P C B L N r n j hrN hj
  refine .orE (eq_or_ne i r) ?_ ?_
  · let Δ := (i ≐ r) :: Γ
    have same : Δ ⊢[PRAAx] i ≐ r := Prf.hyp0
    have back : Γ ⊢[PRAAx] cell H r j ≐ Y :=
      (fixed_carry_shear_prefix_pivot_cell_at P C G V N r n j hrN hj).eqTrans pivot
    have restore := (entry_congr (entry_congr (.eqRefl H) same) (.eqRefl j)).eqTrans
      (back.wk.eqTrans (entry_congr (entry_congr (.eqRefl B) same.eqSymm) (.eqRefl j)))
    exact congrAp2 remF (entry_congr restore (.eqRefl l)) (.eqRefl Q)
  · let Δ := neg (i ≐ r) :: Γ
    have off : Δ ⊢[PRAAx] neg (i ≐ r) := Prf.hyp0
    have Lread : Δ ⊢[PRAAx] cell L i r ≐ negativeWord P W := by
      refine (pivot_column_at P C (sourceColumn A n c) one r n i hr.wk hi.wk off).eqTrans ?_
      unfold rowQuotient W
      ipra_congr (negativeWord (var 0) (findQuotient (var 0) (var 1) (var 2) (var 3)) : PTm 4)
        with [.eqRefl P, .eqRefl C, source_column_at A n c r hr.wk, source_column_at A n c i hi.wk]
    have forward : Δ ⊢[PRAAx] cell G i j ≐ sumVector Q d X minus := by
      refine (fixed_carry_shear_prefix_nonpivot_cell_at P C B L N r n i j hrN.wk hiN.wk hj.wk hi.wk off).eqTrans ?_
      ipra_congr (sumVector (var 0) (var 1) (var 2)
        (productVector (var 0) (var 3) (var 1) (var 4) (var 5)) : PTm 6)
        with [.eqRefl Q, .eqRefl d, .eqRefl X, .eqRefl T, Lread, .eqRefl Y]
    have coef := inverse_quotient_at P C A r c n i hi.wk hr.wk off
    have restore : Δ ⊢[PRAAx] cell H i j ≐ sumVector Q d (sumVector Q d X minus) plus := by
      refine (fixed_carry_shear_prefix_nonpivot_cell_at P C G V N r n i j hrN.wk hiN.wk hj.wk hi.wk off).eqTrans ?_
      ipra_congr (sumVector (var 0) (var 1) (var 2)
        (productVector (var 0) (var 3) (var 1) (var 4) (var 5)) : PTm 6)
        with [.eqRefl Q, .eqRefl d, forward, .eqRefl T, coef, pivot.wk]
    have result := (entry_congr restore (.eqRefl l)).eqTrans (smith_undo_correction_at P C W X Y l positive hl).wk
    exact (congrAp2 remF result (.eqRefl Q)).eqTrans (rem_rem' _ (Common.pos_of_one_le positive.wk))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithRowInverse
