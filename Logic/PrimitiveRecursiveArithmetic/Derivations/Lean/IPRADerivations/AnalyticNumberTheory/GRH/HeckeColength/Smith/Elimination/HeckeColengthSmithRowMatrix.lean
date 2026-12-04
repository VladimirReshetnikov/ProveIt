import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithClearing
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixProduct

/-! The literal left Smith shear is multiplication by the original
prescribed-pivot matrix, using the global minimum's exact row address. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithRowMatrix

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryCoefficientAction (monic_prescribed_pivot_dot_at_pivot monic_prescribed_pivot_dot_at_nonpivot)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (sourceColumn source_column_at pivotMatrix pivot_column_at negativeWord rowQuotient)
open HeckeColengthPivotQuotient (findQuotient)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAdd (sum_vector_at)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct residue_matrix_product_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSmithClearing (smithRowClear smith_row_clear_pivot_at smith_row_clear_nonpivot_at)

set_option autoImplicit false
set_option maxHeartbeats 760000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The effective left row coefficient matrix of the exact Smith
step at its prescribed row and source column. -/
def smithRowMatrix (P C A r c n : PTm k) : PTm k :=
  pivotMatrix P C (sourceColumn A n c) one r n

private theorem smith_row_matrix_nonpivot_at (P C A r c n i : PTm k)
    (hr : Γ ⊢[PRAAx] lt r n) (hi : Γ ⊢[PRAAx] lt i n) (hne : Γ ⊢[PRAAx] neg (i ≐ r)) :
    Γ ⊢[PRAAx] cell (smithRowMatrix P C A r c n) i r ≐
      negativeWord P (findQuotient P C (cell A r c) (cell A i c)) := by
  let Z := sourceColumn A n c
  refine (pivot_column_at P C Z one r n i hr hi hne).eqTrans ?_
  unfold rowQuotient
  ipra_congr (negativeWord (var 0) (findQuotient (var 0) (var 1) (var 2) (var 3)) : PTm 4)
    with [.eqRefl P, .eqRefl C, source_column_at A n c r hr, source_column_at A n c i hi]

/-- Multiplication by the explicit row coefficient matrix reads back
the exact same fixed Smith shear. The retained pivot row is read modulo
the original modulus, like every entry of a packed product. -/
theorem monic_smith_row_matrix_action_at (q D F S A r c n i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hr : Γ ⊢[PRAAx] lt r n) (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let L := smithRowMatrix P C A r c n
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProduct P C L A n) i j) l ≐
      rem (entry (cell (smithRowClear P C A r c n) i j) l) Q) := by
  intro C P Q L hl
  let Z := sourceColumn A n c
  let X := cell A i j
  let Y := cell A r j
  let V := productVector Q (productTable P C) (width P) (cell L i r) Y
  let K := negativeWord P (findQuotient P C (cell A r c) (cell A i c))
  let B := smithRowClear P C A r c n
  have positive := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have pos := Common.pos_of_one_le positive
  refine (residue_matrix_product_at P C L A n i j l hi hj hl).eqTrans (.orE (eq_or_ne i r) ?_ ?_)
  · let Δ := (i ≐ r) :: Γ
    have same : Δ ⊢[PRAAx] i ≐ r := Prf.hyp0
    have dot := monic_prescribed_pivot_dot_at_pivot q D F S Z A one n r i j l hq.wk hD.wk hF.wk
      hi.wk hr.wk hl.wk same
    have keep := (entry_congr (entry_congr (.eqRefl B) same) (.eqRefl j)).eqTrans
      (smith_row_clear_pivot_at P C A r c n j hr hj).wk
    exact dot.eqTrans ((congrAp2 remF (one_mul (entry Y l)) (.eqRefl Q)).eqTrans
      (congrAp2 remF (entry_congr keep.eqSymm (.eqRefl l)) (.eqRefl Q)))
  · let Δ := neg (i ≐ r) :: Γ
    have off : Δ ⊢[PRAAx] neg (i ≐ r) := Prf.hyp0
    have dot := monic_prescribed_pivot_dot_at_nonpivot q D F S Z A one n r i j l hq.wk hD.wk hF.wk
      hi.wk hr.wk hl.wk off
    have patch := smith_row_clear_nonpivot_at P C A r c n i j hr.wk hi.wk hj.wk off
    have coeff := smith_row_matrix_nonpivot_at P C A r c n i hr.wk hi.wk off
    have factor : Δ ⊢[PRAAx] V ≐ productVector Q (productTable P C) (width P) K Y := by
      ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl Q, .eqRefl (productTable P C), .eqRefl (width P), coeff, .eqRefl Y]
    have edit := congrAp2 remF (congrAdd (.eqRefl (entry X l)) (entry_congr factor (.eqRefl l))) (.eqRefl Q)
    have read := (entry_congr patch (.eqRefl l)).eqTrans
      (sum_vector_at Q (width P) X (productVector Q (productTable P C) (width P) K Y) l hl.wk)
    exact dot.eqTrans (edit.eqTrans ((rem_eq_of_eq_rem pos.wk read).eqSymm))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithRowMatrix
