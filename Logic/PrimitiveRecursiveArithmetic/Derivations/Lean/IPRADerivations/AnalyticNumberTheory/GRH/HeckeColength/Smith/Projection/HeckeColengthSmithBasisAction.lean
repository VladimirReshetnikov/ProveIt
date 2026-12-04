import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithRowMatrix

/-! The actual chosen Smith row coefficients act on a second operand,
so the projection basis can carry the same operations on its own rows. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBasisAction

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryCoefficientAction (monic_prescribed_pivot_dot_at_pivot monic_prescribed_pivot_dot_at_nonpivot)
open HeckeColengthCarryPrefix (fixedCarryShearPrefix)
open HeckeColengthCarryPrefixCells (fixed_carry_shear_pivot_cell_at fixed_carry_shear_nonpivot_cell_at)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (sourceColumn)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAdd (sumVector sum_vector_at)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct residue_matrix_product_at residueMatrixProductRect residue_matrix_product_rect_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSmithRowMatrix (smithRowMatrix)

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Act on the current basis rows with the exact coefficients computed
from the separate current source matrix. -/
def smithBasisRowTransform (P C A B r c n : PTm k) : PTm k :=
  fixedCarryShearPrefix P C B (smithRowMatrix P C A r c n) n r n

/-- The transformation of an arbitrary basis operand is exactly
ordinary multiplication by the original effective Smith coefficient matrix. -/
theorem monic_smith_basis_action_at (q D F S A B r c n i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hr : Γ ⊢[PRAAx] lt r n) (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let L := smithRowMatrix P C A r c n
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProduct P C L B n) i j) l ≐
      rem (entry (cell (smithBasisRowTransform P C A B r c n) i j) l) Q) := by
  intro C P Q L hl
  let Z := sourceColumn A n c
  let X := cell B i j
  let Y := cell B r j
  let V := productVector Q (productTable P C) (width P) (cell L i r) Y
  let M := smithBasisRowTransform P C A B r c n
  have positive := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  refine (residue_matrix_product_at P C L B n i j l hi hj hl).eqTrans (.orE (eq_or_ne i r) ?_ ?_)
  · let Δ := (i ≐ r) :: Γ
    have same : Δ ⊢[PRAAx] i ≐ r := Prf.hyp0
    have dot := monic_prescribed_pivot_dot_at_pivot q D F S Z B one n r i j l hq.wk hD.wk hF.wk
      hi.wk hr.wk hl.wk same
    have keep := (entry_congr (entry_congr (.eqRefl M) same) (.eqRefl j)).eqTrans
      (fixed_carry_shear_pivot_cell_at P C B L n r j hr hj).wk
    exact dot.eqTrans ((congrAp2 remF (one_mul (entry Y l)) (.eqRefl Q)).eqTrans
      (congrAp2 remF (entry_congr keep.eqSymm (.eqRefl l)) (.eqRefl Q)))
  · let Δ := neg (i ≐ r) :: Γ
    have away : Δ ⊢[PRAAx] neg (i ≐ r) := Prf.hyp0
    have dot := monic_prescribed_pivot_dot_at_nonpivot q D F S Z B one n r i j l hq.wk hD.wk hF.wk
      hi.wk hr.wk hl.wk away
    have patch := fixed_carry_shear_nonpivot_cell_at P C B L n r i j hr.wk hi.wk hj.wk away
    have read := (entry_congr patch (.eqRefl l)).eqTrans (sum_vector_at Q (width P) X V l hl.wk)
    exact dot.eqTrans ((rem_eq_of_eq_rem (Common.pos_of_one_le positive.wk) read).eqSymm)

/-- The same coefficients act on the active projection-basis rows
with the original ambient number of columns. -/
theorem monic_smith_basis_rect_action_at (q D F S A B r c n m i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hr : Γ ⊢[PRAAx] lt r n) (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j m) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let L := smithRowMatrix P C A r c n
    let Y := entry (cell (residueMatrixProductRect P C L B n m) i j) l
    let V := productVector Q (productTable P C) d (cell L i r) (cell B r j)
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] (i ≐ r ⟶ Y ≐ rem (entry (cell B r j) l) Q) ⋏
      (neg (i ≐ r) ⟶ Y ≐ entry (sumVector Q d (cell B i j) V) l)) := by
  intro C P Q d L Y V live
  let Z := sourceColumn A n c
  have read := residue_matrix_product_rect_at P C L B n m i j l hi hj live
  refine .andI (.impI ?_) (.impI ?_)
  · let Δ := (i ≐ r) :: Γ
    have same : Δ ⊢[PRAAx] i ≐ r := Prf.hyp0
    have pivot := monic_prescribed_pivot_dot_at_pivot q D F S Z B one n r i j l hq.wk hD.wk hF.wk
      hi.wk hr.wk live.wk same
    exact read.wk.eqTrans (pivot.eqTrans (congrAp2 remF (one_mul (entry (cell B r j) l)) (.eqRefl Q)))
  · let Δ := neg (i ≐ r) :: Γ
    have away : Δ ⊢[PRAAx] neg (i ≐ r) := Prf.hyp0
    have dot := monic_prescribed_pivot_dot_at_nonpivot q D F S Z B one n r i j l hq.wk hD.wk hF.wk
      hi.wk hr.wk live.wk away
    exact read.wk.eqTrans (dot.eqTrans (sum_vector_at Q d (cell B i j) V l live.wk).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBasisAction
