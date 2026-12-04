import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithPivotQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryClearance
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianRationalFiberVandermonde

/-! Apply the existing fixed shear to rows, then to columns through
transposition. Both sides use the original packed quotient program. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithClearing

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryClearance (monic_quotient_clearing_sum_at)
open HeckeColengthCarryPrefix (fixedCarryShearPrefix subst_fixedCarryShearPrefix
  monic_fixed_carry_prefix_preserves_determinant)
open HeckeColengthCarryPrefixCells (fixed_carry_shear_nonpivot_cell_at fixed_carry_shear_pivot_cell_at)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthNormalizedColumn (divisibleResidueRow)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (negativeWord subst_negativeWord)
open HeckeColengthPivotQuotient (findQuotient subst_findQuotient)
open HeckeColengthQuotientSearch (quotientBound)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAdd (sumVector sum_vector_at)
open HeckeColengthResidueAlgebra (productVector product_vector_at)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells smithMatrixMinimum smith_matrix_minimum_position)
open HeckeColengthSmithPivotQuotient (monic_smith_pivot_quotient_live)
open HeckeColengthSourceMinimum (minimumValuationPosition)
open TerminalJetResidueProducts (zeroCoordinates product_coordinate_zero)

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def shearData (P C A r c : PTm k) : PTm k := pairVector 4 ![P,C,A,r,c]
ipra_subst shearData [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 5) : PTm k := pairVectorField 4 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 5) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 4 x i

private theorem field_at (P C A r c : PTm k) (i : Fin 5) :
    Γ ⊢[PRAAx] field (shearData P C A r c) i ≐ ![P,C,A,r,c] i :=
  pairVectorField_eq 4 ![P,C,A,r,c] (.eqRefl _) i

private def shearBody : PTm 3 :=
  let x := var 2
  let P := field x 0
  let C := field x 1
  let A := field x 2
  let c := field x 4
  negativeWord P (findQuotient P C (cell A (field x 3) c) (cell A (var 0) c))

private def shearCoefficients (P C A r c n : PTm k) : PTm k :=
  table shearBody n n (shearData P C A r c)
ipra_subst shearCoefficients [subst_table, subst_shearData]

private theorem shear_coefficient_at (P C A r c n i : PTm k)
    (hr : Γ ⊢[PRAAx] lt r n) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] cell (shearCoefficients P C A r c n) i r ≐
      negativeWord P (findQuotient P C (cell A r c) (cell A i c)) := by
  refine (table_lookup shearBody n n (shearData P C A r c) i r hi hr).eqTrans ?_
  simp only [shearBody, subst_negativeWord, subst_findQuotient, subst_cell, subst_field, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_two]
  ipra_congr (negativeWord (var 0) (findQuotient (var 0) (var 1)
    (cell (var 2) (var 3) (var 4)) (cell (var 2) (var 5) (var 4))) : PTm 6)
    with [field_at P C A r c 0, field_at P C A r c 1, field_at P C A r c 2,
      field_at P C A r c 3, field_at P C A r c 4, .eqRefl i]

/-- Clear the specified column by the actual fixed row shears with
quotients computed at the specified pivot. -/
def smithRowClear (P C A r c n : PTm k) : PTm k :=
  fixedCarryShearPrefix P C A (shearCoefficients P C A r c n) n r n
ipra_subst smithRowClear [subst_fixedCarryShearPrefix, subst_shearCoefficients]

/-- The full shear does not change the original pivot row. -/
theorem smith_row_clear_pivot_at (P C A r c n j : PTm k)
    (hr : Γ ⊢[PRAAx] lt r n) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] cell (smithRowClear P C A r c n) r j ≐ cell A r j :=
  fixed_carry_shear_pivot_cell_at P C A (shearCoefficients P C A r c n) n r j hr hj

/-- The actual nonpivot cell is the original cell plus the exact
quotient multiplier times the original pivot row. -/
theorem smith_row_clear_nonpivot_at (P C A r c n i j : PTm k)
    (hr : Γ ⊢[PRAAx] lt r n) (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n)
    (hne : Γ ⊢[PRAAx] neg (i ≐ r)) :
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let K := negativeWord P (findQuotient P C (cell A r c) (cell A i c))
    Γ ⊢[PRAAx] cell (smithRowClear P C A r c n) i j ≐
      sumVector Q d (cell A i j) (productVector Q T d K (cell A r j)) := by
  intro Q d T K
  refine (fixed_carry_shear_nonpivot_cell_at P C A _ n r i j hr hi hj hne).eqTrans ?_
  ipra_congr (sumVector (var 0) (var 1) (var 2) (productVector (var 0) (var 3) (var 1)
    (var 4) (var 5)) : PTm 6)
    with [.eqRefl Q, .eqRefl d, .eqRefl (cell A i j), .eqRefl T,
      shear_coefficient_at P C A r c n i hr hi, .eqRefl (cell A r j)]

/-- The chosen column is zero at a nonpivot row when its original
bounded quotient search succeeds. -/
theorem monic_smith_row_clear_at (q D F S A r c n i l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] lt r n) (hc : Γ ⊢[PRAAx] lt c n) (hi : Γ ⊢[PRAAx] lt i n)
    (hne : Γ ⊢[PRAAx] neg (i ≐ r)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] lt (findQuotient P C (cell A r c) (cell A i c)) (quotientBound P)) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (smithRowClear P C A r c n) i c) l ≐ zero) := by
  intro C P found hl
  let Q := modulus P
  let d := width P
  let T := productTable P C
  let X := cell A r c
  let Y := cell A i c
  let N := negativeWord P (findQuotient P C X Y)
  have read := smith_row_clear_nonpivot_at P C A r c n i c hr hi hc hne
  exact (entry_congr read (.eqRefl l)).eqTrans
    ((sum_vector_at Q d Y (productVector Q T d N X) l hl).eqTrans
      (monic_quotient_clearing_sum_at q D F S X Y l hq hD found hl))

private def transposeBody : PTm 3 := cell (var 2) (var 1) (var 0)

/-- Transpose the same square matrix of residue vectors. -/
def smithTranspose (A n : PTm k) : PTm k := table transposeBody n n A
ipra_subst smithTranspose [subst_table]

/-- The transposed cell reads the original vector without re-encoding. -/
theorem smith_transpose_at (A n i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] cell (smithTranspose A n) i j ≐ cell A j i := by
  simpa only [smithTranspose, transposeBody, subst_cell, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using table_lookup transposeBody n n A i j hi hj

/-- Clear the pivot column then clear the pivot row by the same
computed shears on the transpose of the intermediate matrix. -/
def smithCrossClear (P C A r c n : PTm k) : PTm k :=
  let B := smithRowClear P C A r c n
  smithTranspose (smithRowClear P C (smithTranspose B n) c r n) n
ipra_subst smithCrossClear [subst_smithTranspose, subst_smithRowClear]

/-- The column shears leave the entire cleared pivot column intact. -/
theorem smith_cross_clear_column_at (P C A r c n i : PTm k)
    (hc : Γ ⊢[PRAAx] lt c n) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] cell (smithCrossClear P C A r c n) i c ≐ cell (smithRowClear P C A r c n) i c := by
  let B := smithRowClear P C A r c n
  let BT := smithTranspose B n
  exact (smith_transpose_at (smithRowClear P C BT c r n) n i c hi hc).eqTrans
    ((smith_row_clear_pivot_at P C BT c r n i hc hi).eqTrans (smith_transpose_at B n c i hc hi))

/-- The computed two-sided shear preserves the pivot cell. -/
theorem smith_cross_clear_pivot_at (P C A r c n : PTm k)
    (hr : Γ ⊢[PRAAx] lt r n) (hc : Γ ⊢[PRAAx] lt c n) :
    Γ ⊢[PRAAx] cell (smithCrossClear P C A r c n) r c ≐ cell A r c :=
  (smith_cross_clear_column_at P C A r c n r hc hr).eqTrans
    (smith_row_clear_pivot_at P C A r c n c hr hc)

/-- The first side consists of the original determinant-preserving
fixed shears. -/
theorem monic_smith_row_clear_determinant_at (q D F S U A r c n l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] lt F (pw q D)) (hr : Γ ⊢[PRAAx] lt r n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] entry (residueDeterminant Q T d U (smithRowClear P C A r c n) n) l ≐
      entry (residueDeterminant Q T d U A n) l) := by
  intro C P Q d T hl
  exact monic_fixed_carry_prefix_preserves_determinant q D F S U A
    (shearCoefficients P C A r c n) n r n l hq hD hF (le_refl n) hr hl

/-- Away from the pivot column, the second side leaves the surviving
cell unchanged modulo the same residue precision once the first side
has cleared the cell in the pivot column. -/
theorem smith_cross_clear_survivor_at (P C A r c n i j l : PTm k)
    (hc : Γ ⊢[PRAAx] lt c n) (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n)
    (hne : Γ ⊢[PRAAx] neg (j ≐ c)) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let B := smithRowClear P C A r c n
    (Γ ⊢[PRAAx] zeroCoordinates (cell B i c) (width P)) →
    (Γ ⊢[PRAAx] entry (cell (smithCrossClear P C A r c n) i j) l ≐
      rem (entry (cell B i j) l) (modulus P)) := by
  intro B cleared
  let BT := smithTranspose B n
  let S := smithRowClear P C BT c r n
  let Q := modulus P
  let d := width P
  let T := productTable P C
  let K := negativeWord P (findQuotient P C (cell BT c r) (cell BT j r))
  let Y := cell B i c
  let V := productVector Q T d K (cell BT c i)
  have move := smith_transpose_at S n i j hi hj
  have shear := smith_row_clear_nonpivot_at P C BT c r n j i hc hj hi hne
  have target := smith_transpose_at B n j i hj hi
  have pivot := smith_transpose_at B n c i hc hi
  have prod : Γ ⊢[PRAAx] V ≐ productVector Q T d K Y := by
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl Q, .eqRefl T, .eqRefl d, .eqRefl K, pivot]
  have clearedProd := (entry_congr prod (.eqRefl l)).eqTrans
    ((product_vector_at Q T d K Y l hl).eqTrans (product_coordinate_zero Q T d K Y l (.orI₂ cleared)))
  have sum := sum_vector_at Q d (cell BT j i) V l hl
  have result := (congrAp2 remF (congrAdd (entry_congr target (.eqRefl l)) clearedProd) (.eqRefl Q)).eqTrans
    (congrAp2 remF (add_zero (entry (cell B i j) l)) (.eqRefl Q))
  exact (entry_congr (move.eqTrans shear) (.eqRefl l)).eqTrans (sum.eqTrans result)

/-- The second shear clears the original pivot row using quotients of
its original entries, which were preserved by the first shear. -/
theorem monic_smith_cross_clear_row_at (q D F S A r c n j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] lt r n) (hc : Γ ⊢[PRAAx] lt c n) (hj : Γ ⊢[PRAAx] lt j n)
    (hne : Γ ⊢[PRAAx] neg (j ≐ c)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] lt (findQuotient P C (cell A r c) (cell A r j)) (quotientBound P)) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (smithCrossClear P C A r c n) r j) l ≐ zero) := by
  intro C P found hl
  let B := smithRowClear P C A r c n
  let BT := smithTranspose B n
  have samePivot := (smith_transpose_at B n c r hc hr).eqTrans (smith_row_clear_pivot_at P C A r c n c hr hc)
  have sameTarget := (smith_transpose_at B n j r hj hr).eqTrans (smith_row_clear_pivot_at P C A r c n j hr hj)
  have quotientEq : Γ ⊢[PRAAx] findQuotient P C (cell BT c r) (cell BT j r) ≐
      findQuotient P C (cell A r c) (cell A r j) := by
    ipra_congr (findQuotient (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl P, .eqRefl C, samePivot, sameTarget]
  have found' := lt_congr quotientEq.eqSymm (.eqRefl (quotientBound P)) found
  exact (entry_congr (smith_transpose_at (smithRowClear P C BT c r n) n r j hr hj) (.eqRefl l)).eqTrans
    (monic_smith_row_clear_at q D F S BT c r n j l hq hD hc hr hj hne found' hl)

/-- The actual global pivot clears its row and column in the original
prime-power monic tensor. The needed original cells are the three reduced
residue vectors at the pivot and the two targeted positions. -/
theorem monic_smith_global_cross_clear_at (p D S A n H i j l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] le one n) (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    let q := pw p (succ H)
    let F := prescribedMonicWord p (succ H) D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let t := minimumValuationPosition p (succ H) d (smithMatrixCells A n) (n*n)
    let a := quo t d
    let r := quo a n
    let c := rem a n
    let B := smithCrossClear P C A r c n
    (Γ ⊢[PRAAx] lt (smithMatrixMinimum p (succ H) d A n) (succ H)) →
    (Γ ⊢[PRAAx] divisibleResidueRow Q d one (cell A r c)) →
    (Γ ⊢[PRAAx] divisibleResidueRow Q d one (cell A i c)) →
    (Γ ⊢[PRAAx] divisibleResidueRow Q d one (cell A r j)) →
    (Γ ⊢[PRAAx] neg (i ≐ r)) → (Γ ⊢[PRAAx] neg (j ≐ c)) →
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] entry (cell B i c) l ≐ zero ⋏ entry (cell B r j) l ≐ zero) := by
  intro q F C P Q d t a r c B strict reducedX reducedI reducedJ hneI hneJ hl
  have hp := (prime_of_test hpc).andE₁
  have pLeq : Γ ⊢[PRAAx] le p q := le_base_pw (Order.lt_succ_of_le (zero_le H))
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp pLeq
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have dPos : Γ ⊢[PRAAx] le one d := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  have loc := smith_matrix_minimum_position p (succ H) d A n dPos hn
  have hr := loc.andE₁
  have hc := loc.andE₂.andE₁
  have quotI := monic_smith_pivot_quotient_live p D S A n H i c hpc hD hn found hi hc strict reducedX reducedI
  have quotJ := monic_smith_pivot_quotient_live p D S A n H r j hpc hD hn found hr hj strict reducedX reducedJ
  exact .andI
    ((entry_congr (smith_cross_clear_column_at P C A r c n i hc hi) (.eqRefl l)).eqTrans
      (monic_smith_row_clear_at q D F S A r c n i l hq hD hr hc hi hneI quotI hl))
    (monic_smith_cross_clear_row_at q D F S A r c n j l hq hD hr hc hj hneJ quotJ hl)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithClearing
