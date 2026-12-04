import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryCoefficientSum

/-!
# The original carry is the exact finite coefficient matrix action

The same literal coefficient matrix used for the determinant witness
acts on the original rows by ordinary residue tensor contraction.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryCoefficientAction

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryCoefficientSupport (carryDotTerm)
open HeckeColengthCarryCoefficientSum (carryDotSum fixed_pivot_coefficient_dot_sum_on)
open HeckeColengthCarryPrefix (carryShearPrefix fixedCarryShearPrefix)
open HeckeColengthCarryPrefixCells (fixed_carry_shear_nonpivot_cell_at fixed_carry_shear_pivot_cell_at)
open HeckeColengthCarryScale (scaledCarryTable scaleResidueRow subst_scaleResidueRow scale_residue_row_pivot_at scale_residue_row_other_at)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (sourceColumn pivotMatrix unitVector pivot_other_column_at pivot_diagonal_at)
open HeckeColengthPivotSelection (choosePivot carryColumn)
open HeckeColengthPivotUnitReading (scaled_unit_times_vector_at)
open HeckeColengthQuotientWitness (scaledUnit)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive raw_packet_tensor_unit_certified)
open HeckeColengthResidueAdd (sum_vector_at)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthResidueUnitLaws (certified_left_unit_at)

set_option autoImplicit false
set_option maxHeartbeats 560000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem dot_product_coefficient_congr (P C Y l : PTm k) {A B : PTm k}
    (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] entry (productVector (modulus P) (productTable P C) (width P) A Y) l ≐
      entry (productVector (modulus P) (productTable P C) (width P) B Y) l := by
  have productEq : Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) A Y ≐
      productVector (modulus P) (productTable P C) (width P) B Y := by
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl (modulus P), .eqRefl (productTable P C), .eqRefl (width P), h, .eqRefl Y]
  exact entry_congr productEq (.eqRefl l)

/-- The pivot contribution reads a scalar multiple of the original
column at any column index of the right operand. -/
theorem monic_prescribed_pivot_dot_at_pivot (q D F S Z R a n p i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let M := pivotMatrix P C Z a p n
    (Γ ⊢[PRAAx] lt p n) → (Γ ⊢[PRAAx] lt l (width P)) → (Γ ⊢[PRAAx] i ≐ p) →
    (Γ ⊢[PRAAx] rem (carryDotSum P C M R n i j l) (modulus P) ≐
      rem (a * entry (cell R p j) l) (modulus P)) := by
  intro C P M hp hl same
  let Q := modulus P
  let Y := cell R p j
  let along t := carryDotTerm P C M R i j t l
  have qPos := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have cert := raw_packet_tensor_unit_certified q D C S (monic_tensor_unit_search_succeeds q D F hq hD hF)
  have sum := fixed_pivot_coefficient_dot_sum_on P C Z R a n p i j l hi hl hp
  have coeff := (entry_congr (entry_congr (.eqRefl M) same) (.eqRefl p)).eqTrans
    (pivot_diagonal_at P C Z a p n hp)
  have term : Γ ⊢[PRAAx] along p ≐ rem (a * entry Y l) Q :=
    (dot_product_coefficient_congr P C Y l coeff).eqTrans (scaled_unit_times_vector_at P C a Y l qPos cert hl)
  have masked : Γ ⊢[PRAAx] sel (eqb i p) zero (along i) ≐ zero := sel_one (eqb_of_eq same)
  have read := sum.eqTrans ((congrAdd masked term).eqTrans (zero_add _))
  exact (congrAp2 remF read (.eqRefl Q)).eqTrans (rem_rem' _ (Common.pos_of_one_le qPos))

/-- The pivot contribution reads a scalar multiple of the original
column at any column index of the right operand. -/
theorem monic_carry_dot_at_pivot (q D F S A R a n c i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let p := choosePivot P C (sourceColumn A n c) n
    let M := carryColumn P C A a n c
    (Γ ⊢[PRAAx] lt p n) → (Γ ⊢[PRAAx] lt l (width P)) → (Γ ⊢[PRAAx] i ≐ p) →
    (Γ ⊢[PRAAx] rem (carryDotSum P C M R n i j l) (modulus P) ≐
      rem (a * entry (cell R p j) l) (modulus P)) := by
  intro C P p M hp hl chosen
  exact monic_prescribed_pivot_dot_at_pivot q D F S (sourceColumn A n c) R a n p i j l hq hD hF hi hp hl chosen

/-- A nonpivot row keeps its original coordinate plus the prescribed
multiple of the pivot row, at any column index of the right operand. -/
theorem monic_prescribed_pivot_dot_at_nonpivot (q D F S Z R a n p i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let M := pivotMatrix P C Z a p n
    (Γ ⊢[PRAAx] lt p n) → (Γ ⊢[PRAAx] lt l (width P)) → (Γ ⊢[PRAAx] neg (i ≐ p)) →
    (Γ ⊢[PRAAx] rem (carryDotSum P C M R n i j l) (modulus P) ≐ rem
      (entry (cell R i j) l + entry (productVector (modulus P) (productTable P C) (width P)
        (cell M i p) (cell R p j)) l) (modulus P)) := by
  intro C P M hp hl away
  let Q := modulus P
  let X := cell R i j
  let Y := cell R p j
  let V := productVector Q (productTable P C) (width P) (cell M i p) Y
  let along t := carryDotTerm P C M R i j t l
  have qPos := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have cert := raw_packet_tensor_unit_certified q D C S (monic_tensor_unit_search_succeeds q D F hq hD hF)
  have sum := fixed_pivot_coefficient_dot_sum_on P C Z R a n p i j l hi hl hp
  have coeff : Γ ⊢[PRAAx] cell M i i ≐ unitVector P :=
    (pivot_other_column_at P C Z a p n i i hi hi away).eqTrans (sel_one (eqb_of_eq (.eqRefl i)))
  have term : Γ ⊢[PRAAx] along i ≐ rem (entry X l) Q :=
    (dot_product_coefficient_congr P C X l coeff).eqTrans (certified_left_unit_at P C (unitWord P) X l qPos cert hl)
  have masked := (sel_zero (eqb_of_ne away) : Γ ⊢[PRAAx] sel (eqb i p) zero (along i) ≐ along i).eqTrans term
  have read := sum.eqTrans (congrAdd masked (.eqRefl (entry V l)))
  have pos := Common.pos_of_one_le qPos
  exact (congrAp2 remF read (.eqRefl Q)).eqTrans
    (rem_add_congr pos (rem_rem' _ pos) (.eqRefl (rem (entry V l) Q)))

/-- A nonpivot row keeps its original coordinate plus the prescribed
multiple of the pivot row, at any column index of the right operand. -/
theorem monic_carry_dot_at_nonpivot (q D F S A R a n c i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let p := choosePivot P C (sourceColumn A n c) n
    let M := carryColumn P C A a n c
    (Γ ⊢[PRAAx] lt p n) → (Γ ⊢[PRAAx] lt l (width P)) → (Γ ⊢[PRAAx] neg (i ≐ p)) →
    (Γ ⊢[PRAAx] rem (carryDotSum P C M R n i j l) (modulus P) ≐ rem
      (entry (cell R i j) l + entry (productVector (modulus P) (productTable P C) (width P)
        (cell M i p) (cell R p j)) l) (modulus P)) := by
  intro C P p M hp hl chosen
  exact monic_prescribed_pivot_dot_at_nonpivot q D F S (sourceColumn A n c) R a n p i j l hq hD hF hi hp hl chosen

/-- The original coefficient witness acts on any operand by its fixed
shears and scaled pivot. -/
theorem monic_fixed_carry_matrix_action_at (q D F S A R a n c i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let p := choosePivot P C (sourceColumn A n c) n
    let M := carryColumn P C A a n c
    let H := fixedCarryShearPrefix P C R M n p n
    (Γ ⊢[PRAAx] lt p n) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (scaleResidueRow P C H (scaledUnit P a) n p) i j) l ≐
      rem (carryDotSum P C M R n i j l) (modulus P)) := by
  intro C P p M H hp hl
  let Q := modulus P
  let d := width P
  let X := cell R i j
  let Y := cell R p j
  let V := productVector Q (productTable P C) d (cell M i p) Y
  let B := scaleResidueRow P C H (scaledUnit P a) n p
  have qPos := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have cert := raw_packet_tensor_unit_certified q D C S (monic_tensor_unit_search_succeeds q D F hq hD hF)
  refine .orE (eq_or_ne i p) ?_ ?_
  · let Δ := (i ≐ p) :: Γ
    have same : Δ ⊢[PRAAx] i ≐ p := Prf.hyp0
    have readMod := monic_carry_dot_at_pivot q D F S A R a n c i j l hq.wk hD.wk hF.wk hi.wk hp.wk hl.wk same
    have scale := scale_residue_row_pivot_at P C H (scaledUnit P a) n p i j hi.wk hj.wk same
    have pivotRow : Δ ⊢[PRAAx] cell H i j ≐ Y := (entry_congr (entry_congr (.eqRefl H) same) (.eqRefl j)).eqTrans
      (fixed_carry_shear_pivot_cell_at P C R M n p j hp.wk hj.wk)
    have toSource : Δ ⊢[PRAAx] productVector Q (productTable P C) d (scaledUnit P a) (cell H i j) ≐
        productVector Q (productTable P C) d (scaledUnit P a) Y := by
      ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl Q, .eqRefl (productTable P C), .eqRefl d, .eqRefl (scaledUnit P a), pivotRow]
    have readScale := (entry_congr (scale.eqTrans toSource) (.eqRefl l)).eqTrans
      (scaled_unit_times_vector_at P C a Y l qPos.wk cert.wk hl.wk)
    exact readScale.eqTrans readMod.eqSymm
  · let Δ := neg (i ≐ p) :: Γ
    have away : Δ ⊢[PRAAx] neg (i ≐ p) := Prf.hyp0
    have readMod := monic_carry_dot_at_nonpivot q D F S A R a n c i j l hq.wk hD.wk hF.wk hi.wk hp.wk hl.wk away
    have scale := scale_residue_row_other_at P C H (scaledUnit P a) n p i j hi.wk hj.wk away
    have shear := fixed_carry_shear_nonpivot_cell_at P C R M n p i j hp.wk hi.wk hj.wk away
    have readScale := (entry_congr (scale.eqTrans shear) (.eqRefl l)).eqTrans (sum_vector_at Q d X V l hl.wk)
    exact readScale.eqTrans readMod.eqSymm

/-- The actual scaled carrying table reads the ordinary finite matrix
product of the literal coefficient witness with the same input table. -/
theorem monic_scaled_carry_matrix_action_at (q D F S A a n c i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let p := choosePivot P C (sourceColumn A n c) n
    let M := carryColumn P C A a n c
    (Γ ⊢[PRAAx] lt p n) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (scaledCarryTable P C A a n c) i j) l ≐
      rem (carryDotSum P C M A n i j l) (modulus P)) := by
  intro C P p M hp hl
  let B := carryShearPrefix P C A a n c n
  let V := scaleResidueRow P C B (scaledUnit P a) n p
  have scalar : Γ ⊢[PRAAx] cell M p p ≐ scaledUnit P a := pivot_diagonal_at P C (sourceColumn A n c) a p n hp
  have scale : Γ ⊢[PRAAx] scaledCarryTable P C A a n c ≐ V := by
    change Γ ⊢[PRAAx] scaleResidueRow P C B (cell M p p) n p ≐ scaleResidueRow P C B (scaledUnit P a) n p
    ipra_congr (scaleResidueRow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl P, .eqRefl C, .eqRefl B, scalar, .eqRefl n, .eqRefl p]
  exact (entry_congr (entry_congr (entry_congr scale (.eqRefl i)) (.eqRefl j)) (.eqRefl l)).eqTrans
    (monic_fixed_carry_matrix_action_at q D F S A A a n c i j l hq hD hF hi hj hp hl)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryCoefficientAction
