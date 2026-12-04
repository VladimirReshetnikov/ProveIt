import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthCarryCoefficientSum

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
open HeckeColengthCarryCoefficientSum (carryDotSum carry_coefficient_dot_sum)
open HeckeColengthCarryPrefixCells (carry_shear_nonpivot_cell_at)
open HeckeColengthCarryScale (scaledCarryTable monic_scaled_carry_pivot_at scaled_carry_nonpivot_at)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (sourceColumn unitVector pivot_other_column_at pivot_diagonal_at)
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
  let Q := modulus P
  let d := width P
  let X := cell A i j
  let Y := cell A p j
  let V := productVector Q (productTable P C) d (cell M i p) Y
  let B := scaledCarryTable P C A a n c
  let Z := sourceColumn A n c
  let along t := carryDotTerm P C M A i j t l
  let dot := carryDotSum P C M A n i j l
  have qPos := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have pos := Common.pos_of_one_le qPos
  have cert := raw_packet_tensor_unit_certified q D C S (monic_tensor_unit_search_succeeds q D F hq hD hF)
  have sum := carry_coefficient_dot_sum P C A a n c i j l hi hl hp
  refine .orE (eq_or_ne i p) ?_ ?_
  · let Δ := (i ≐ p) :: Γ
    have same : Δ ⊢[PRAAx] i ≐ p := Prf.hyp0
    have coeff := (entry_congr (entry_congr (.eqRefl M) same) (.eqRefl p)).eqTrans
      (pivot_diagonal_at P C Z a p n hp.wk)
    have term : Δ ⊢[PRAAx] along p ≐ rem (a * entry Y l) Q :=
      (dot_product_coefficient_congr P C Y l coeff).eqTrans (scaled_unit_times_vector_at P C a Y l qPos.wk cert.wk hl.wk)
    have masked : Δ ⊢[PRAAx] sel (eqb i p) zero (along i) ≐ zero := sel_one (eqb_of_eq same)
    have readSum : Δ ⊢[PRAAx] dot ≐ rem (a * entry Y l) Q :=
      sum.wk.eqTrans ((congrAdd masked term).eqTrans (zero_add _))
    have readMod := (congrAp2 remF readSum (.eqRefl Q)).eqTrans (rem_rem' _ pos.wk)
    have readScale := (entry_congr (entry_congr (entry_congr (.eqRefl B) same) (.eqRefl j)) (.eqRefl l)).eqTrans
      (monic_scaled_carry_pivot_at q D F S A a n c j l hq.wk hD.wk hF.wk hj.wk hp.wk hl.wk)
    exact readScale.eqTrans readMod.eqSymm
  · let Δ := neg (i ≐ p) :: Γ
    have away : Δ ⊢[PRAAx] neg (i ≐ p) := Prf.hyp0
    have coeff : Δ ⊢[PRAAx] cell M i i ≐ unitVector P :=
      (pivot_other_column_at P C Z a p n i i hi.wk hi.wk away).eqTrans (sel_one (eqb_of_eq (.eqRefl i)))
    have term : Δ ⊢[PRAAx] along i ≐ rem (entry X l) Q :=
      (dot_product_coefficient_congr P C X l coeff).eqTrans (certified_left_unit_at P C (unitWord P) X l qPos.wk cert.wk hl.wk)
    have masked := (sel_zero (eqb_of_ne away) : Δ ⊢[PRAAx] sel (eqb i p) zero (along i) ≐ along i).eqTrans term
    have readSum : Δ ⊢[PRAAx] dot ≐ rem (entry X l) Q + entry V l :=
      sum.wk.eqTrans (congrAdd masked (.eqRefl (entry V l)))
    have readMod := (congrAp2 remF readSum (.eqRefl Q)).eqTrans
      (rem_add_congr pos.wk (rem_rem' _ pos.wk) (.eqRefl (rem (entry V l) Q)))
    have scale := scaled_carry_nonpivot_at P C A a n c i j hi.wk hj.wk away
    have shear := carry_shear_nonpivot_cell_at P C A a n c i j hp.wk hi.wk hj.wk away
    have readScale := (entry_congr (scale.eqTrans shear) (.eqRefl l)).eqTrans (sum_vector_at Q d X V l hl.wk)
    exact readScale.eqTrans readMod.eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryCoefficientAction
