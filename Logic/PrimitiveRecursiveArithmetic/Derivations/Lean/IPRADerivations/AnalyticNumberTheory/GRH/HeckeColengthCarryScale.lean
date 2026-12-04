import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthCarryClearance
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthMonicUnitReading

/-!
# Complete the original Hecke carrying action at its pivot row

After the unscaled row corrections, the original carrying matrix's
pivot entry supplies the last scalar. The nonpivot rows stay cleared.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryScale

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (sourceColumn source_column_at pivot_diagonal_at updatedCoordinate)
open HeckeColengthPivotSelection (choosePivot carryColumn chosen_pivot_clears_column)
open HeckeColengthQuotientWitness (scaledUnit)
open HeckeColengthCarryPrefix (carryShearPrefix)
open HeckeColengthCarryPrefixCells (carry_shear_pivot_cell_at)
open HeckeColengthCarryClearance (monic_carry_shear_source_column_zero)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields raw_packet_tensor_unit_certified)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthPivotUnitReading (scaled_unit_times_vector_at)
open HeckeColengthResidueAlgebra (productVector subst_productVector)

set_option autoImplicit false
set_option maxHeartbeats 490000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def scaleCell (P C B K p i j : PTm k) : PTm k :=
  sel (eqb i p) (productVector (modulus P) (productTable P C) (width P) K (cell B i j)) (cell B i j)

ipra_subst scaleCell [sel, subst_eqb, subst_productVector, modulus, width, subst_fstT, subst_sndT, subst_productTable,
  subst_cell]

private def scaleData (P C B K p : PTm k) : PTm k := pairVector 4 ![P,C,B,K,p]
private def field (x : PTm k) (i : Fin 5) : PTm k := pairVectorField 4 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 5) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 4 x i

private theorem field_at (P C B K p : PTm k) (i : Fin 5) :
    Γ ⊢[PRAAx] field (scaleData P C B K p) i ≐ ![P,C,B,K,p] i :=
  pairVectorField_eq 4 ![P,C,B,K,p] (.eqRefl _) i

private def scaleBody : PTm 3 :=
  scaleCell (field (var 2) 0) (field (var 2) 1) (field (var 2) 2)
    (field (var 2) 3) (field (var 2) 4) (var 0) (var 1)

/-- Apply the original carry's scaled pivot entry to the pivot row
after the completed unscaled carrying operations. -/
def scaledCarryTable (P C A a m c : PTm k) : PTm k :=
  let B := carryShearPrefix P C A a m c m
  let p := choosePivot P C (sourceColumn A m c) m
  let K := cell (carryColumn P C A a m c) p p
  table scaleBody m m (scaleData P C B K p)

private theorem scaled_carry_cell (P C A a m c i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    let B := carryShearPrefix P C A a m c m
    let p := choosePivot P C (sourceColumn A m c) m
    let K := cell (carryColumn P C A a m c) p p
    Γ ⊢[PRAAx] cell (scaledCarryTable P C A a m c) i j ≐ scaleCell P C B K p i j := by
  let B := carryShearPrefix P C A a m c m
  let p := choosePivot P C (sourceColumn A m c) m
  let K := cell (carryColumn P C A a m c) p p
  refine (table_lookup scaleBody m m (scaleData P C B K p) i j hi hj).eqTrans ?_
  simp only [scaleBody, subst_scaleCell, subst_field, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  ipra_congr (scaleCell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [field_at P C B K p 0, field_at P C B K p 1, field_at P C B K p 2, field_at P C B K p 3,
      field_at P C B K p 4, .eqRefl i, .eqRefl j]

theorem scaled_carry_nonpivot_at (P C A a m c i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hne : Γ ⊢[PRAAx] neg (i ≐ choosePivot P C (sourceColumn A m c) m)) :
    Γ ⊢[PRAAx] cell (scaledCarryTable P C A a m c) i j ≐ cell (carryShearPrefix P C A a m c m) i j :=
  (scaled_carry_cell P C A a m c i j hi hj).eqTrans (sel_zero (eqb_of_ne hne))

/-- The chosen pivot row is multiplied by the original scalar at
each cell and each live residue coordinate. -/
theorem monic_scaled_carry_pivot_at (q D F S A a m c j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hj : Γ ⊢[PRAAx] lt j m) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let p := choosePivot P C (sourceColumn A m c) m
    (Γ ⊢[PRAAx] lt p m) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (scaledCarryTable P C A a m c) p j) l ≐
      rem (a * entry (cell A p j) l) (modulus P)) := by
  intro C P p hp hl
  let B := carryShearPrefix P C A a m c m
  let K := cell (carryColumn P C A a m c) p p
  have scalar : Γ ⊢[PRAAx] K ≐ scaledUnit P a := pivot_diagonal_at P C (sourceColumn A m c) a p m hp
  have original : Γ ⊢[PRAAx] cell B p j ≐ cell A p j := carry_shear_pivot_cell_at P C A a m c j hp hj
  have read : Γ ⊢[PRAAx] cell (scaledCarryTable P C A a m c) p j ≐
      productVector (modulus P) (productTable P C) (width P) (scaledUnit P a) (cell A p j) := by
    refine (scaled_carry_cell P C A a m c p j hp hj).eqTrans ((sel_one (eqb_of_eq (.eqRefl p))).eqTrans ?_)
    change Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) K (cell B p j) ≐ _
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl (modulus P), .eqRefl (productTable P C), .eqRefl (width P), scalar, original]
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have pos : Γ ⊢[PRAAx] le one (modulus P) := le_congr (.eqRefl one) fields.andE₁.eqSymm (le_trans le_one_two hq)
  have certified := raw_packet_tensor_unit_certified q D C S (monic_tensor_unit_search_succeeds q D F hq hD hF)
  exact (entry_congr read (.eqRefl l)).eqTrans (scaled_unit_times_vector_at P C a (cell A p j) l pos certified hl)

/-- The complete literal carrying action reads as the original
selected-pivot coordinate update on the entire chosen source column. -/
theorem monic_scaled_carry_source_column_at (q D F S A a m c i l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i m) (hc : Γ ⊢[PRAAx] lt c m) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Z := sourceColumn A m c
    let p := choosePivot P C Z m
    (Γ ⊢[PRAAx] lt p m) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (scaledCarryTable P C A a m c) i c) l ≐ updatedCoordinate P C Z a p i l) := by
  intro C P Z p hp hl
  let M := scaledCarryTable P C A a m c
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have pos : Γ ⊢[PRAAx] le one (modulus P) := le_congr (.eqRefl one) fields.andE₁.eqSymm (le_trans le_one_two hq)
  refine .orE (eq_or_ne i p) ?_ ?_
  · have same : (i ≐ p) :: Γ ⊢[PRAAx] entry (cell M i c) l ≐ entry (cell M p c) l :=
      entry_congr (entry_congr (entry_congr (.eqRefl M) Prf.hyp0) (.eqRefl c)) (.eqRefl l)
    have atPivot := monic_scaled_carry_pivot_at q D F S A a m c c l hq hD hF hc hp hl
    have source := source_column_at A m c p hp
    have eq := congrAp2 remF (congrMul (.eqRefl a) (entry_congr source.eqSymm (.eqRefl l))) (.eqRefl (modulus P))
    exact same.eqTrans (atPivot.wk.eqTrans (eq.wk.eqTrans (sel_one (eqb_of_eq Prf.hyp0)).eqSymm))
  · have same := scaled_carry_nonpivot_at P C A a m c i c hi.wk hc.wk
      (Prf.hyp0 : neg (i ≐ p) :: Γ ⊢[PRAAx] neg (i ≐ p))
    have clear := monic_carry_shear_source_column_zero q D F S A a m c i l hq.wk hD.wk hi.wk hc.wk hp.wk Prf.hyp0 hl.wk
    exact (entry_congr same (.eqRefl l)).eqTrans (clear.eqTrans
      (chosen_pivot_clears_column P C A a m c i l pos.wk hp.wk hi.wk hl.wk Prf.hyp0).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryScale
