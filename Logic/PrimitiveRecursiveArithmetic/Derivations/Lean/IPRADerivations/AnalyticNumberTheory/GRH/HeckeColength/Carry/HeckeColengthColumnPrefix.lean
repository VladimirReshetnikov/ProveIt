import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryScale

/-!
# Bounded carrying through successive original columns

Each step uses the exact computed preceding matrix, the next supplied
source exponent and the original selected-pivot carrying operation.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnPrefix

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryScale (scaledCarryTable subst_scaledCarryTable monic_scaled_carry_determinant_at)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (sourceColumn unitVector)
open HeckeColengthPivotSelection (choosePivot)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def prefixData (P C A p E m : PTm k) : PTm k := pairVector 5 ![P,C,A,p,E,m]
ipra_subst prefixData [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 6) : PTm k := pairVectorField 5 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 6) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 5 x i

private theorem field_at (P C A p E m : PTm k) (i : Fin 6) :
    Γ ⊢[PRAAx] field (prefixData P C A p E m) i ≐ ![P,C,A,p,E,m] i :=
  pairVectorField_eq 5 ![P,C,A,p,E,m] (.eqRefl _) i

private def prefixBase : PTm 1 := field (var 0) 2
private def prefixStep : PTm 3 :=
  let x := var 2
  scaledCarryTable (field x 0) (field x 1) (var 1)
    (pw (field x 3) (entry (field x 4) (var 0))) (field x 5) (var 0)

/-- Carry the first `N` source coordinates using the diagonal exponent
word `E`. -/
def carryColumnPrefix (P C A p E m N : PTm k) : PTm k :=
  ap2 (rec2 prefixBase prefixStep) N (prefixData P C A p E m)

ipra_subst carryColumnPrefix [subst_ap2, subst_prefixData]

theorem carry_column_prefix_zero (P C A p E m : PTm k) :
    Γ ⊢[PRAAx] carryColumnPrefix P C A p E m zero ≐ A := by
  refine (rec2_zero prefixBase prefixStep (prefixData P C A p E m)).eqTrans ?_
  simp only [prefixBase, subst_field, Syn.subst_var, Matrix.cons_val_zero]
  exact field_at P C A p E m 2

theorem carry_column_prefix_succ (P C A p E m N : PTm k) :
    Γ ⊢[PRAAx] carryColumnPrefix P C A p E m (succ N) ≐ scaledCarryTable P C
      (carryColumnPrefix P C A p E m N) (pw p (entry E N)) m N := by
  refine (rec2_succ prefixBase prefixStep N (prefixData P C A p E m)).eqTrans ?_
  simp only [prefixStep, subst_scaledCarryTable, pw, subst_ap2, subst_entry, subst_field, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let x := prefixData P C A p E m
  let B := carryColumnPrefix P C A p E m N
  change Γ ⊢[PRAAx] scaledCarryTable (field x 0) (field x 1) B (pw (field x 3) (entry (field x 4) N)) (field x 5) N ≐
    scaledCarryTable P C B (pw p (entry E N)) m N
  ipra_congr (scaledCarryTable (var 0) (var 1) (var 2) (pw (var 3) (entry (var 4) (var 6))) (var 5) (var 6) : PTm 7)
    with [field_at P C A p E m 0, field_at P C A p E m 1, .eqRefl B, field_at P C A p E m 3,
      field_at P C A p E m 4, field_at P C A p E m 5, .eqRefl N]

/-- The next determinant is scaled by the scheduled source power when
its pivot is live on the actual preceding computed matrix. -/
theorem monic_column_prefix_successor_det_at (q D F S A p E m N l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let B := carryColumnPrefix P C A p E m N
    let B' := carryColumnPrefix P C A p E m (succ N)
    let det V := residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P) V m
    (Γ ⊢[PRAAx] lt (choosePivot P C (sourceColumn B m N) m) m) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (det B') l ≐ rem (pw p (entry E N) * entry (det B) l) (modulus P)) := by
  intro C P B B' det hp hl
  let a := pw p (entry E N)
  let scaled := scaledCarryTable P C B a m N
  have read : Γ ⊢[PRAAx] B' ≐ scaled := carry_column_prefix_succ P C A p E m N
  have detRead : Γ ⊢[PRAAx] det B' ≐ det scaled := by
    unfold det
    ipra_congr (residueDeterminant (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl (modulus P), .eqRefl (productTable P C), .eqRefl (width P), .eqRefl (unitVector P), read, .eqRefl m]
  exact (entry_congr detRead (.eqRefl l)).eqTrans
    (monic_scaled_carry_determinant_at q D F S (unitVector P) B a m N l hq hD hF hp hl)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnPrefix
