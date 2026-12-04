import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthColumnPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixIdentity

/-! The actual cumulative coefficient matrix for the original carrying prefix. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCoefficientPrefix

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthCarryPrefix (subst_carryColumn)
open HeckeColengthColumnPrefix (carryColumnPrefix subst_carryColumnPrefix)
open HeckeColengthPivotSelection (carryColumn)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct subst_residueMatrixProduct)

set_option autoImplicit false
set_option maxHeartbeats 510000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The next original coefficient matrix acts on the accumulated
coefficient witness, with its pivot taken from the actual source stage. -/
def coefficientCarryStep (P C A p E m i K : PTm k) : PTm k :=
  let B := carryColumnPrefix P C A p E m i
  let M := carryColumn P C B (pw p (entry E i)) m i
  residueMatrixProduct P C M K m
ipra_subst coefficientCarryStep [subst_carryColumnPrefix, subst_carryColumn, subst_residueMatrixProduct,
  pw, subst_ap2, subst_entry]

private def coefficientData (P C A p E m : PTm k) : PTm k := pairVector 5 ![P,C,A,p,E,m]
ipra_subst coefficientData [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 6) : PTm k := pairVectorField 5 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 6) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 5 x i

private theorem field_at (P C A p E m : PTm k) (i : Fin 6) :
    Γ ⊢[PRAAx] field (coefficientData P C A p E m) i ≐ ![P,C,A,p,E,m] i :=
  pairVectorField_eq 5 ![P,C,A,p,E,m] (.eqRefl _) i

private def coefficientBase : PTm 1 := residueIdentity (field (var 0) 0) (field (var 0) 5)
private def coefficientStep : PTm 3 :=
  let x := var 2
  coefficientCarryStep (field x 0) (field x 1) (field x 2) (field x 3) (field x 4) (field x 5) (var 0) (var 1)

/-- Multiply the actual successive coefficient matrices, starting with
the original packet's identity. -/
def carryCoefficientPrefix (P C A p E m N : PTm k) : PTm k :=
  ap2 (rec2 coefficientBase coefficientStep) N (coefficientData P C A p E m)
ipra_subst carryCoefficientPrefix [subst_ap2, subst_coefficientData]

theorem carry_coefficient_prefix_zero (P C A p E m : PTm k) :
    Γ ⊢[PRAAx] carryCoefficientPrefix P C A p E m zero ≐ residueIdentity P m := by
  refine (rec2_zero coefficientBase coefficientStep (coefficientData P C A p E m)).eqTrans ?_
  simp only [coefficientBase, subst_residueIdentity, subst_field, Syn.subst_var, Matrix.cons_val_zero]
  ipra_congr (residueIdentity (var 0) (var 1) : PTm 2)
    with [field_at P C A p E m 0, field_at P C A p E m 5]

theorem carry_coefficient_prefix_succ (P C A p E m i : PTm k) :
    Γ ⊢[PRAAx] carryCoefficientPrefix P C A p E m (succ i) ≐
      coefficientCarryStep P C A p E m i (carryCoefficientPrefix P C A p E m i) := by
  refine (rec2_succ coefficientBase coefficientStep i (coefficientData P C A p E m)).eqTrans ?_
  simp only [coefficientStep, subst_coefficientCarryStep, subst_field, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let x := coefficientData P C A p E m
  let K := carryCoefficientPrefix P C A p E m i
  change Γ ⊢[PRAAx] coefficientCarryStep (field x 0) (field x 1) (field x 2) (field x 3) (field x 4) (field x 5) i K ≐
    coefficientCarryStep P C A p E m i K
  ipra_congr (coefficientCarryStep (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [field_at P C A p E m 0, field_at P C A p E m 1, field_at P C A p E m 2, field_at P C A p E m 3,
      field_at P C A p E m 4, field_at P C A p E m 5, .eqRefl i, .eqRefl K]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCoefficientPrefix
