import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithEliminationDeterminant

/-! Read the two paid Smith guards at any live computed stage, with the
actual width written as the successor of the ordered residual width. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithPaidStage

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthNormalizedColumn (divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit smith_canonical_bit_reflect)
open HeckeColengthSmithElimination (smithElimination smithState smithStateField)
open HeckeColengthSmithEliminationCanonical (smith_elimination_canonical state_canonical_at_width)
open HeckeColengthSmithEliminationDeterminant
  (smithStateDeterminant smithDeterminantPaid monic_smith_paid_elimination_determinant)
open HeckeColengthSmithEliminationWidth (smith_elimination_width_succ)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells smithMatrixMinimum)
open HeckeColengthSmithPaidPivot (monic_paid_smith_pivot_strict)

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The literal original determinant payment supplies canonical
digits and a strict global valuation at any live computed stage. -/
theorem monic_smith_paid_stage_guards (p D S A n U H W t : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (live : Γ ⊢[PRAAx] lt t n) :
    let cap := succ H
    let q := pw p cap
    let C := monicProductWord q D (prescribedMonicWord p cap D)
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let state := smithElimination P C p cap A n U t
    let M := smithStateField state 0
    let w := succ (pred (smithStateField state 1))
    (Γ ⊢[PRAAx] smithCanonicalBit Q d A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d one (smithMatrixCells M w) (w*w) ⋏
      lt (smithMatrixMinimum p cap d M w) cap) := by
  intro cap q C P Q d state M w input paid
  let m := pred (smithStateField state 1)
  let V := smithStateField state 3
  let T := productTable P C
  let initial := smithStateDeterminant P C U (smithState A n zero U)
  let current := productVector Q T d V (residueDeterminant Q T d U M w)
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have hp := le_trans le_one_two (prime_of_test hpc).andE₁
  have hd := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  have width := smith_elimination_width_succ P C p cap A n U t live
  have stateCanon := smith_elimination_canonical P C p cap A n U t hp hd fields.andE₁ (le_of_lt live) input
  have canon := (smith_canonical_bit_reflect Q d M w).iffMp (state_canonical_at_width P state w width stateCanon)
  have invariance := monic_smith_paid_elimination_determinant p D S A n U H W t hpc hD found (le_of_lt live) input paid
  have read : Γ ⊢[PRAAx] smithStateDeterminant P C U state ≐ current := by
    unfold smithStateDeterminant current
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3)
      (residueDeterminant (var 0) (var 1) (var 2) (var 4) (var 5) (var 6)) : PTm 7)
      with [.eqRefl Q, .eqRefl T, .eqRefl d, .eqRefl V, .eqRefl U, .eqRefl M, width]
  have value : Γ ⊢[PRAAx] current ≐ initial := read.eqSymm.eqTrans invariance
  have prod : Γ ⊢[PRAAx] productVector Q T d current W ≐ productVector Q T d initial W := by
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl Q, .eqRefl T, .eqRefl d, value, .eqRefl W]
  exact .andI canon (monic_paid_smith_pivot_strict p D S H M w U V W hpc hD
    (Order.succ_le_succ (zero_le m)) canon (prod.eqTrans paid))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithPaidStage
