import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResiduePivotLaplace

/-! The unit diagonal argument starts by reading the literal
first-column Laplace product of a triangular residue matrix. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueFirstPivotProduct

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (productVector product_vector_at)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueMinorSign (residueSignBit)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor)
open HeckeColengthResiduePivotLaplace (clearedOutsidePivot monic_residue_pivot_laplace)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open TerminalJetResidueProducts (productCoordinate)

set_option autoImplicit false
set_option maxHeartbeats 690000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- A residue matrix with a cleared first column has determinant
equal to its first pivot times the determinant of the ordered tail. -/
theorem monic_residue_first_pivot_product_at (q D F S U A m l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] clearedOutsidePivot A m zero zero d) →
    (Γ ⊢[PRAAx] entry (residueDeterminant Q T d U A (succ m)) l ≐
      entry (productVector Q T d (cell A zero zero)
        (residueDeterminant Q T d U (orderedResidueMinor A m zero zero) m)) l) := by
  intro C P Q d T hl cleared
  let tail := orderedResidueMinor A m zero zero
  let X := cell A zero zero
  let Y := residueDeterminant Q T d U tail m
  let z := entry (productVector Q T d X Y) l
  have head : Γ ⊢[PRAAx] lt zero (succ m) := Order.lt_succ_of_le (zero_le m)
  have read := monic_residue_pivot_laplace q D F S U A m zero zero l hq hD hF head head hl cleared
  have sign : Γ ⊢[PRAAx] residueSignBit Q (par (zero+zero)) ≐ one := by
    unfold residueSignBit
    exact sel_zero ((congrAp1 parF (zero_add zero)).eqTrans par_zero)
  have pos := Common.pos_of_one_le (raw_packet_modulus_positive q D C S (le_trans le_one_two hq))
  have reduced := product_vector_at Q T d X Y l hl
  unfold productCoordinate at reduced
  have id : Γ ⊢[PRAAx] rem z Q ≐ z :=
    (congrAp2 remF reduced (.eqRefl Q)).eqTrans ((rem_rem' _ pos).eqTrans reduced.eqSymm)
  have term := (congrMul sign (.eqRefl z)).eqTrans (one_mul z)
  exact read.eqTrans ((congrAp2 remF term (.eqRefl Q)).eqTrans id)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueFirstPivotProduct
