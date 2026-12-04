import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryClearance

/-! A shear and its original opposite coefficient undo one another in
the literal residue algebra, at every kept coordinate. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithUndoCorrection

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthCarryClearance (negative_word_is_scaled add_negative_remainder)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (negativeWord)
open HeckeColengthResidueAdd (sumVector sum_vector_at)
open HeckeColengthResidueAlgebra (productVector product_vector_at)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalJetResidueProducts (product_coordinate_scale_left)

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The original opposite quotient coefficient contributes the
negative of the positive correction against the same pivot entry. -/
theorem negative_correction_at (P C W Y l : PTm k)
    (positive : Γ ⊢[PRAAx] le one (modulus P)) (live : Γ ⊢[PRAAx] lt l (width P)) :
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let plus := productVector Q T d (residueWordVector Q d W) Y
    let minus := productVector Q T d (negativeWord P W) Y
    Γ ⊢[PRAAx] entry minus l ≐ rem (monus Q one * entry plus l) Q := by
  intro Q d T plus minus
  let R := residueWordVector Q d W
  let N := negativeWord P W
  have negative := negative_word_is_scaled P W positive
  exact (product_vector_at Q T d N Y l live).eqTrans
    ((product_coordinate_scale_left Q T d R N Y (monus Q one) l positive negative).eqTrans
      (congrAp2 remF (congrMul (.eqRefl (monus Q one)) (product_vector_at Q T d R Y l live).eqSymm) (.eqRefl Q)))

/-- Adding back the positive correction cancels the original Smith
shear at every live coordinate of the exact target vector. -/
theorem smith_undo_correction_at (P C W X Y l : PTm k)
    (positive : Γ ⊢[PRAAx] le one (modulus P)) (live : Γ ⊢[PRAAx] lt l (width P)) :
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let plus := productVector Q T d (residueWordVector Q d W) Y
    let minus := productVector Q T d (negativeWord P W) Y
    Γ ⊢[PRAAx] entry (sumVector Q d (sumVector Q d X minus) plus) l ≐ rem (entry X l) Q := by
  intro Q d T plus minus
  let x := entry X l
  let y := entry plus l
  let z := entry minus l
  let middle := sumVector Q d X minus
  have pos := Common.pos_of_one_le positive
  have negative := negative_correction_at P C W Y l positive live
  have cancel : Γ ⊢[PRAAx] rem (z+y) Q ≐ zero :=
    (congrAp2 remF ((add_comm z y).eqTrans (congrAdd (.eqRefl y) negative)) (.eqRefl Q)).eqTrans
      (add_negative_remainder Q y positive)
  have regroup : Γ ⊢[PRAAx] rem ((x+z)+y) Q ≐ rem x Q :=
    (congrAp2 remF (add_assoc x z y) (.eqRefl Q)).eqTrans
      ((rem_add_congr pos (.eqRefl (rem x Q)) (cancel.eqTrans (rem_zero Q).eqSymm)).eqTrans
        (congrAp2 remF (add_zero x) (.eqRefl Q)))
  have inner := (congrAp2 remF (congrAdd (sum_vector_at Q d X minus l live) (.eqRefl y)) (.eqRefl Q)).eqTrans
    (rem_add_congr pos (rem_rem' _ pos) (.eqRefl (rem y Q)))
  exact (sum_vector_at Q d middle plus l live).eqTrans (inner.eqTrans regroup)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithUndoCorrection
