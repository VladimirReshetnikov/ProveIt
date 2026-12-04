import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryClearance
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryCoefficientDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthPrimePrecision

/-! The literal column carry acts on families of independent length and projection rank. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRectangularCarry

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthCarryClearance (monic_carry_clearing_sum_at)
open HeckeColengthCarryCoefficientAction (monic_carry_dot_at_pivot monic_carry_dot_at_nonpivot)
open HeckeColengthCarryCoefficientDeterminant (monic_carry_coefficient_mul_det_at)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (sourceColumn unitVector)
open HeckeColengthPivotSelection (choosePivot carryColumn)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueMatrixProduct
  (residueMatrixProduct residueMatrixProductRect residue_matrix_product_rect_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 520000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The original restriction is enforced on its actual projected
column even when its index exceeds the size of the family. The
same square left coefficient matrix scales the determinant of the
accumulated carrying certificate. -/
theorem monic_rectangular_carry_column_at (q D F S A K a n r c i l t : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i n) (hc : Γ ⊢[PRAAx] lt c r) (ha : Γ ⊢[PRAAx] le one a) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let p := choosePivot P C (sourceColumn A n c) n
    let M := carryColumn P C A a n c
    let B := residueMatrixProductRect P C M A n r
    let det X := residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P) X n
    (Γ ⊢[PRAAx] modulus P ≐ a*t) →
    (Γ ⊢[PRAAx] lt p n) → (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] rem (entry (cell B i c) l) a ≐ zero ⋏
      entry (det (residueMatrixProduct P C M K n)) l ≐ rem (a * entry (det K) l) (modulus P)) := by
  intro C P p M B det precise live hl
  let Q := modulus P
  have hQ := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have read := residue_matrix_product_rect_at P C M A n r i c l hi hc hl
  have detScale := monic_carry_coefficient_mul_det_at q D F S (unitVector P) A K a n c l hq hD hF live hl
  refine .andI (.orE (eq_or_ne i p) ?_ ?_) detScale
  · have atPivot := monic_carry_dot_at_pivot q D F S A A a n c i c l hq.wk hD.wk hF.wk hi.wk live.wk hl.wk
      Prf.hyp0
    let x := entry (cell A p c) l
    have exactMod := rem_of_multiple_precision Q a t (a*x) hQ ha precise
    have multiple := (congrAp2 remF (zero_add (a*x)).eqSymm (.eqRefl a)).eqTrans
      ((rem_add_mul' (Common.pos_of_one_le ha)).eqTrans (rem_zero a))
    exact (congrAp2 remF (read.wk.eqTrans atPivot) (.eqRefl a)).eqTrans ((exactMod.eqTrans multiple).wk)
  · have nonpivot := monic_carry_dot_at_nonpivot q D F S A A a n c i c l hq.wk hD.wk hF.wk hi.wk live.wk hl.wk
      Prf.hyp0
    have clear := monic_carry_clearing_sum_at q D F S A a n c i l hq.wk hD.wk hi.wk live.wk Prf.hyp0 hl.wk
    exact (congrAp2 remF (read.wk.eqTrans (nonpivot.eqTrans clear)) (.eqRefl a)).eqTrans (rem_zero a)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRectangularCarry
