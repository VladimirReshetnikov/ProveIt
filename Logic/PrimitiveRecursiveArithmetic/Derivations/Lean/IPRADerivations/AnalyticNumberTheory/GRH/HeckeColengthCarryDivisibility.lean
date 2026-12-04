import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthCarryCoefficientAction
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthNormalizedColumn
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthPrimePrecision

/-!
# Preserve earlier prime-power restrictions through the original carry

Each old column constraint is preserved by the actual shear and by the
scaled pivot row, at the same precision as the original coefficient table.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryDivisibility

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthCarryCoefficientAction (monic_scaled_carry_matrix_action_at
  monic_carry_dot_at_pivot monic_carry_dot_at_nonpivot)
open HeckeColengthCarryCoefficientSum (carryDotSum)
open HeckeColengthCarryScale (scaledCarryTable)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthNormalizedColumn (divisibleResidueRow)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (sourceColumn)
open HeckeColengthPivotSelection (choosePivot carryColumn)
open HeckeColengthPrimePrecision (rem_of_multiple_precision product_vector_prime_precision_at)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (productVector product_vector_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts
  (equalResidues product_coordinate_congr_residues product_coordinate_zero zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 510000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem divisible_residue_at (q D b A l : PTm k)
    (h : Γ ⊢[PRAAx] divisibleResidueRow q D b A) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] rem (entry A l) b ≐ zero := by
  have atCoord : Γ ⊢[PRAAx] lt l D ⟶ lt (entry A l) q ⋏ rem (entry A l) b ≐ zero := by
    ipra_simpa_inst [divisibleResidueRow, Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt, subst_entry,
      subst_ap2, ConciseIPRA.PTm.subst_zero] using Prf.allE l h
  exact (atCoord.impE hl).andE₂

private theorem equal_zero_of_divisible (q D b A : PTm k)
    (h : Γ ⊢[PRAAx] divisibleResidueRow q D b A) :
    Γ ⊢[PRAAx] equalResidues b D A (digitRows b D zero) := by
  refine .allI (.impI ?_)
  let b' := Syn.shift b
  let D' := Syn.shift D
  let A' := Syn.shift A
  let l : PTm (k+1) := var 0
  let Δ := lt l D' :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt l D' := Prf.hyp0
  have row : Δ ⊢[PRAAx] divisibleResidueRow (Syn.shift q) D' b' A' := by
    simpa only [Δ, b', D', A', Fm.shift, Syn.shift, HeckeColengthNormalizedColumn.subst_divisibleResidueRow] using h.shift.wk
  have left := divisible_residue_at (Syn.shift q) D' b' A' l row live
  have right := zero_coordinates_at (digitRows b' D' zero) D' l (packed_zero_coordinates b' D') live
  simpa only [Δ, b', D', A', l, Syn.shift, subst_digitRows, ConciseIPRA.PTm.subst_zero] using
    left.eqTrans (((congrAp2 remF right (.eqRefl b')).eqTrans (rem_zero b')).eqSymm)

private theorem product_rem_zero_of_divisible (q D b t T A B l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (precision : Γ ⊢[PRAAx] q ≐ b*t)
    (hl : Γ ⊢[PRAAx] lt l D) (h : Γ ⊢[PRAAx] divisibleResidueRow q D b B) :
    Γ ⊢[PRAAx] rem (entry (productVector q T D A B) l) b ≐ zero := by
  let Z := digitRows b D zero
  have same : Γ ⊢[PRAAx] equalResidues b D A A := .allI (.impI (.eqRefl _))
  have vanishes := packed_zero_coordinates (Γ := Γ) b D
  exact (product_vector_prime_precision_at q b t T D A B l hq hb precision hl).eqTrans
    ((product_vector_at b T D A B l hl).eqTrans
      ((product_coordinate_congr_residues b T D A B A Z l hb same (equal_zero_of_divisible q D b B h)).eqTrans
        (product_coordinate_zero b T D A Z l (.orI₂ vanishes))))

/-- The actual square carrier preserves a prime-power restriction of
the right operand in any column, with no requirement on the operand width. -/
theorem monic_carry_dot_preserves_divisibility_at (q D F S A R a n c i j l b t : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i n) (hb : Γ ⊢[PRAAx] le one b) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let p := choosePivot P C (sourceColumn A n c) n
    let M := carryColumn P C A a n c
    (Γ ⊢[PRAAx] Q ≐ b*t) →
    (Γ ⊢[PRAAx] lt p n) →
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] divisibleResidueRow Q d b (cell R i j)) →
    (Γ ⊢[PRAAx] divisibleResidueRow Q d b (cell R p j)) →
    (Γ ⊢[PRAAx] rem (rem (carryDotSum P C M R n i j l) Q) b ≐ zero) := by
  intro C P Q d p M precision hp hl row pivot
  let X := cell R i j
  let Y := cell R p j
  let K := cell M i p
  let T := productTable P C
  let V := productVector Q T d K Y
  have hQ := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have pos := Common.pos_of_one_le hb
  have divideRow := divisible_residue_at Q d b X l row hl
  have dividePivot := divisible_residue_at Q d b Y l pivot hl
  refine .orE (eq_or_ne i p) ?_ ?_
  · have scale := monic_carry_dot_at_pivot q D F S A R a n c i j l hq.wk hD.wk hF.wk hi.wk hp.wk hl.wk Prf.hyp0
    have reduce := rem_of_multiple_precision Q b t (a*entry Y l) hQ hb precision
    have zeroed : Γ ⊢[PRAAx] rem (a*entry Y l) b ≐ zero :=
      (rem_mul_congr pos (.eqRefl _) (dividePivot.eqTrans (rem_zero b).eqSymm)).eqTrans
        ((congrAp2 remF (mul_zero _) (.eqRefl b)).eqTrans (rem_zero b))
    exact (congrAp2 remF scale (.eqRefl b)).eqTrans (reduce.eqTrans zeroed).wk
  · have shear := monic_carry_dot_at_nonpivot q D F S A R a n c i j l hq.wk hD.wk hF.wk hi.wk hp.wk hl.wk Prf.hyp0
    have prod := product_rem_zero_of_divisible Q d b t T K Y l hQ hb precision hl pivot
    have reduce := rem_of_multiple_precision Q b t (entry X l + entry V l) hQ hb precision
    have zeroed : Γ ⊢[PRAAx] rem (entry X l + entry V l) b ≐ zero :=
      (rem_add_congr pos (divideRow.eqTrans (rem_zero b).eqSymm) (prod.eqTrans (rem_zero b).eqSymm)).eqTrans
        ((congrAp2 remF (add_zero zero) (.eqRefl b)).eqTrans (rem_zero b))
    exact (congrAp2 remF shear (.eqRefl b)).eqTrans (reduce.eqTrans zeroed).wk

/-- In the actual carrying program, every old divisibility condition is
preserved once its divisor is within the packet precision. -/
theorem monic_scaled_carry_preserves_divisibility_at (q D F S A a m c i j l b t : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hb : Γ ⊢[PRAAx] le one b) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let p := choosePivot P C (sourceColumn A m c) m
    (Γ ⊢[PRAAx] Q ≐ b*t) →
    (Γ ⊢[PRAAx] lt p m) →
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] divisibleResidueRow Q d b (cell A i j)) →
    (Γ ⊢[PRAAx] divisibleResidueRow Q d b (cell A p j)) →
    (Γ ⊢[PRAAx] rem (entry (cell (scaledCarryTable P C A a m c) i j) l) b ≐ zero) := by
  intro C P Q d p precision hp hl row pivot
  have read := monic_scaled_carry_matrix_action_at q D F S A a m c i j l hq hD hF hi hj hp hl
  exact (congrAp2 remF read (.eqRefl b)).eqTrans
    (monic_carry_dot_preserves_divisibility_at q D F S A A a m c i j l b t hq hD hF hi hb
      precision hp hl row pivot)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryDivisibility
