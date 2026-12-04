import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthResidueLaplace
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthResidueOrderedMinor
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthResidueRowSign

/-!
# Expand the computed residue determinant at an arbitrary pivot row

The cleared column has one live entry. Both the cofactor sign and the
ordered smaller table are read from the original pivot addresses.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResiduePivotLaplace

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantLastRowProduct (minorTable)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot slot_bound slot_different)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant residue_determinant_coordinate_reduced)
open HeckeColengthResidueLaplace (monic_residue_one_column_laplace)
open HeckeColengthResidueMinorBlock (clearedBeforeLastRow)
open HeckeColengthResidueMinorSign (residueSignBit subst_residueSignBit residue_sign_add_bits)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor moved_residue_minor_is_ordered)
open HeckeColengthResidueRowLayout (moved_residue_last_row moved_residue_other_row)
open HeckeColengthResidueRowMovement (moveResidueRow subst_moveResidueRow)
open HeckeColengthResidueRowSign (move_residue_row_determinant_sign)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open TerminalJetResidueProducts (zeroCoordinates subst_zeroCoordinates zero_coordinates_congr)

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Every live entry in the selected column away from the pivot row is zero. -/
def clearedOutsidePivot (A m p c D : PTm k) : Fm PTm k :=
  .all (lt (var 0) (succ (Syn.shift m)) ⟶ neg (var 0 ≐ Syn.shift p) ⟶
    zeroCoordinates (cell (Syn.shift A) (var 0) (Syn.shift c)) (Syn.shift D))

ipra_subst clearedOutsidePivot [subst_zeroCoordinates, subst_cell, Syn.subst_shift, Syn.shift_subst]

private theorem cleared_after_movement (A m p c D : PTm k)
    (hp : Γ ⊢[PRAAx] lt p (succ m)) (hc : Γ ⊢[PRAAx] lt c (succ m))
    (h : Γ ⊢[PRAAx] clearedOutsidePivot A m p c D) :
    Γ ⊢[PRAAx] clearedBeforeLastRow (moveResidueRow A (succ m) p (monus m p)) m c D := by
  refine .allI (.impI ?_)
  let r : PTm (k+1) := var 0
  let A' := Syn.shift A
  let m' := Syn.shift m
  let p' := Syn.shift p
  let c' := Syn.shift c
  let D' := Syn.shift D
  let Δ := lt r m' :: Γ.map Fm.shift
  have hr : Δ ⊢[PRAAx] lt r m' := Prf.hyp0
  have hp' : Δ ⊢[PRAAx] lt p' (succ m') := by
    simpa only [Δ, p', m', Syn.shift, ConciseIPRA.PTm.subst_succ] using (Order.shift_lt hp).wk
  have hc' : Δ ⊢[PRAAx] lt c' (succ m') := by
    simpa only [Δ, c', m', Syn.shift, ConciseIPRA.PTm.subst_succ] using (Order.shift_lt hc).wk
  have clear : Δ ⊢[PRAAx] zeroCoordinates (cell A' (slot p' r) c') D' := by
    have shifted : Δ ⊢[PRAAx] clearedOutsidePivot A' m' p' c' D' := by
      simpa only [Δ, A', m', p', c', D', Fm.shift, Syn.shift, subst_clearedOutsidePivot] using h.shift.wk
    have atRow : Δ ⊢[PRAAx] lt (slot p' r) (succ m') ⟶ neg (slot p' r ≐ p') ⟶
        zeroCoordinates (cell A' (slot p' r) c') D' := by
      ipra_simpa_inst [clearedOutsidePivot, Fm.subst_imp, Fm.subst_eq, subst_neg,
        subst_lt, subst_cell, subst_zeroCoordinates, ConciseIPRA.PTm.subst_succ] using
        Prf.allE (slot p' r) shifted
    exact (atRow.impE (slot_bound m' p' r hr)).impE (slot_different p' r)
  have read := moved_residue_other_row A' m' p' r c' hp' hr hc'
  simpa only [Δ, r, A', m', p', c', D', Syn.shift, subst_moveResidueRow, PTm.subst_monus,
    ConciseIPRA.PTm.subst_succ] using zero_coordinates_congr D' read.eqSymm clear

private theorem sign_congr (q : PTm k) {a b : PTm k} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] residueSignBit q a ≐ residueSignBit q b := by
  ipra_congr (residueSignBit (var 0) (var 1) : PTm 2) with [.eqRefl q, h]

private theorem signed_nested (q a b x : PTm k) (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ one)) (hb : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ one)) :
    Γ ⊢[PRAAx] rem (residueSignBit q a * rem (residueSignBit q b * x) q) q ≐
      rem (residueSignBit q (par (a+b)) * x) q := by
  have pos := Common.pos_of_one_le hq
  exact (rem_mul_congr pos (.eqRefl _) (rem_rem' _ pos)).eqTrans
    ((congrAp2 remF (mul_assoc _ _ _).eqSymm (.eqRefl q)).eqTrans
      (rem_mul_congr pos (residue_sign_add_bits q a b hq ha hb).eqSymm (.eqRefl _)))

private theorem parity_double (a : PTm k) : Γ ⊢[PRAAx] par (a+a) ≐ zero :=
  (congrAp1 parF (by ipra_ring : Γ ⊢[PRAAx] a+a ≐ zero+two*a)).eqTrans ((par_add_two zero a).eqTrans par_zero)

private theorem pivot_sign (m p c N : PTm k) (length : Γ ⊢[PRAAx] p+N ≐ m) :
    Γ ⊢[PRAAx] par (par N+par (m+c)) ≐ par (p+c) := by
  have sum : Γ ⊢[PRAAx] N+(m+c) ≐ (p+c)+two*N :=
    (congrAdd (.eqRefl N) (congrAdd length.eqSymm (.eqRefl c))).eqTrans (by ipra_ring)
  exact (par_add N (m+c)).eqSymm.eqTrans ((congrAp1 parF sum).eqTrans (par_add_two (p+c) N))

/-- The original determinant at width m+1 has the cofactor expansion
using the selected source row and its ordered deleted residue table. -/
theorem monic_residue_pivot_laplace (q D F S U A m p c l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hp : Γ ⊢[PRAAx] lt p (succ m)) (hc : Γ ⊢[PRAAx] lt c (succ m)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let q₀ := modulus P
    let T := productTable P C
    let D₀ := width P
    (Γ ⊢[PRAAx] lt l D₀) →
    (Γ ⊢[PRAAx] clearedOutsidePivot A m p c D₀) →
    (Γ ⊢[PRAAx] entry (residueDeterminant q₀ T D₀ U A (succ m)) l ≐
      rem (residueSignBit q₀ (par (p+c)) *
        entry (productVector q₀ T D₀ (cell A p c)
          (residueDeterminant q₀ T D₀ U (orderedResidueMinor A m p c) m)) l) q₀) := by
  intro C P q₀ T D₀ hl cleared
  let N := monus m p
  let B := moveResidueRow A (succ m) p N
  let determinant G := entry (residueDeterminant q₀ T D₀ U G (succ m)) l
  let product G K := entry (productVector q₀ T D₀ K (residueDeterminant q₀ T D₀ U G m)) l
  let s := residueSignBit q₀ (par N)
  let b := residueSignBit q₀ (par (m+c))
  let x := product (orderedResidueMinor A m p c) (cell A p c)
  have positive : Γ ⊢[PRAAx] le one q₀ := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have length : Γ ⊢[PRAAx] p+N ≐ m := (eq_add_of_le (Order.le_of_lt_succ hp)).eqSymm
  have live : Γ ⊢[PRAAx] lt (p+N) (succ m) := lt_congr length.eqSymm (.eqRefl (succ m)) (Order.lt_succ_of_le (le_refl m))
  have moved : Γ ⊢[PRAAx] determinant B ≐ rem (s*determinant A) q₀ :=
    move_residue_row_determinant_sign q₀ T D₀ U A (succ m) p N l positive hl live
  have cofactor : Γ ⊢[PRAAx] product (minorTable B m c) (cell B m c) ≐ x := by
    unfold product x
    ipra_congr (entry (productVector (var 0) (var 1) (var 2) (var 3)
      (residueDeterminant (var 0) (var 1) (var 2) (var 4) (var 5) (var 6))) (var 7) : PTm 8)
      with [.eqRefl q₀, .eqRefl T, .eqRefl D₀, moved_residue_last_row A m p c hp hc, .eqRefl U,
        moved_residue_minor_is_ordered A m p c hp, .eqRefl m, .eqRefl l]
  have fromLast : Γ ⊢[PRAAx] determinant B ≐ rem (b*x) q₀ :=
    (monic_residue_one_column_laplace q D F S U B m c l hq hD hF hc hl
      (cleared_after_movement A m p c D₀ hp hc cleared)).eqTrans
      (congrAp2 remF (congrMul (.eqRefl b) cofactor) (.eqRefl q₀))
  have undo : Γ ⊢[PRAAx] rem (s*determinant B) q₀ ≐ determinant A :=
    (congrAp2 remF (congrMul (.eqRefl s) moved) (.eqRefl q₀)).eqTrans
      ((signed_nested q₀ (par N) (par N) (determinant A) positive (par_cases N) (par_cases N)).eqTrans
        ((congrAp2 remF ((congrMul (sel_zero (parity_double (par N))) (.eqRefl (determinant A))).eqTrans
          (one_mul _)) (.eqRefl q₀)).eqTrans (residue_determinant_coordinate_reduced q₀ T D₀ U A (succ m) l positive hl)))
  exact undo.eqSymm.eqTrans ((congrAp2 remF (congrMul (.eqRefl s) fromLast) (.eqRefl q₀)).eqTrans
    ((signed_nested q₀ (par N) (par (m+c)) x positive (par_cases N) (par_cases (m+c))).eqTrans
      (congrAp2 remF (congrMul (sign_congr q₀ (pivot_sign m p c N length)) (.eqRefl x)) (.eqRefl q₀))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResiduePivotLaplace
