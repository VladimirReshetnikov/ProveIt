import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithClearing
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDeterminantCongruence
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResiduePivotLaplace

/-! The exact determinant after a Smith step uses the actual two-sided
smaller matrix, since the second side cannot change its residues. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithLaplace

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot slot_bound slot_different)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueAlgebra (productVector product_vector_at subst_productVector)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant)
open HeckeColengthResidueDeterminantCongruence (residue_determinant_matrix_congr_at)
open HeckeColengthResidueMatrixCongruence (equalResidueMatrices subst_equalResidueMatrices)
open HeckeColengthResidueMinorSign (residueSignBit)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor subst_orderedResidueMinor ordered_residue_minor_cell_at)
open HeckeColengthResiduePivotLaplace (clearedOutsidePivot subst_clearedOutsidePivot monic_residue_pivot_laplace)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSmithClearing (smithRowClear subst_smithRowClear smithCrossClear subst_smithCrossClear
  smith_cross_clear_survivor_at smith_row_clear_pivot_at monic_smith_row_clear_determinant_at)
open TerminalJetResidueProducts
  (zeroCoordinates subst_zeroCoordinates equalResidues product_coordinate_congr_residues)

set_option autoImplicit false
set_option maxHeartbeats 820000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem cleared_column_at (A m r c d i : PTm k)
    (h : Γ ⊢[PRAAx] clearedOutsidePivot A m r c d)
    (hi : Γ ⊢[PRAAx] lt i (succ m)) (hne : Γ ⊢[PRAAx] neg (i ≐ r)) :
    Γ ⊢[PRAAx] zeroCoordinates (cell A i c) d := by
  have row : Γ ⊢[PRAAx] lt i (succ m) ⟶ neg (i ≐ r) ⟶ zeroCoordinates (cell A i c) d := by
    ipra_simpa_inst [clearedOutsidePivot, Fm.subst_imp, Fm.subst_eq, subst_neg, subst_lt, subst_cell,
      subst_zeroCoordinates, ConciseIPRA.PTm.subst_succ] using Prf.allE i h
  exact (row.impE hi).impE hne

private theorem smith_deleted_coordinate_rem (P C A r c m i j l : PTm k)
    (hQ : Γ ⊢[PRAAx] le one (modulus P)) (hc : Γ ⊢[PRAAx] lt c (succ m))
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let B := smithRowClear P C A r c (succ m)
    let X := smithCrossClear P C A r c (succ m)
    let Q := modulus P
    (Γ ⊢[PRAAx] clearedOutsidePivot B m r c (width P)) →
    (Γ ⊢[PRAAx] rem (entry (cell (orderedResidueMinor B m r c) i j) l) Q ≐
      rem (entry (cell (orderedResidueMinor X m r c) i j) l) Q) := by
  intro B X Q cleared
  let a := slot r i
  let b := slot c j
  have ar := slot_bound m r i hi
  have bc := slot_bound m c j hj
  have zeros := cleared_column_at B m r c (width P) a cleared ar (slot_different r i)
  have survivor := smith_cross_clear_survivor_at P C A r c (succ m) a b l hc ar bc (slot_different c j) hl zeros
  have left := entry_congr (ordered_residue_minor_cell_at B m r c i j hi hj) (.eqRefl l)
  have right := entry_congr (ordered_residue_minor_cell_at X m r c i j hi hj) (.eqRefl l)
  exact ((congrAp2 remF (right.eqTrans survivor) (.eqRefl Q)).eqTrans
    ((rem_rem' _ (Common.pos_of_one_le hQ)).eqTrans (congrAp2 remF left.eqSymm (.eqRefl Q)))).eqSymm

/-- The smaller matrix of the two-sided operation has exactly the same
live residues as the first-side cofactor. -/
theorem smith_deleted_residues (P C A r c m : PTm k)
    (hQ : Γ ⊢[PRAAx] le one (modulus P)) (hc : Γ ⊢[PRAAx] lt c (succ m)) :
    let B := smithRowClear P C A r c (succ m)
    let X := smithCrossClear P C A r c (succ m)
    (Γ ⊢[PRAAx] clearedOutsidePivot B m r c (width P)) →
    (Γ ⊢[PRAAx] equalResidueMatrices (modulus P) (width P) m
      (orderedResidueMinor B m r c) (orderedResidueMinor X m r c)) := by
  intro B X cleared
  refine .allI (.impI (.allI (.impI (.allI (.impI ?_)))))
  let P' := Syn.shift (Syn.shift (Syn.shift P))
  let C' := Syn.shift (Syn.shift (Syn.shift C))
  let A' := Syn.shift (Syn.shift (Syn.shift A))
  let r' := Syn.shift (Syn.shift (Syn.shift r))
  let c' := Syn.shift (Syn.shift (Syn.shift c))
  let m' := Syn.shift (Syn.shift (Syn.shift m))
  let i : PTm (k+3) := Syn.shift (Syn.shift (var 0 : PTm (k+1)))
  let j : PTm (k+3) := Syn.shift (var 0 : PTm (k+2))
  let l : PTm (k+3) := var 0
  let Δ₁ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  let Δ₂ := lt (var 0) (Syn.shift (Syn.shift m)) :: Δ₁.map Fm.shift
  let Δ := lt l (Syn.shift (Syn.shift (Syn.shift (width P)))) :: Δ₂.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i m' := by
    have raw : Δ ⊢[PRAAx] ((lt (var 0) (Syn.shift m)).shift).shift := Prf.hyp0.wk.wk
    simpa only [i, m', Fm.shift, Syn.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one] using raw
  have hj : Δ ⊢[PRAAx] lt j m' := by
    have raw : Δ ⊢[PRAAx] (lt (var 0) (Syn.shift (Syn.shift m))).shift := Prf.hyp0.wk
    simpa only [j, m', Fm.shift, Syn.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one] using raw
  have hl : Δ ⊢[PRAAx] lt l (width P') := by
    simpa only [Δ, l, P', width, Syn.shift, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt l (Syn.shift (Syn.shift (Syn.shift (width P)))))
  have hQ' : Δ ⊢[PRAAx] le one (modulus P') := by
    simpa only [Δ, Δ₁, Δ₂, P', modulus, Syn.shift, List.map_cons, subst_fstT] using
      (Order.shift_one_le (Order.shift_one_le (Order.shift_one_le hQ))).wk.wk.wk
  have hc' : Δ ⊢[PRAAx] lt c' (succ m') := by
    simpa only [Δ, Δ₁, Δ₂, c', m', List.map_cons, Syn.shift, ConciseIPRA.PTm.subst_succ] using
      (Order.shift_lt (Order.shift_lt (Order.shift_lt hc))).wk.wk.wk
  have cleared' : Δ ⊢[PRAAx] clearedOutsidePivot (smithRowClear P' C' A' r' c' (succ m')) m' r' c' (width P') := by
    simpa only [Δ, Δ₁, Δ₂, B, P', C', A', r', c', m', width, List.map_cons, Fm.shift, Syn.shift,
      subst_clearedOutsidePivot, subst_smithRowClear, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_succ] using
        cleared.shift.shift.shift.wk.wk.wk
  have read := smith_deleted_coordinate_rem P' C' A' r' c' m' i j l hQ' hc' hi hj hl cleared'
  simpa only [Δ, Δ₁, Δ₂, B, X, P', C', A', r', c', m', i, j, l, Syn.shift, width, modulus,
    subst_entry, subst_cell, subst_orderedResidueMinor, subst_smithCrossClear, subst_smithRowClear,
    subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_succ, Syn.subst_var] using read

/-- The original determinant equals the original pivot times the
determinant of the ordered two-sided residual matrix, with cofactor sign. -/
theorem monic_smith_cross_laplace_at (q D F S U A r c m l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hr : Γ ⊢[PRAAx] lt r (succ m)) (hc : Γ ⊢[PRAAx] lt c (succ m)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let B := smithRowClear P C A r c (succ m)
    let X := smithCrossClear P C A r c (succ m)
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] clearedOutsidePivot B m r c d) →
    (Γ ⊢[PRAAx] entry (residueDeterminant Q T d U A (succ m)) l ≐
      rem (residueSignBit Q (par (r+c)) * entry (productVector Q T d (cell A r c)
        (residueDeterminant Q T d U (orderedResidueMinor X m r c) m)) l) Q) := by
  intro C P Q d T B X hl cleared
  let L := orderedResidueMinor B m r c
  let M := orderedResidueMinor X m r c
  let V := residueDeterminant Q T d U L m
  let W := residueDeterminant Q T d U M m
  let Y := cell A r c
  have positive := HeckeColengthRawPivotUnitReading.raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have agree := smith_deleted_residues P C A r c m positive hc cleared
  have same : Γ ⊢[PRAAx] equalResidues Q d V W := by
    refine .allI (.impI ?_)
    let z : PTm (k+1) := var 0
    let Δ := lt z (Syn.shift d) :: Γ.map Fm.shift
    let Q' := Syn.shift Q
    let d' := Syn.shift d
    let T' := Syn.shift T
    let U' := Syn.shift U
    let L' := Syn.shift L
    let M' := Syn.shift M
    let m' := Syn.shift m
    have shifted : Δ ⊢[PRAAx] equalResidueMatrices Q' d' m' L' M' := by
      simpa only [Q', d', m', L', M', Syn.shift, Fm.shift, subst_equalResidueMatrices] using agree.shift.wk
    have read := residue_determinant_matrix_congr_at Q' T' d' U' L' M' m' z (Order.shift_one_le positive).wk
      (Prf.hyp0 : Δ ⊢[PRAAx] lt z d') shifted
    simpa only [Δ, Q', d', T', U', L', M', m', V, W, z, Syn.shift, subst_residueDeterminant] using
      congrAp2 remF read (.eqRefl Q')
  have first := monic_smith_row_clear_determinant_at q D F S U A r c (succ m) l hq hD hF hr hl
  have laplace := monic_residue_pivot_laplace q D F S U B m r c l hq hD hF hr hc hl cleared
  have pivot := smith_row_clear_pivot_at P C A r c (succ m) c hr hc
  have product := (product_vector_at Q T d (cell B r c) V l hl).eqTrans
    ((product_coordinate_congr_residues Q T d (cell B r c) V Y W l positive
      (by rw [show Y = cell A r c from rfl]; exact .allI (.impI
        (congrAp2 remF (entry_congr pivot.shift.wk (.eqRefl (var 0))) (.eqRefl (Syn.shift Q)))))
      same).eqTrans (product_vector_at Q T d Y W l hl).eqSymm)
  exact first.eqSymm.eqTrans (laplace.eqTrans
    (congrAp2 remF (congrMul (.eqRefl (residueSignBit Q (par (r+c)))) product) (.eqRefl Q)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithLaplace
