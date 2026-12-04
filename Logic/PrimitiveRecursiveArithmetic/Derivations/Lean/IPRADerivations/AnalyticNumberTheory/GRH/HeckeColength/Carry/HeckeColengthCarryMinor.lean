import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryScale
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResiduePivotLaplace

/-!
# Reduce the determinant after the original Hecke carrying action

The actual selected row remains the pivot. The smaller determinant
uses the original order of the other rows and columns.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryMinor

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryClearance (monic_carry_shear_source_column_zero)
open HeckeColengthCarryScale (scaledCarryTable subst_scaledCarryTable scaled_carry_nonpivot_at monic_scaled_carry_determinant_at)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn)
open HeckeColengthPivotSelection (choosePivot subst_choosePivot)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueMinorSign (residueSignBit)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor)
open HeckeColengthResiduePivotLaplace (clearedOutsidePivot monic_residue_pivot_laplace)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open TerminalJetResidueProducts (zeroCoordinates)

set_option autoImplicit false
set_option maxHeartbeats 480000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The actual scaled carry has zeros everywhere else in the chosen source column. -/
theorem monic_scaled_carry_cleared_outside_pivot (q D F S A a m c : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] lt c (succ m)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let p := choosePivot P C (sourceColumn A (succ m) c) (succ m)
    let B := scaledCarryTable P C A a (succ m) c
    (Γ ⊢[PRAAx] lt p (succ m)) →
    (Γ ⊢[PRAAx] clearedOutsidePivot B m p c (width P)) := by
  intro C P p B hp
  refine .allI (.impI (.impI (.allI (.impI ?_))))
  let q' := Syn.shift (Syn.shift q)
  let D' := Syn.shift (Syn.shift D)
  let F' := Syn.shift (Syn.shift F)
  let S' := Syn.shift (Syn.shift S)
  let A' := Syn.shift (Syn.shift A)
  let a' := Syn.shift (Syn.shift a)
  let n' := succ (Syn.shift (Syn.shift m))
  let c' := Syn.shift (Syn.shift c)
  let C' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' C' S'
  let p' := choosePivot P' C' (sourceColumn A' n' c') n'
  let r : PTm (k+2) := var 1
  let l : PTm (k+2) := var 0
  let Δ := lt l (Syn.shift (Syn.shift (width P))) ::
    (neg (var 0 ≐ Syn.shift p) :: lt (var 0) (succ (Syn.shift m)) :: Γ.map Fm.shift).map Fm.shift
  have live : Δ ⊢[PRAAx] lt r n' := by
    have raw : Δ ⊢[PRAAx] (lt (var 0) (succ (Syn.shift m))).shift := Prf.hyp0.wk.wk
    simpa only [r, n', Fm.shift, Syn.shift, subst_lt, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Fin.succ_zero_eq_one] using raw
  have away : Δ ⊢[PRAAx] neg (r ≐ p') := by
    have raw : Δ ⊢[PRAAx] (neg (var 0 ≐ Syn.shift p)).shift := Prf.hyp0.wk
    simpa only [r, p', n', c', A', P', C', q', D', F', S', p, P, C, Fm.shift, Syn.shift, subst_neg,
      Fm.subst_eq, subst_choosePivot, subst_sourceColumn, subst_rawPacketFromTensor, subst_monicProductWord,
      ConciseIPRA.PTm.subst_succ, Syn.subst_var, Fin.succ_zero_eq_one] using raw
  have coord : Δ ⊢[PRAAx] lt l (width P') := by
    simpa only [Δ, l, P', C', P, C, q', D', F', S', width, Syn.shift, subst_fstT, subst_sndT,
      subst_rawPacketFromTensor, subst_monicProductWord] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt l (Syn.shift (Syn.shift (width P))))
  have column : Δ ⊢[PRAAx] lt c' n' := by
    simpa only [Δ, c', n', List.map_cons, Fm.shift, Syn.shift, subst_lt, subst_neg, Fm.subst_eq,
      ConciseIPRA.PTm.subst_succ, Syn.subst_var, Fin.succ_zero_eq_one] using (Order.shift_lt (Order.shift_lt hc)).wk.wk.wk
  have pivot : Δ ⊢[PRAAx] lt p' n' := by
    simpa only [Δ, p', n', c', A', P', C', q', D', F', S', p, P, C, List.map_cons, Fm.shift, Syn.shift,
      subst_lt, subst_neg, Fm.subst_eq, subst_choosePivot, subst_sourceColumn, subst_rawPacketFromTensor,
      subst_monicProductWord, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Fin.succ_zero_eq_one] using
      (Order.shift_lt (Order.shift_lt hp)).wk.wk.wk
  have same := scaled_carry_nonpivot_at P' C' A' a' n' c' r c' live column away
  have clear := monic_carry_shear_source_column_zero q' D' F' S' A' a' n' c' r l
    (shift_two_le (shift_two_le hq)).wk.wk.wk (Order.shift_one_le (Order.shift_one_le hD)).wk.wk.wk
    live column pivot away coord
  simpa only [Δ, r, l, n', c', A', a', P', C', q', D', F', S', B, P, C, List.map_cons, Fm.shift, Syn.shift,
    subst_lt, subst_neg, Fm.subst_eq, subst_rawPacketFromTensor, subst_monicProductWord, subst_scaledCarryTable, subst_cell,
    ConciseIPRA.PTm.subst_succ, Syn.subst_var, Fin.succ_zero_eq_one] using
      (entry_congr same (.eqRefl l)).eqTrans clear

/-- The actual carried determinant is the selected pivot entry
times the ordered smaller determinant, with the original cofactor sign. -/
theorem monic_scaled_carry_minor_at (q D F S U A a m c l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hc : Γ ⊢[PRAAx] lt c (succ m)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let q₀ := modulus P
    let T := productTable P C
    let D₀ := width P
    let p := choosePivot P C (sourceColumn A (succ m) c) (succ m)
    let B := scaledCarryTable P C A a (succ m) c
    let M := orderedResidueMinor B m p c
    (Γ ⊢[PRAAx] lt p (succ m)) →
    (Γ ⊢[PRAAx] lt l D₀) →
    (Γ ⊢[PRAAx] rem (a * entry (residueDeterminant q₀ T D₀ U A (succ m)) l) q₀ ≐
      rem (residueSignBit q₀ (par (p+c)) *
        entry (productVector q₀ T D₀ (cell B p c) (residueDeterminant q₀ T D₀ U M m)) l) q₀) := by
  intro C P q₀ T D₀ p B M hp hl
  exact (monic_scaled_carry_determinant_at q D F S U A a (succ m) c l hq hD hF hp hl).eqSymm.eqTrans
    (monic_residue_pivot_laplace q D F S U B m p c l hq hD hF hp hc hl
      (monic_scaled_carry_cleared_outside_pivot q D F S A a m c hq hD hc hp))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryMinor
