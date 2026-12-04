import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithNormalizedProjection
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithPivotInverse

/-! The normalized diagonal is the same original global pivot after
division by its emitted prime power, with its actual computed inverse. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithNormalizedDiagonal

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord)
open HeckeColengthNormalizedColumn (normalizedResidueRow subst_normalizedResidueRow normalized_residue_row_at)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthPrimeInverse (primeInverseWord)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector subst_productVector packed_vectors_eq_of_entries)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect)
open HeckeColengthResiduePrimeDefect (primeDefectQuotient subst_primeDefectQuotient)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthResidueUnitLift (correctedInverse subst_correctedInverse)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthSmithBasisPrefix (smithEmittedBasis subst_smithEmittedBasis)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit subst_smithCanonicalBit)
open HeckeColengthSmithColumnPermutation (subst_smithEmittedColumn)
open HeckeColengthSmithElimination (smithState subst_smithState smithElimination subst_smithElimination smithStateField subst_smithStateField)
open HeckeColengthSmithEliminationDeterminant
  (smithStateDeterminant subst_smithStateDeterminant smithDeterminantPaid subst_smithDeterminantPaid)
open HeckeColengthSmithEliminationWidth (smith_elimination_width_succ)
open HeckeColengthSmithExponentWord (smithExponentWord subst_smithExponentWord smithEmittedExponent smith_exponent_word_at)
open HeckeColengthSmithMatrixMinimum
  (smithMatrixMinimum subst_smithMatrixMinimum smithMatrixCells subst_smithMatrixCells)
open HeckeColengthSmithNormalizedProjection (smithNormalizedProjection smith_normalized_projection_cell_at)
open HeckeColengthSmithPaidStage (monic_smith_paid_stage_guards)
open HeckeColengthSmithPivotInverse (monic_smith_normalized_pivot_inverse)
open HeckeColengthSmithSourceColumns (smithEmittedColumn)
open HeckeColengthSmithTriangularProjection (monic_smith_paid_emitted_diagonal_at)
open HeckeColengthSourceMinimum (minimumValuationPosition subst_minimumValuationPosition)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The same finite inverse term as for the normalized global pivot. -/
def smithNormalizedDiagonalWitness (P C p H X : PTm k) : PTm k :=
  let Q := modulus P
  let d := width P
  let T := productTable P C
  let Y := residueWordVector p d (primeInverseWord P C p X)
  let I := unitVector P
  let M := productVector Q T d X Y
  correctedInverse Q T d Y (scalarVector Q d p (primeDefectQuotient Q p d I M)) H

/-- Every normalized diagonal coefficient in the literal reordered
source matrix has the exact finite inverse in the original quotient. -/
theorem monic_smith_paid_normalized_diagonal_unit (p D S A n U H W t : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (live : Γ ⊢[PRAAx] lt t n) :
    let cap := succ H
    let q := pw p cap
    let C := monicProductWord q D (prescribedMonicWord p cap D)
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let N := smithNormalizedProjection P C p cap A n U
    let Z := cell N t t
    let state := smithElimination P C p cap A n U t
    let M := smithStateField state 0
    let w := succ (pred (smithStateField state 1))
    let a := quo (minimumValuationPosition p cap d (smithMatrixCells M w) (w*w)) d
    let F := normalizedResidueRow (pw p (smithMatrixMinimum p cap d M w)) d (cell M (quo a w) (rem a w))
    (Γ ⊢[PRAAx] smithCanonicalBit Q d A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] productVector Q T d Z (smithNormalizedDiagonalWitness P C p H F) ≐ unitVector P) := by
  intro cap q C P Q d T N Z state M w a F input paid
  let E := smithEmittedBasis P C p cap A n U
  let old := residueMatrixProductRect P C E A n n
  let j := smithEmittedColumn P C p cap A n U t
  let m := pred (smithStateField state 1)
  let r := quo a w
  let c := rem a w
  let X := cell old t j
  let Y := cell M r c
  let e := smithMatrixMinimum p cap d M w
  let B := smithExponentWord P C p cap A n U
  let b := pw p (entry B t)
  have eqWidth := smith_elimination_width_succ P C p cap A n U t live
  have valuation : Γ ⊢[PRAAx] smithEmittedExponent P C p cap A n U t ≐ e := by
    unfold smithEmittedExponent e
    ipra_congr (smithMatrixMinimum (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl p, .eqRefl cap, .eqRefl d, .eqRefl M, eqWidth]
  have eqExp := (smith_exponent_word_at P C p cap A n U t live).eqTrans valuation
  have baseEq := congrAp2 powF eqExp (.eqRefl p)
  have vectors : Γ ⊢[PRAAx] normalizedResidueRow b d X ≐ normalizedResidueRow b d Y := by
    refine packed_vectors_eq_of_entries d _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
    let k₁ : PTm (k+1) := var 0
    let Δ := lt k₁ (Syn.shift d) :: Γ.map Fm.shift
    let p' := Syn.shift p
    let D' := Syn.shift D
    let S' := Syn.shift S
    let H' := Syn.shift H
    let W' := Syn.shift W
    let A' := Syn.shift A
    let n' := Syn.shift n
    let U' := Syn.shift U
    let t' := Syn.shift t
    let cap' := succ H'
    let q' := pw p' cap'
    let C' := monicProductWord q' D' (prescribedMonicWord p' cap' D')
    let P' := rawPacketFromTensor q' D' C' S'
    let d' := width P'
    have prime : Δ ⊢[PRAAx] le one (ap1 primeCode p') := by
      simpa only [p', Syn.shift, subst_ap1] using (Order.shift_one_le hpc).wk
    have degree : Δ ⊢[PRAAx] le one D' := (Order.shift_one_le hD).wk
    have found' : Δ ⊢[PRAAx] lt (firstMonicIrreducibleWord p' D') (pw p' D') := by
      simpa only [p', D', Syn.shift, subst_firstMonicIrreducibleWord, pw, subst_ap2] using (Order.shift_lt found).wk
    have live' : Δ ⊢[PRAAx] lt t' n' := (Order.shift_lt live).wk
    have in' : Δ ⊢[PRAAx] smithCanonicalBit (modulus P') d' A' n' ≐ one := by
      simpa only [P, Q, d, q, C, cap, P', d', q', C', cap', p', D', S', H', A', n', Fm.shift, Syn.shift, Fm.subst_eq,
        subst_smithCanonicalBit, modulus, width, subst_fstT, subst_sndT, subst_rawPacketFromTensor,
        subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2, ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero] using input.shift.wk
    have paid' : Δ ⊢[PRAAx] smithDeterminantPaid P' C' p' H'
        (smithStateDeterminant P' C' U' (smithState A' n' zero U')) W' := by
      simpa only [P, q, C, cap, P', q', C', cap', p', D', S', H', A', n', U', W', Fm.shift, Syn.shift,
        subst_smithDeterminantPaid, subst_smithStateDeterminant, subst_smithState,
        subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using paid.shift.wk
    have digit : Δ ⊢[PRAAx] lt k₁ d' := by
      simpa only [Δ, P, d, q, C, cap, P', d', q', C', cap', p', D', S', H', Syn.shift, width, subst_fstT,
        subst_sndT, subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord,
        pw, subst_ap2, ConciseIPRA.PTm.subst_succ] using
        (Prf.hyp0 : Δ ⊢[PRAAx] lt k₁ (Syn.shift d))
    have diag := monic_smith_paid_emitted_diagonal_at p' D' S' A' n' U' H' W' t' k₁ prime degree found' live' in' paid' digit
    have coord : Δ ⊢[PRAAx] entry (Syn.shift X) k₁ ≐ entry (Syn.shift Y) k₁ := by
      simpa only [X, Y, E, old, j, t', state, M, m, w, a, r, c, P, Q, d, q, C, cap, P', d', q', C', cap',
        p', D', S', H', A', n', U', Syn.shift, subst_cell, subst_smithEmittedBasis, subst_residueMatrixProductRect,
        subst_smithEmittedColumn, subst_smithStateField, subst_smithElimination, subst_smithMatrixCells,
        subst_minimumValuationPosition, subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord,
        width, subst_fstT, subst_sndT, quo, rem, pw, subst_ap2, PTm.subst_pred, PTm.subst_mul,
        ConciseIPRA.PTm.subst_succ] using diag
    have bound := (Prf.hyp0 : Δ ⊢[PRAAx] lt k₁ (Syn.shift d))
    have normX := normalized_residue_row_at (Syn.shift b) (Syn.shift d) (Syn.shift X) k₁ bound
    have normY := normalized_residue_row_at (Syn.shift b) (Syn.shift d) (Syn.shift Y) k₁ bound
    simpa only [subst_normalizedResidueRow, Syn.shift] using
      normX.eqTrans ((congrAp2 quoF coord (.eqRefl (Syn.shift b))).eqTrans normY.eqSymm)
  have same : Γ ⊢[PRAAx] Z ≐ F := by
    refine (smith_normalized_projection_cell_at P C p cap A n U t t live live).eqTrans (vectors.eqTrans ?_)
    unfold F
    ipra_congr (normalizedResidueRow (var 0) (var 1) (var 2) : PTm 3)
      with [baseEq, .eqRefl d, .eqRefl Y]
  have guards := monic_smith_paid_stage_guards p D S A n U H W t hpc hD found live input paid
  have invert : Γ ⊢[PRAAx] productVector Q T d F (smithNormalizedDiagonalWitness P C p H F) ≐ unitVector P :=
    monic_smith_normalized_pivot_inverse p D S M w H hpc hD (Order.succ_le_succ (zero_le m)) found guards.andE₂
  refine (?_ : Γ ⊢[PRAAx] productVector Q T d Z (smithNormalizedDiagonalWitness P C p H F) ≐
    productVector Q T d F (smithNormalizedDiagonalWitness P C p H F)).eqTrans invert
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl Q, .eqRefl T, .eqRefl d, same, .eqRefl (smithNormalizedDiagonalWitness P C p H F)]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithNormalizedDiagonal
