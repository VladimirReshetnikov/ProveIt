import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Inverse.HeckeColengthSmithBackwardStep
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Inverse.HeckeColengthSmithBackwardTest
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithKilledColumnTest

/-! Advance the single-column backward agreement test after restoring
one more row of the actual original basis. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBackwardProjectionStage

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithBackwardBasis (smithBasisBackward subst_smithBasisBackward)
open HeckeColengthSmithBackwardStep (monic_smith_backward_step_at)
open HeckeColengthSmithBackwardTest
  (smithBackwardProjectionBit subst_smithBackwardProjectionBit smith_backward_projection_reflect)
open HeckeColengthSmithBasisPrefix (smithBasisPrefix subst_smithBasisPrefix smithEmittedBasis subst_smithEmittedBasis)
open HeckeColengthSmithKilledColumnTest (shiftTwo zeroColumnContext zero_column_hyp
  zero_column_row_bound zero_column_digit_bound)

set_option autoImplicit false
set_option maxHeartbeats 890000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The previous column agreement certificate advances through the
actual backward coefficient program on the same emitted basis. -/
theorem monic_smith_backward_projection_step (q D F S p H A n U s j : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (live : Γ ⊢[PRAAx] lt s n) (hj : Γ ⊢[PRAAx] lt j n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] smithBackwardProjectionBit P C p H A n U s j ≐ one) →
    (Γ ⊢[PRAAx] smithBackwardProjectionBit P C p H A n U (succ s) j ≐ one) := by
  intro C P input
  refine (smith_backward_projection_reflect P C p H A n U (succ s) j).iffMpr (.allI (.impI (.allI (.impI ?_))))
  let Q := modulus P
  let d := width P
  let w := succ s
  let E := smithEmittedBasis P C p H A n U
  let K := smithBasisBackward P C p H A n U w
  let X := residueMatrixProductRect P C K E n n
  let B := smithBasisPrefix P C p H A n U (monus n w)
  let Δ := zeroColumnContext d w Γ
  let q' := shiftTwo q
  let D' := shiftTwo D
  let F' := shiftTwo F
  let S' := shiftTwo S
  let p' := shiftTwo p
  let H' := shiftTwo H
  let A' := shiftTwo A
  let n' := shiftTwo n
  let U' := shiftTwo U
  let s' := shiftTwo s
  let j' := shiftTwo j
  let C' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' C' S'
  let Q' := modulus P'
  let d' := width P'
  let i : PTm (k+2) := var 1
  let l : PTm (k+2) := var 0
  have qPos : Δ ⊢[PRAAx] le two q' := by
    simpa only [q', shiftTwo, Fm.shift, Syn.shift, subst_le, two,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using zero_column_hyp d w hq
  have deg : Δ ⊢[PRAAx] le one D' := by
    simpa only [D', shiftTwo, Fm.shift, Syn.shift, subst_le, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using zero_column_hyp d w hD
  have fit : Δ ⊢[PRAAx] lt F' (pw q' D') := by
    simpa only [F', q', D', shiftTwo, Fm.shift, Syn.shift, subst_lt, pw, subst_ap2] using zero_column_hyp d w hF
  have hs : Δ ⊢[PRAAx] lt s' n' := by
    simpa only [s', n', shiftTwo, Fm.shift, Syn.shift, subst_lt] using zero_column_hyp d w live
  have hi : Δ ⊢[PRAAx] lt i (succ s') := by
    simpa only [Δ, i, w, s', shiftTwo, Syn.shift, ConciseIPRA.PTm.subst_succ] using zero_column_row_bound (Γ := Γ) d w
  have hj' : Δ ⊢[PRAAx] lt j' n' := by
    simpa only [j', n', shiftTwo, Fm.shift, Syn.shift, subst_lt] using zero_column_hyp d w hj
  have coord : Δ ⊢[PRAAx] lt l d' := by
    simpa only [Δ, l, d, d', P, C, P', C', q', D', F', S', shiftTwo, Syn.shift, width, subst_fstT, subst_sndT,
      subst_rawPacketFromTensor, subst_monicProductWord] using zero_column_digit_bound (Γ := Γ) d w
  have prior : Δ ⊢[PRAAx] smithBackwardProjectionBit P' C' p' H' A' n' U' s' j' ≐ one := by
    simpa only [P, C, P', C', q', D', F', S', p', H', A', n', U', s', j', shiftTwo, Fm.shift, Syn.shift, Fm.subst_eq,
      subst_smithBackwardProjectionBit, subst_rawPacketFromTensor, subst_monicProductWord,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using zero_column_hyp d w input
  have compare := (smith_backward_projection_reflect P' C' p' H' A' n' U' s' j').iffMp prior
  have read := monic_smith_backward_step_at q' D' F' S' p' H' A' n' U' s' i j' l qPos deg fit hs hi hj' coord compare
  have pos := Common.pos_of_one_le (raw_packet_modulus_positive q' D' C' S' (le_trans le_one_two qPos))
  have val := (congrAp2 remF read (.eqRefl Q')).eqTrans (rem_rem' _ pos)
  simpa only [Δ, i, l, P, C, Q, d, w, E, K, X, B, P', C', Q', q', D', F', S', p', H', A', n', U', s', j', shiftTwo,
    zeroColumnContext, Syn.shift, subst_cell, subst_entry, subst_residueMatrixProductRect, subst_smithEmittedBasis,
    subst_smithBasisBackward, subst_smithBasisPrefix, modulus, width, subst_fstT, subst_sndT, subst_rawPacketFromTensor,
    subst_monicProductWord, rem, subst_ap2, PTm.subst_monus, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ,
    Syn.subst_var, Fin.succ_zero_eq_one] using val

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBackwardProjectionStage
