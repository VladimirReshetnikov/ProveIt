import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Inverse.HeckeColengthSmithBackwardProjectionStage

/-! Bounded backward reconstruction expresses the original coordinate
basis as products of the computed emitted basis rows. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBackwardThrough

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueMatrixIdentity (residueIdentity)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect residue_matrix_product_rect_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithBackwardBasis (smithBasisBackward)
open HeckeColengthSmithBackwardProjectionStage (monic_smith_backward_projection_step)
open HeckeColengthSmithBackwardTest
  (smithBackwardProjectionBit subst_smithBackwardProjectionBit smith_backward_projection_reflect)
open HeckeColengthSmithBasisPrefix (smithBasisPrefix subst_smithBasisPrefix smith_basis_prefix_zero smithEmittedBasis)
open HeckeColengthSmithColumnAction (smithColumnAgreement smith_column_agreement_at)
open TerminalJetResidueProducts (equalResidues)

set_option autoImplicit false
set_option maxHeartbeats 920000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem smith_backward_projection_zero (P C p H A n U j : PTm k) :
    Γ ⊢[PRAAx] smithBackwardProjectionBit P C p H A n U zero j ≐ one := by
  refine (smith_backward_projection_reflect P C p H A n U zero j).iffMpr (.allI (.impI ?_))
  let u : PTm (k+1) := var 0
  have impossible : lt u (Syn.shift zero) :: Γ.map Fm.shift ⊢[PRAAx] lt u zero := by
    simpa only [Syn.shift, ConciseIPRA.PTm.subst_zero] using
      (Prf.hyp0 : lt u (Syn.shift zero) :: Γ.map Fm.shift ⊢[PRAAx] lt u (Syn.shift zero))
  exact lt_irrefl u _ (lt_of_lt_of_le impossible (zero_le u))

/-- The actual backward coefficient product agrees with the forward
basis at the matching bounded stage, at any original ambient column. -/
theorem monic_smith_backward_projection (q D F S p H A n U s j : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (bound : Γ ⊢[PRAAx] le s n) (hj : Γ ⊢[PRAAx] lt j n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let K := smithBasisBackward P C p H A n U s
    let E := smithEmittedBasis P C p H A n U
    let B := smithBasisPrefix P C p H A n U (monus n s)
    let X := residueMatrixProductRect P C K E n n
    Γ ⊢[PRAAx] smithColumnAgreement (modulus P) (width P) X B s j j := by
  intro C P K E B X
  let q' := Syn.shift q
  let D' := Syn.shift D
  let F' := Syn.shift F
  let S' := Syn.shift S
  let p' := Syn.shift p
  let H' := Syn.shift H
  let A' := Syn.shift A
  let n' := Syn.shift n
  let U' := Syn.shift U
  let j' := Syn.shift j
  let C' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' C' S'
  let t : PTm (k+1) := var 0
  let I : Fm PTm (k+1) := smithBackwardProjectionBit P' C' p' H' A' n' U' t j' ≐ one
  have result : Γ ⊢[PRAAx] I.subst (Syn.inst s) := by
    refine qfIndUpTo s trivial ?_ ?_
    · have init := smith_backward_projection_zero (Γ := Γ) P C p H A n U j
      simpa only [I, t, q', D', F', S', p', H', A', n', U', j', C', P', C, P,
        Fm.subst_eq, subst_smithBackwardProjectionBit, subst_rawPacketFromTensor, subst_monicProductWord,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] using init
    · refine .impI ?_
      let Δ := lt t (Syn.shift s) :: I :: Γ.map Fm.shift
      have alive : Δ ⊢[PRAAx] lt t n' := lt_of_lt_of_le Prf.hyp0 (Order.shift_le bound).wk.wk
      have hq' : Δ ⊢[PRAAx] le two q' := by
        simpa only [q', Fm.shift, Syn.shift, subst_le, two,
          ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using (Order.shift_le hq).wk.wk
      have hd' : Δ ⊢[PRAAx] le one D' := (Order.shift_one_le hD).wk.wk
      have hf' : Δ ⊢[PRAAx] lt F' (pw q' D') := by
        simpa only [F', q', D', Syn.shift, pw, subst_ap2] using (Order.shift_lt hF).wk.wk
      have hj' : Δ ⊢[PRAAx] lt j' n' := (Order.shift_lt hj).wk.wk
      have step := monic_smith_backward_projection_step q' D' F' S' p' H' A' n' U' t j'
        hq' hd' hf' alive hj' (Prf.hyp0.wk : Δ ⊢[PRAAx] I)
      simpa only [I, t, q', D', F', S', p', H', A', n', U', j', C', P',
        Fm.subst_eq, subst_smithBackwardProjectionBit, subst_rawPacketFromTensor, subst_monicProductWord,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
        Syn.repl_zero, subst_repl_shift] using step
  have h : Γ ⊢[PRAAx] smithBackwardProjectionBit P C p H A n U s j ≐ one := by
    simpa only [I, t, q', D', F', S', p', H', A', n', U', j', C', P', C, P,
      Fm.subst_eq, subst_smithBackwardProjectionBit, subst_rawPacketFromTensor, subst_monicProductWord,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using result
  exact (smith_backward_projection_reflect P C p H A n U s j).iffMp h

/-- The full backward coefficient matrix is a left inverse of the exact
emitted basis in the monic residue algebra, at every live coordinate. -/
theorem monic_smith_backward_left_inverse_at (q D F S p H A n U i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let K := smithBasisBackward P C p H A n U n
    let E := smithEmittedBasis P C p H A n U
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C K E n n) i j) l ≐
      rem (entry (cell (residueIdentity P n) i j) l) Q) := by
  intro C P Q K E hl
  let X := residueMatrixProductRect P C K E n n
  let B := smithBasisPrefix P C p H A n U (monus n n)
  have prev := monic_smith_backward_projection q D F S p H A n U n j hq hD hF (le_refl n) hj
  have cellEq := smith_column_agreement_at Q (width P) X B n j j i prev hi
  have atCoord : Γ ⊢[PRAAx] lt l (width P) ⟶ rem (entry (cell X i j) l) Q ≐ rem (entry (cell B i j) l) Q := by
    ipra_simpa_inst [equalResidues, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, subst_ap2] using cellEq.allE l
  have dot := residue_matrix_product_rect_at P C K E n n i j l hi hj hl
  have positive := Common.pos_of_one_le (raw_packet_modulus_positive q D C S (le_trans le_one_two hq))
  have fromZero : Γ ⊢[PRAAx] B ≐ smithBasisPrefix P C p H A n U zero := by
    ipra_congr (smithBasisPrefix (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [.eqRefl P, .eqRefl C, .eqRefl p, .eqRefl H, .eqRefl A, .eqRefl n, .eqRefl U, monus_self n]
  have identity := fromZero.eqTrans (smith_basis_prefix_zero P C p H A n U)
  have exactDigit := entry_congr (entry_congr (entry_congr identity (.eqRefl i)) (.eqRefl j)) (.eqRefl l)
  exact dot.eqTrans ((rem_rem' _ positive).eqSymm.eqTrans
    ((congrAp2 remF dot.eqSymm (.eqRefl Q)).eqTrans
      ((atCoord.impE hl).eqTrans (congrAp2 remF exactDigit (.eqRefl Q)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBackwardThrough
