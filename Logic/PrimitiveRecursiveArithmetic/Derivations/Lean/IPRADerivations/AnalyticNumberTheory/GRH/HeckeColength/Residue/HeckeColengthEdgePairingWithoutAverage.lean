import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthEdgePairingNearInverse
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthEdgePairingScaledIdentity

/-! The original pairing and near inverse without averaging, in the
same finite basis and incidence order as the averaged matrices. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthEdgePairingWithoutAverage

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (prime_shift)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)
open HeckeColengthEdgePairingNearInverse (transpose subst_transpose monic_edge_pairing_near_inverse_at monic_transposed_incidence_product_at)
open HeckeColengthEdgePairingScaledIdentity (monic_edgewise_pairing_scaled_identity_at monic_scaled_identity_left_dims_at)
open HeckeColengthEdgewiseBlock (edgewiseBlock subst_edgewiseBlock)
open HeckeColengthEdgewiseCancellation (edgeWeightInverses subst_edgeWeightInverses)
open HeckeColengthExponentWords (exponentCount subst_exponentCount variableCount degree)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPairingDiagonalMatrix (pairingDiagonal subst_pairingDiagonal dualPairingDiagonal subst_dualPairingDiagonal)
open HeckeColengthPairingDiagonalProvider (pairingPower subst_pairingPower)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueMatrixCongruence (equalResidueMatricesDims equal_residue_matrix_dims_at residue_matrix_product_dims_congr_at)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity residue_identity_cell_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct residueMatrixProductRect residueMatrixProductDims subst_residueMatrixProductDims)
open HeckeColengthResidueMatrixRelation (matrixEntryDimsContext shiftThree matrix_entry_dims_row_bound
  matrix_entry_dims_column_bound matrix_entry_dims_digit_bound matrix_entry_dims_hyp equal_residue_matrices_dims_intro
  equal_residue_matrices_dims_refl)
open HeckeColengthResidueMatrixScalar (residueMatrixScale subst_residueMatrixScale residue_matrix_scale_cell_at
  monic_residue_matrix_product_scale_right_at)
open HeckeColengthResidueSums (scalarVector scalar_vector_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalJetResidueProducts (equalResidues)

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem scaled_center_comparison (P p h f D F S U V H E : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le two (pw p h)) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw (pw p h) D))
    (rank : Γ ⊢[PRAAx] le one (variableCount P)) (degreeBound : Γ ⊢[PRAAx] lt (degree P) (pw p f))
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one (exponentCount P)) :
    let q := pw p h
    let C := monicProductWord q D F
    let R := rawPacketFromTensor q D C S
    let W := exponentCount P
    let m := (H*E)*W
    let X := pairingDiagonal R P p h f
    let Y := dualPairingDiagonal R P
    let L := edgewiseBlock R C U X H E W
    let K := edgewiseBlock R C V Y H E W
    let I := residueMatrixScale R (pw p (pairingPower P f)) (residueIdentity R m) m m
    (Γ ⊢[PRAAx] edgeWeightInverses R C U V H E) →
    (Γ ⊢[PRAAx] equalResidueMatricesDims (modulus R) (width R) m m (residueMatrixProductDims R C L K m m m) I) := by
  intro q C R W m X Y L K I inv
  let r := modulus R
  let d := width R
  refine equal_residue_matrices_dims_intro r d m m _ _ ?_
  let Δ := matrixEntryDimsContext d m m Γ
  let sh (u : PTm k) := shiftThree u
  let P' := sh P
  let p' := sh p
  let h' := sh h
  let f' := sh f
  let q' := pw p' h'
  let D' := sh D
  let F' := sh F
  let S' := sh S
  let H' := sh H
  let E' := sh E
  let U' := sh U
  let V' := sh V
  let C' := monicProductWord q' D' F'
  let R' := rawPacketFromTensor q' D' C' S'
  let W' := exponentCount P'
  let m' := (H'*E')*W'
  have hp' : Δ ⊢[PRAAx] prime p' := by
    exact ((prime_shift (prime_shift (prime_shift hp))).wk.wk.wk : Δ ⊢[PRAAx] prime p')
  have hh' : Δ ⊢[PRAAx] le one h' := by
    simpa only [h', sh, shiftThree, Syn.shift, Fm.shift, subst_le, one, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using matrix_entry_dims_hyp d m m hh
  have hq' : Δ ⊢[PRAAx] le two q' := by
    simpa only [q', p', h', sh, shiftThree, Syn.shift, Fm.shift, subst_le, pw, subst_ap2, two, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using matrix_entry_dims_hyp d m m hq
  have hD' : Δ ⊢[PRAAx] le one D' := by
    simpa only [D', sh, shiftThree, Syn.shift, Fm.shift, subst_le, one, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using matrix_entry_dims_hyp d m m hD
  have hF' : Δ ⊢[PRAAx] lt F' (pw q' D') := by
    simpa only [F', q', p', h', D', sh, shiftThree, Syn.shift, Fm.shift, subst_lt, pw, subst_ap2] using
      matrix_entry_dims_hyp d m m hF
  have rank' : Δ ⊢[PRAAx] le one (variableCount P') := by
    simpa only [P', sh, shiftThree, Syn.shift, Fm.shift, subst_le, variableCount, subst_fstT, subst_sndT, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using matrix_entry_dims_hyp d m m rank
  have degree' : Δ ⊢[PRAAx] lt (degree P') (pw p' f') := by
    simpa only [P', p', f', sh, shiftThree, Syn.shift, Fm.shift, subst_lt, degree, subst_sndT, pw, subst_ap2] using
      matrix_entry_dims_hyp d m m degreeBound
  have hE' : Δ ⊢[PRAAx] le one E' := by
    simpa only [E', sh, shiftThree, Syn.shift, Fm.shift, subst_le, one, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using matrix_entry_dims_hyp d m m hE
  have hW' : Δ ⊢[PRAAx] le one W' := by
    simpa only [W, W', P', sh, shiftThree, Syn.shift, Fm.shift, subst_le, subst_exponentCount, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using matrix_entry_dims_hyp d m m hW
  have hm : sh m = m' := by
    simp only [sh, shiftThree, Syn.shift, m, m', H', E', P', W, W', PTm.subst_mul, subst_exponentCount]
  have hi' : Δ ⊢[PRAAx] lt (var 2) m' := hm ▸ matrix_entry_dims_row_bound d m m
  have hj' : Δ ⊢[PRAAx] lt (var 1) m' := hm ▸ matrix_entry_dims_column_bound d m m
  have hl' : Δ ⊢[PRAAx] lt (var 0) (width R') := by
    simpa only [d, R, C, q, R', C', q', p', h', D', F', S', sh, shiftThree, Syn.shift, width, subst_fstT, subst_sndT,
      subst_rawPacketFromTensor, subst_monicProductWord, pw, subst_ap2] using matrix_entry_dims_digit_bound d m m (Γ := Γ)
  have inv' : Δ ⊢[PRAAx] edgeWeightInverses R' C' U' V' H' E' := by
    simpa only [R, C, q, R', C', q', p', h', D', F', S', U', V', H', E', sh, shiftThree, Syn.shift, Fm.shift,
      subst_edgeWeightInverses, subst_rawPacketFromTensor, subst_monicProductWord, pw, subst_ap2] using matrix_entry_dims_hyp d m m inv
  have coord := monic_edgewise_pairing_scaled_identity_at P' p' h' f' D' F' S' U' V' H' E' (var 2) (var 1) (var 0)
    hp' hh' hq' hD' hF' rank' degree' hE' hW' hi' hj' inv' hl'
  have pos := raw_packet_modulus_positive q' D' C' S' (le_trans le_one_two hq')
  have finish := (congrAp2 remF coord (.eqRefl (modulus R'))).eqTrans (rem_rem' _ (Common.pos_of_one_le pos))
  simpa only [r, P', p', h', f', q', D', F', S', U', V', H', E', R', C', m', W', R, C, q, m, W, I, L, K, X, Y,
    sh, shiftThree, Syn.shift, PTm.subst_mul, subst_exponentCount, subst_pairingDiagonal, subst_dualPairingDiagonal,
    subst_edgewiseBlock, residueMatrixProduct, residueMatrixProductRect, subst_residueMatrixProductDims, subst_residueMatrixScale,
    subst_residueIdentity, subst_pairingPower,
    subst_rawPacketFromTensor, subst_monicProductWord, modulus, subst_fstT, pw, subst_ap2] using finish

private theorem scaled_incidence_comparison (q D F S a A m n : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let R := rawPacketFromTensor q D C S
    let I := residueMatrixScale R a (residueIdentity R m) m m
    (Γ ⊢[PRAAx] equalResidueMatricesDims (modulus R) (width R) m n
      (residueMatrixProductDims R C I A m m n) (residueMatrixScale R a A m n)) := by
  intro C R I
  let r := modulus R
  let d := width R
  refine equal_residue_matrices_dims_intro r d m n _ _ ?_
  let Δ := matrixEntryDimsContext d m n Γ
  let q' := shiftThree q
  let D' := shiftThree D
  let F' := shiftThree F
  let S' := shiftThree S
  let a' := shiftThree a
  let A' := shiftThree A
  let m' := shiftThree m
  let n' := shiftThree n
  let C' := monicProductWord q' D' F'
  let R' := rawPacketFromTensor q' D' C' S'
  let r' := modulus R'
  let d' := width R'
  have hq' : Δ ⊢[PRAAx] le two q' := by
    simpa only [q', shiftThree, Syn.shift, Fm.shift, subst_le, two, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using matrix_entry_dims_hyp d m n hq
  have hD' : Δ ⊢[PRAAx] le one D' := by
    simpa only [D', shiftThree, Syn.shift, Fm.shift, subst_le, one, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using matrix_entry_dims_hyp d m n hD
  have hF' : Δ ⊢[PRAAx] lt F' (pw q' D') := by
    simpa only [q', D', F', shiftThree, Syn.shift, Fm.shift, subst_lt, pw, subst_ap2] using matrix_entry_dims_hyp d m n hF
  have hi' : Δ ⊢[PRAAx] lt (var 2) m' := matrix_entry_dims_row_bound d m n
  have hj' : Δ ⊢[PRAAx] lt (var 1) n' := matrix_entry_dims_column_bound d m n
  have hl' : Δ ⊢[PRAAx] lt (var 0) d' := by
    simpa only [d, R, C, d', R', C', q', D', F', S', shiftThree, Syn.shift, width, subst_fstT, subst_sndT,
      subst_rawPacketFromTensor, subst_monicProductWord] using matrix_entry_dims_digit_bound d m n (Γ := Γ)
  have c := monic_scaled_identity_left_dims_at q' D' F' S' a' A' m' n' (var 2) (var 1) (var 0) hq' hD' hF' hi' hj' hl'
  have atScale := residue_matrix_scale_cell_at R' a' A' m' n' (var 2) (var 1) hi' hj'
  have entryScale := (entry_congr atScale (.eqRefl (var 0))).eqTrans
    (scalar_vector_at r' d' a' (cell A' (var 2) (var 1)) (var 0) hl')
  have same := congrAp2 remF (c.eqTrans entryScale.eqSymm) (.eqRefl r')
  simpa only [r, r', d, d', R, R', C, C', q', D', F', S', a', A', m', n', I, shiftThree, Syn.shift,
    subst_residueMatrixProductDims, subst_residueMatrixScale, subst_residueIdentity, subst_rawPacketFromTensor,
    subst_monicProductWord, modulus, subst_fstT] using same

/-- The actual no-average specialization of the original `Add * Inv`
reads `p^(N*c₀)` times the same left-inverse product `R′ * Q′`, with
its output coordinates exchanged by transposition. -/
theorem monic_original_edge_pairing_no_average_at (P p h f D F S U V H E Q J n i j l : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le two (pw p h)) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw (pw p h) D))
    (rank : Γ ⊢[PRAAx] le one (variableCount P)) (degreeBound : Γ ⊢[PRAAx] lt (degree P) (pw p f))
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one (exponentCount P))
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    let q := pw p h
    let C := monicProductWord q D F
    let R := rawPacketFromTensor q D C S
    let W := exponentCount P
    let m := (H*E)*W
    let L := edgewiseBlock R C U (pairingDiagonal R P p h f) H E W
    let K := edgewiseBlock R C V (dualPairingDiagonal R P) H E W
    let mul := residueMatrixProductDims R C
    let Add := mul (transpose Q m n) L n m m
    let Inv := mul K (transpose J n m) m m n
    (Γ ⊢[PRAAx] edgeWeightInverses R C U V H E) →
    (Γ ⊢[PRAAx] lt l (width R)) →
    (Γ ⊢[PRAAx] entry (cell (mul Add Inv n m n) i j) l ≐
      rem (pw p (pairingPower P f) * entry (cell (mul J Q n m n) j i) l) (modulus R)) := by
  intro q C R W m L K mul Add Inv inverses hl
  let a := pw p (pairingPower P f)
  let A := transpose Q m n
  let B := transpose J n m
  let I := residueMatrixScale R a (residueIdentity R m) m m
  let r := modulus R
  let d := width R
  have pos := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have center := scaled_center_comparison P p h f D F S U V H E hp hh hq hD hF rank degreeBound hE hW inverses
  have pair := monic_edge_pairing_near_inverse_at q D F S Q J L K I m n i j l hq hD hF hi hj center hl
  have middle := scaled_incidence_comparison q D F S a B m n hq hD hF
  have transfer := residue_matrix_product_dims_congr_at R C A (mul I B m m n) A (residueMatrixScale R a B m n)
    n m n i j l pos hi hj hl (equal_residue_matrices_dims_refl r d n m A) middle
  have pull := monic_residue_matrix_product_scale_right_at q D F S A B a n m n i j l (le_trans le_one_two hq) hD hi hj hl
  have untranspose := monic_transposed_incidence_product_at q D F S Q J m n i j l (le_trans le_one_two hq) hD hi hj hl
  exact pair.eqTrans (transfer.eqTrans (pull.eqTrans (congrAp2 remF (congrMul (.eqRefl a) untranspose) (.eqRefl r))))

/-- With the original incidence left inverse, the no-average product
is the source scalar times the literal identity on the target. -/
theorem monic_original_edge_pairing_no_average_identity_at (P p h f D F S U V H E Q J n i j l : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le two (pw p h)) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw (pw p h) D))
    (rank : Γ ⊢[PRAAx] le one (variableCount P)) (degreeBound : Γ ⊢[PRAAx] lt (degree P) (pw p f))
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one (exponentCount P))
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    let q := pw p h
    let C := monicProductWord q D F
    let R := rawPacketFromTensor q D C S
    let W := exponentCount P
    let m := (H*E)*W
    let L := edgewiseBlock R C U (pairingDiagonal R P p h f) H E W
    let K := edgewiseBlock R C V (dualPairingDiagonal R P) H E W
    let mul := residueMatrixProductDims R C
    let Add := mul (transpose Q m n) L n m m
    let Inv := mul K (transpose J n m) m m n
    let I := residueIdentity R n
    (Γ ⊢[PRAAx] edgeWeightInverses R C U V H E) →
    (Γ ⊢[PRAAx] equalResidueMatricesDims (modulus R) (width R) n n (mul J Q n m n) I) →
    (Γ ⊢[PRAAx] lt l (width R)) →
    (Γ ⊢[PRAAx] entry (cell (mul Add Inv n m n) i j) l ≐
      rem (pw p (pairingPower P f) * entry (cell I i j) l) (modulus R)) := by
  intro q C R W m L K mul Add Inv I inverses leftInv hl
  let r := modulus R
  let d := width R
  let a := pw p (pairingPower P f)
  let x := cell (mul J Q n m n) j i
  let y := cell I j i
  have pair := monic_original_edge_pairing_no_average_at P p h f D F S U V H E Q J n i j l
    hp hh hq hD hF rank degreeBound hE hW hi hj inverses hl
  have sub := equal_residue_matrix_dims_at r d n n (mul J Q n m n) I j i leftInv hj hi
  have pred : Γ ⊢[PRAAx] lt l d ⟶ rem (entry x l) r ≐ rem (entry y l) r := by
    ipra_simpa_inst [equalResidues, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, subst_ap2] using Prf.allE l sub
  have pos := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have e : Γ ⊢[PRAAx] eqb j i ≐ eqb i j := by
    unfold eqb
    exact congrMonus (.eqRefl _) (add_comm _ _)
  have exchange : Γ ⊢[PRAAx] cell I j i ≐ cell I i j := by
    refine (residue_identity_cell_at R n j i hj hi).eqTrans (Prf.eqTrans ?_ (residue_identity_cell_at R n i j hi hj).eqSymm)
    ipra_congr (sel (var 0) (var 1) (var 2) : PTm 3) with [e, .eqRefl _, .eqRefl _] using [sel, PTm.subst_add, PTm.subst_mul, PTm.subst_monus]
  exact pair.eqTrans ((rem_mul_congr (Common.pos_of_one_le pos) (.eqRefl (rem a r)) (pred.impE hl)).eqTrans
    (congrAp2 remF (congrMul (.eqRefl a) (entry_congr exchange (.eqRefl l))) (.eqRefl r)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthEdgePairingWithoutAverage
