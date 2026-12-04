import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthEdgewisePairingDiagonal
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixScalar

/-! Use the original ambient pairing scalar on rectangular incidence matrices. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthEdgePairingScaledIdentity

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthEdgewiseBlock (edgewiseBlock)
open HeckeColengthEdgewiseCancellation (edgeWeightInverses)
open HeckeColengthEdgewisePairingDiagonal (monic_edgewise_pairing_diagonal_at)
open HeckeColengthExponentWords (exponentCount variableCount degree)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPairingDiagonalMatrix (pairingDiagonal dualPairingDiagonal)
open HeckeColengthPairingDiagonalProvider (pairingPower)
open HeckeColengthPivotMatrix (unitVector zeroVector)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueMatrixIdentity (residueIdentity residue_identity_cell_at monic_residue_identity_left_dims_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct residueMatrixProductDims)
open HeckeColengthResidueMatrixScalar (residueMatrixScale residue_matrix_scale_cell_at residue_matrix_product_scale_left_at)
open HeckeColengthResidueSums (scalarVector scalar_vector_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem scaled_identity_coordinate_at (P a n i j l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let r := modulus P
    let d := width P
    let I := residueIdentity P n
    Γ ⊢[PRAAx] entry (cell (residueMatrixScale P a I n n) i j) l ≐
      entry (sel (eqb i j) (scalarVector r d a (unitVector P)) (zeroVector P)) l := by
  intro r d I
  let U := unitVector P
  let Z := zeroVector P
  let X := scalarVector r d a U
  let Y := cell I i j
  have atY := residue_identity_cell_at P n i j hi hj
  refine (entry_congr (residue_matrix_scale_cell_at P a I n n i j hi hj) (.eqRefl l)).eqTrans ?_
  refine .orE (eq_or_ne i j) ?_ ?_
  · let Δ := (i ≐ j) :: Γ
    have same : Δ ⊢[PRAAx] i ≐ j := Prf.hyp0
    have y : Δ ⊢[PRAAx] Y ≐ U := atY.wk.eqTrans (sel_one (eqb_of_eq same))
    have x : Δ ⊢[PRAAx] scalarVector r d a Y ≐ X := by
      ipra_congr (scalarVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl r, .eqRefl d, .eqRefl a, y]
    exact entry_congr (x.eqTrans (sel_one (eqb_of_eq same)).eqSymm) (.eqRefl l)
  · let Δ := neg (i ≐ j) :: Γ
    have away : Δ ⊢[PRAAx] neg (i ≐ j) := Prf.hyp0
    have y : Δ ⊢[PRAAx] Y ≐ Z := atY.wk.eqTrans (sel_zero (eqb_of_ne away))
    have z := zero_coordinates_at Z d l (packed_zero_coordinates r d) hl
    have prod : Δ ⊢[PRAAx] entry (scalarVector r d a Y) l ≐ zero :=
      (scalar_vector_at r d a Y l hl.wk).eqTrans
        ((congrAp2 remF ((congrMul (.eqRefl a) ((entry_congr y (.eqRefl l)).eqTrans z.wk)).eqTrans (mul_zero a))
            (.eqRefl r)).eqTrans (rem_zero r))
    have target : Δ ⊢[PRAAx] entry (sel (eqb i j) X Z) l ≐ zero :=
      (entry_congr (sel_zero (eqb_of_ne away)) (.eqRefl l)).eqTrans z.wk
    exact prod.eqTrans target.eqSymm

/-- The original computed center pays the actual scalar-identity matrix word. -/
theorem monic_edgewise_pairing_scaled_identity_at (P p h f D F S U V H E i j l : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le two (pw p h)) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw (pw p h) D))
    (rank : Γ ⊢[PRAAx] le one (variableCount P)) (degreeBound : Γ ⊢[PRAAx] lt (degree P) (pw p f))
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one (exponentCount P))
    (hi : Γ ⊢[PRAAx] lt i ((H*E)*(exponentCount P))) (hj : Γ ⊢[PRAAx] lt j ((H*E)*(exponentCount P))) :
    let q := pw p h
    let C := monicProductWord q D F
    let R := rawPacketFromTensor q D C S
    let W := exponentCount P
    let n := (H*E)*W
    let X := pairingDiagonal R P p h f
    let Y := dualPairingDiagonal R P
    let L := edgewiseBlock R C U X H E W
    let K := edgewiseBlock R C V Y H E W
    let I := residueMatrixScale R (pw p (pairingPower P f)) (residueIdentity R n) n n
    (Γ ⊢[PRAAx] edgeWeightInverses R C U V H E) →
    (Γ ⊢[PRAAx] lt l (width R)) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProduct R C L K n) i j) l ≐
      rem (entry (cell I i j) l) (modulus R)) := by
  intro q C R W n X Y L K I inv hl
  exact (monic_edgewise_pairing_diagonal_at P p h f D F S U V H E i j l hp hh hq hD hF rank degreeBound hE hW hi hj inv hl).eqTrans
    (congrAp2 remF (scaled_identity_coordinate_at R (pw p (pairingPower P f)) n i j l hi hj hl).eqSymm (.eqRefl (modulus R)))

/-- Apply the packed scalar identity to every column of a rectangular
incidence matrix at the original residue precision. -/
theorem monic_scaled_identity_left_dims_at (q D F S a A n cols i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j cols) :
    let C := monicProductWord q D F
    let R := rawPacketFromTensor q D C S
    let I := residueMatrixScale R a (residueIdentity R n) n n
    (Γ ⊢[PRAAx] lt l (width R)) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProductDims R C I A n n cols) i j) l ≐
      rem (a * entry (cell A i j) l) (modulus R)) := by
  intro C R I hl
  let r := modulus R
  let y := entry (cell A i j) l
  have pos := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have scale := residue_matrix_product_scale_left_at R C (residueIdentity R n) A a n n cols i j l pos hi hj hl
  have drop := monic_residue_identity_left_dims_at q D F S A n cols i j l hq hD hF hi hj hl
  exact scale.eqTrans (rem_mul_congr (Common.pos_of_one_le pos) (.eqRefl (rem a r))
    ((congrAp2 remF drop (.eqRefl r)).eqTrans (rem_rem' y (Common.pos_of_one_le pos))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthEdgePairingScaledIdentity
