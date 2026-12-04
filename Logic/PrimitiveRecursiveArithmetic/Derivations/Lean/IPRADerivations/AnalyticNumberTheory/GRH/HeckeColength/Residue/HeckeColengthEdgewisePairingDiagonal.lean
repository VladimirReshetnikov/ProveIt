import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthPairingDiagonalMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthEdgewiseCancellation

/-! After cancelling the edge transitions, the original two pairing
matrices give a scalar identity in the full weight-edge-monomial order. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthEdgewisePairingDiagonal

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthEdgewiseBlock (edgeOf weightOf edgeIndex edgewiseBlock edgewise_block_same_edge_at edgewise_block_distinct_edges_at)
open HeckeColengthEdgewiseCancellation (edgeWeightInverses edgeIdentityFamily monic_edgewise_cancel_at)
open HeckeColengthExponentWords (variableCount degree exponentCount)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPairingDiagonalMatrix (pairingDiagonal dualPairingDiagonal scaledPairingIdentity
  scaled_pairing_identity_at monic_pairing_diagonal_product_at)
open HeckeColengthPairingDiagonalProvider (pairingPower)
open HeckeColengthPivotMatrix (zeroVector unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive raw_packet_tensor_unit_certified)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueMatrixIdentity (residueIdentity residue_identity_cell_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct)
open HeckeColengthResidueSums (scalarVector)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthResidueUnitLaws (certified_left_unit_at)
open HeckeColengthResidueZeroFold (packed_zero_coordinates product_vector_zero)
open TerminalJetResidueProducts (zero_coordinates_at zero_coordinates_congr)

set_option autoImplicit false
set_option maxHeartbeats 590000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem edge_address_readback (E W i : PTm k) (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] edgeIndex E W (weightOf E W i) (edgeOf E W i) (rem i W) ≐ i := by
  have e := (div_mod_at (x := quo i W) (y := E) (Common.pos_of_one_le hE)).andE₁
  have w := (div_mod_at (x := i) (y := W) (Common.pos_of_one_le hW)).andE₁
  change Γ ⊢[PRAAx] (quo (quo i W) E*E+rem (quo i W) E)*W+rem i W ≐ i
  have reorder : Γ ⊢[PRAAx] (quo (quo i W) E*E+rem (quo i W) E)*W+rem i W ≐
      W*(E*quo (quo i W) E+rem (quo i W) E)+rem i W := by ipra_ring
  exact reorder.eqTrans ((congrAdd (congrMul (.eqRefl W) e.eqSymm) (.eqRefl _)).eqTrans w.eqSymm)

private theorem edge_address_equal (E W i j : PTm k) (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W)
    (hw : Γ ⊢[PRAAx] weightOf E W i ≐ weightOf E W j)
    (he : Γ ⊢[PRAAx] edgeOf E W i ≐ edgeOf E W j)
    (hm : Γ ⊢[PRAAx] rem i W ≐ rem j W) : Γ ⊢[PRAAx] i ≐ j :=
  (edge_address_readback E W i hE hW).eqSymm.eqTrans
    ((congrAdd (congrMul (congrAdd (congrMul hw (.eqRefl E)) he) (.eqRefl W)) hm).eqTrans
      (edge_address_readback E W j hE hW))

private theorem edge_identity_weight_at (R H E W i j : PTm k)
    (he : Γ ⊢[PRAAx] lt (edgeOf E W i) E)
    (hi : Γ ⊢[PRAAx] lt (weightOf E W i) H) (hj : Γ ⊢[PRAAx] lt (weightOf E W j) H) :
    Γ ⊢[PRAAx] cell (entry (edgeIdentityFamily R H E) (edgeOf E W i)) (weightOf E W i) (weightOf E W j) ≐
      sel (eqb (weightOf E W i) (weightOf E W j)) (unitVector R) (zeroVector R) := by
  have id : Γ ⊢[PRAAx] entry (edgeIdentityFamily R H E) (edgeOf E W i) ≐ residueIdentity R H := by
    simpa only [edgeIdentityFamily, inst2, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero] using
      sequence_decode (var 1 : PTm 2) he
  exact (entry_congr (entry_congr id (.eqRefl _)) (.eqRefl _)).eqTrans (residue_identity_cell_at R H _ _ hi hj)

private theorem live_weight (H E W i : PTm k) (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W)
    (hi : Γ ⊢[PRAAx] lt i ((H*E)*W)) : Γ ⊢[PRAAx] lt (weightOf E W i) H := by
  have reorder : Γ ⊢[PRAAx] (H*E)*W ≐ W*(E*H) := by ipra_ring
  exact Division.quo_lt_of_lt_mul (Common.pos_of_one_le hE)
    (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hW) (lt_congr (.eqRefl i) reorder hi))

/-- The actual packed product of the original two transition-and-pairing
blocks is the source scalar identity in all ambient coordinates. -/
theorem monic_edgewise_pairing_diagonal_at (P p h f D F S U V H E i j l : PTm k)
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
    (Γ ⊢[PRAAx] edgeWeightInverses R C U V H E) →
    (Γ ⊢[PRAAx] lt l (width R)) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProduct R C L K n) i j) l ≐
      rem (entry (sel (eqb i j) (scalarVector (modulus R) (width R) (pw p (pairingPower P f))
        (unitVector R)) (zeroVector R)) l) (modulus R)) := by
  intro q C R W n X Y L K inverse hl
  let r := modulus R
  let d := width R
  let T := productTable R C
  let A := scalarVector r d (pw p (pairingPower P f)) (unitVector R)
  let Z := zeroVector R
  let e := edgeOf E W i
  let e' := edgeOf E W j
  let w := weightOf E W i
  let w' := weightOf E W j
  let m := rem i W
  let m' := rem j W
  let I := edgeIdentityFamily R H E
  let B := residueMatrixProduct R C X Y W
  let Iij := cell (entry I e) w w'
  let Bij := cell B m m'
  let out := productVector r T d Iij Bij
  have rpos := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have u := raw_packet_tensor_unit_certified q D C S (monic_tensor_unit_search_succeeds q D F hq hD hF)
  have identity := edge_identity_weight_at R H E W i j (rem_lt _ _ hE) (live_weight H E W i hE hW hi) (live_weight H E W j hE hW hj)
  have mLive : Γ ⊢[PRAAx] lt m W := rem_lt _ _ hW
  have m'Live : Γ ⊢[PRAAx] lt m' W := rem_lt _ _ hW
  have diag := monic_pairing_diagonal_product_at P p h f D F S m m' l hp hh hD hF rank mLive m'Live degreeBound hl
  have val := scaled_pairing_identity_at R P p f m m' mLive m'Live
  have zeroEntry := zero_coordinates_at Z d l (packed_zero_coordinates r d) hl
  have remZero : Γ ⊢[PRAAx] rem (entry Z l) r ≐ zero :=
    (congrAp2 remF zeroEntry (.eqRefl _)).eqTrans (rem_zero _)
  refine (monic_edgewise_cancel_at q D F S U V X Y H E W i j l hq hD hF hE hW hi hj inverse hl).eqTrans ?_
  refine .orE (eq_or_ne i j) ?_ ?_
  · let Δ := (i ≐ j) :: Γ
    have same : Δ ⊢[PRAAx] i ≐ j := Prf.hyp0
    have ee : Δ ⊢[PRAAx] e ≐ e' := congrAp2 remF (congrAp2 quoF same (.eqRefl W)) (.eqRefl E)
    have ww : Δ ⊢[PRAAx] w ≐ w' := congrAp2 quoF (congrAp2 quoF same (.eqRefl W)) (.eqRefl E)
    have mm : Δ ⊢[PRAAx] m ≐ m' := congrAp2 remF same (.eqRefl W)
    have middle := edgewise_block_same_edge_at R C I B H E W i j hi.wk hj.wk ee
    have a : Δ ⊢[PRAAx] Iij ≐ unitVector R := identity.wk.eqTrans (sel_one (eqb_of_eq ww))
    have prod : Δ ⊢[PRAAx] out ≐ productVector r T d (unitVector R) Bij := by
      unfold out
      ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl r, .eqRefl T, .eqRefl d, a, .eqRefl Bij]
    have unitProd := certified_left_unit_at (Γ := Δ) R C (unitWord R) Bij l rpos.wk u.wk hl.wk
    have v := entry_congr (val.wk.eqTrans (sel_one (eqb_of_eq mm))) (.eqRefl l)
    have atValue := (congrAp2 remF diag.wk (.eqRefl r)).eqTrans ((rem_rem' _ (Common.pos_of_one_le rpos.wk)).eqTrans
      (congrAp2 remF v (.eqRefl r)))
    have target : Δ ⊢[PRAAx] rem (entry (sel (eqb i j) A Z) l) r ≐ rem (entry A l) r :=
      congrAp2 remF (entry_congr (sel_one (eqb_of_eq same)) (.eqRefl l)) (.eqRefl r)
    exact (entry_congr (middle.eqTrans prod) (.eqRefl l)).eqTrans (unitProd.eqTrans (atValue.eqTrans target.eqSymm))
  · let Δ := neg (i ≐ j) :: Γ
    have away : Δ ⊢[PRAAx] neg (i ≐ j) := Prf.hyp0
    have target : Δ ⊢[PRAAx] rem (entry (sel (eqb i j) A Z) l) r ≐ zero :=
      (congrAp2 remF (entry_congr (sel_zero (eqb_of_ne away)) (.eqRefl l)) (.eqRefl r)).eqTrans remZero.wk
    refine Prf.eqTrans ?_ target.eqSymm
    refine .orE (eq_or_ne e e') ?_ ?_
    · let Δ' := (e ≐ e') :: Δ
      have sameEdge : Δ' ⊢[PRAAx] e ≐ e' := Prf.hyp0
      have middle := edgewise_block_same_edge_at R C I B H E W i j hi.wk.wk hj.wk.wk sameEdge
      refine (entry_congr middle (.eqRefl l)).eqTrans ?_
      refine .orE (eq_or_ne w w') ?_ ?_
      · let Δ'' := (w ≐ w') :: Δ'
        have sameWeight : Δ'' ⊢[PRAAx] w ≐ w' := Prf.hyp0
        have diffMonomial : Δ'' ⊢[PRAAx] neg (m ≐ m') := .impI (away.wk.wk.wk.impE
          (edge_address_equal E W i j hE.wk.wk.wk.wk hW.wk.wk.wk.wk sameWeight.wk sameEdge.wk.wk Prf.hyp0))
        have a : Δ'' ⊢[PRAAx] Iij ≐ unitVector R := identity.wk.wk.wk.eqTrans (sel_one (eqb_of_eq sameWeight))
        have prod : Δ'' ⊢[PRAAx] out ≐ productVector r T d (unitVector R) Bij := by
          unfold out
          ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
            with [.eqRefl r, .eqRefl T, .eqRefl d, a, .eqRefl Bij]
        have unitProd := certified_left_unit_at (Γ := Δ'') R C (unitWord R) Bij l rpos.wk.wk.wk u.wk.wk.wk hl.wk.wk.wk
        have v := entry_congr (val.wk.wk.wk.eqTrans (sel_zero (eqb_of_ne diffMonomial))) (.eqRefl l)
        have atValue := (congrAp2 remF diag.wk.wk.wk (.eqRefl r)).eqTrans
          ((rem_rem' _ (Common.pos_of_one_le rpos.wk.wk.wk)).eqTrans (congrAp2 remF v (.eqRefl r)))
        exact (entry_congr prod (.eqRefl l)).eqTrans (unitProd.eqTrans (atValue.eqTrans remZero.wk.wk.wk))
      · let Δ'' := neg (w ≐ w') :: Δ'
        have diffWeight : Δ'' ⊢[PRAAx] neg (w ≐ w') := Prf.hyp0
        have a : Δ'' ⊢[PRAAx] Iij ≐ Z := identity.wk.wk.wk.eqTrans (sel_zero (eqb_of_ne diffWeight))
        have zeros := zero_coordinates_congr d a.eqSymm (packed_zero_coordinates r d)
        exact zero_coordinates_at out d l (product_vector_zero r T d Iij Bij (.orI₁ zeros)) hl.wk.wk.wk
    · let Δ' := neg (e ≐ e') :: Δ
      have diffEdge : Δ' ⊢[PRAAx] neg (e ≐ e') := Prf.hyp0
      exact (entry_congr (edgewise_block_distinct_edges_at R C I B H E W i j hi.wk.wk hj.wk.wk diffEdge) (.eqRefl l)).eqTrans zeroEntry.wk.wk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthEdgewisePairingDiagonal
