import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthEdgewiseProductFactors
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixIdentity

/-! Cancel the literal edge transition against its inverse on each
weight block of the original Hecke pairing. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthEdgewiseCancellation

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthEdgewiseBlock (edgeOf weightOf edgewiseBlock edgewise_block_same_edge_at edgewise_block_distinct_edges_at)
open HeckeColengthEdgewiseProductFactors (edgeWeightProducts subst_edgeWeightProducts edge_weight_products_at monic_edgewise_mul_at)
open HeckeColengthMonicResidueRepack (product_vector_congr_residues)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueMatrixCongruence (equalResidueMatrices subst_equalResidueMatrices equal_residue_matrix_at)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open TerminalJetResidueProducts (equalResidues)

set_option autoImplicit false
set_option maxHeartbeats 680000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Each edge's product with its own inverse is the identity in the
same original weight order and same residue basis. -/
def edgeWeightInverses (P C U V H E : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift E) ⟶
    equalResidueMatrices (Syn.shift (modulus P)) (Syn.shift (width P)) (Syn.shift H)
      (entry (Syn.shift (edgeWeightProducts P C U V H E)) (var 0))
      (Syn.shift (residueIdentity P H)))

ipra_subst edgeWeightInverses [Fm.subst_imp, subst_lt, subst_equalResidueMatrices, subst_entry, subst_edgeWeightProducts,
  subst_residueIdentity, modulus, width, subst_fstT, subst_sndT, Syn.subst_shift, Syn.shift_subst, Syn.shift, Syn.subst_subst]

/-- The constant identity weight block at every original edge. -/
def edgeIdentityFamily (P H E : PTm k) : PTm k := sequence (var 1) E (residueIdentity P H)
ipra_subst edgeIdentityFamily [subst_sequence, subst_residueIdentity]

private theorem edge_identity_family_at (P H E e : PTm k) (he : Γ ⊢[PRAAx] lt e E) :
    Γ ⊢[PRAAx] entry (edgeIdentityFamily P H E) e ≐ residueIdentity P H := by
  simpa only [edgeIdentityFamily, inst2, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero] using
    sequence_decode (var 1 : PTm 2) he

private theorem edge_identity_comparison_at (P C U V H E e : PTm k)
    (h : Γ ⊢[PRAAx] edgeWeightInverses P C U V H E) (he : Γ ⊢[PRAAx] lt e E) :
    Γ ⊢[PRAAx] equalResidueMatrices (modulus P) (width P) H
      (entry (edgeWeightProducts P C U V H E) e) (residueIdentity P H) := by
  have test : Γ ⊢[PRAAx] lt e E ⟶ equalResidueMatrices (modulus P) (width P) H
      (entry (edgeWeightProducts P C U V H E) e) (residueIdentity P H) := by
    ipra_simpa_inst [edgeWeightInverses, Fm.subst_imp, subst_lt, subst_equalResidueMatrices, subst_entry] using Prf.allE e h
  exact test.impE he

/-- On the original packed center product, cancel the exact
transition/inverse pairs and keep the full monomial contraction. -/
theorem monic_edgewise_cancel_at (q D F S U V A B H E W i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W)
    (hi : Γ ⊢[PRAAx] lt i ((H*E)*W)) (hj : Γ ⊢[PRAAx] lt j ((H*E)*W)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let n := (H*E)*W
    let L := edgewiseBlock P C U A H E W
    let K := edgewiseBlock P C V B H E W
    let middle := edgewiseBlock P C (edgeIdentityFamily P H E) (residueMatrixProduct P C A B W) H E W
    (Γ ⊢[PRAAx] edgeWeightInverses P C U V H E) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProduct P C L K n) i j) l ≐ entry (cell middle i j) l) := by
  intro C P n L K middle inverse hl
  let e := edgeOf E W i
  let pr := edgeWeightProducts P C U V H E
  let IDs := edgeIdentityFamily P H E
  let ab := residueMatrixProduct P C A B W
  let Y := cell ab (rem i W) (rem j W)
  let r := modulus P
  let d := width P
  let T := productTable P C
  let a := weightOf E W i
  let b := weightOf E W j
  have he : Γ ⊢[PRAAx] lt e E := rem_lt _ _ hE
  have hw (s : PTm k) (hs : Γ ⊢[PRAAx] lt s n) : Γ ⊢[PRAAx] lt (weightOf E W s) H := by
    have reorder : Γ ⊢[PRAAx] n ≐ W*(E*H) := by
      change Γ ⊢[PRAAx] (H*E)*W ≐ W*(E*H)
      ipra_ring
    exact Division.quo_lt_of_lt_mul (Common.pos_of_one_le hE)
      (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hW) (lt_congr (.eqRefl s) reorder hs))
  have pos := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  refine (monic_edgewise_mul_at q D F S U V A B H E W i j l hq hD hF hE hW hi hj hl).eqTrans ?_
  refine .orE (eq_or_ne e (edgeOf E W j)) ?_ ?_
  · let Δ := (e ≐ edgeOf E W j) :: Γ
    have same : Δ ⊢[PRAAx] e ≐ edgeOf E W j := Prf.hyp0
    have source := edgewise_block_same_edge_at P C pr ab H E W i j hi.wk hj.wk same
    have target := edgewise_block_same_edge_at P C IDs ab H E W i j hi.wk hj.wk same
    have comp := edge_identity_comparison_at (Γ := Δ) P C U V H E e inverse.wk he.wk
    have terms := equal_residue_matrix_at r d H (entry pr e) (residueIdentity P H) a b comp (hw i hi).wk (hw j hj).wk
    have prod := product_vector_congr_residues r T d (cell (entry pr e) a b) Y (cell (residueIdentity P H) a b) Y
      pos.wk terms (.allI (.impI (.eqRefl _)))
    have idRead := edge_identity_family_at (Γ := Δ) P H E e he.wk
    have idCell : Δ ⊢[PRAAx] cell (residueIdentity P H) a b ≐ cell (entry IDs e) a b :=
      entry_congr (entry_congr idRead.eqSymm (.eqRefl a)) (.eqRefl b)
    have rewrite : Δ ⊢[PRAAx] productVector r T d (cell (residueIdentity P H) a b) Y ≐
        productVector r T d (cell (entry IDs e) a b) Y := by
      ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl r, .eqRefl T, .eqRefl d, idCell, .eqRefl Y]
    exact entry_congr (source.eqTrans (prod.eqTrans (rewrite.eqTrans target.eqSymm))) (.eqRefl l)
  · let Δ := neg (e ≐ edgeOf E W j) :: Γ
    have away : Δ ⊢[PRAAx] neg (e ≐ edgeOf E W j) := Prf.hyp0
    have s := edgewise_block_distinct_edges_at P C pr ab H E W i j hi.wk hj.wk away
    have t := edgewise_block_distinct_edges_at P C IDs ab H E W i j hi.wk hj.wk away
    exact entry_congr (s.eqTrans t.eqSymm) (.eqRefl l)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthEdgewiseCancellation
