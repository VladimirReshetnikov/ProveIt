import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthEdgewiseBlock
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthEdgeSliceSum

/-! Collapse an exact packed edge product to the double contraction
over the single common edge. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthEdgewiseProductSum

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthCarryCoefficientSum (carryDotSum dotBody dotData subst_dotData dot_body_at)
open HeckeColengthEdgeSliceSum (edgeMonomialMaskBody masked_edge_monomial_term_at sum_fixed_edge_and_monomial)
open HeckeColengthEdgewiseBlock (edgeOf subst_edgeOf weightOf edgewiseBlock subst_edgewiseBlock
  edgewise_block_distinct_edges_at monic_edgewise_product_same_edge_summand_at)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (zeroVector)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct residue_matrix_product_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthResidueZeroFold (packed_zero_coordinates product_vector_zero)
open TerminalJetResidueProducts (zero_coordinates_at zero_coordinates_congr)

set_option autoImplicit false
set_option maxHeartbeats 730000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- A coordinate splits into the same-edge Schur-weight product and
the corresponding monomial-block product. -/
def splitTerm (P C U V A B E W i j h b l : PTm k) : PTm k :=
  let mul := productVector (modulus P) (productTable P C) (width P)
  let e := edgeOf E W i
  let u := cell (entry U e) (weightOf E W i) h
  let v := cell (entry V e) h (weightOf E W j)
  let a := cell A (rem i W) b
  let b' := cell B b (rem j W)
  entry (mul (mul u v) (mul a b')) l

ipra_subst splitTerm [subst_productVector, subst_productTable, subst_entry, subst_cell, subst_edgeOf,
  HeckeColengthEdgewiseBlock.subst_weightOf, rem, subst_ap2, width, modulus, subst_fstT, subst_sndT]

def splitData (P C U V A B E W i j l : PTm k) : PTm k := pairVector 10 ![P,C,U,V,A,B,E,W,i,j,l]
ipra_subst splitData [pairVector, subst_pairT]

private def field (y : PTm k) (i : Fin 11) : PTm k := pairVectorField 10 y i
private theorem subst_field {n : ℕ} (s : Fin k → PTm n) (y : PTm k) (i : Fin 11) :
    Syn.subst s (field y i) = field (Syn.subst s y) i := subst_pairVectorField s 10 y i

/-- The same contraction term when used as a two-index sum body. -/
def splitBody : PTm 3 :=
  let x := var 2
  splitTerm (field x 0) (field x 1) (field x 2) (field x 3) (field x 4) (field x 5)
    (field x 6) (field x 7) (field x 8) (field x 9) (var 0) (var 1) (field x 10)

theorem split_body_at (P C U V A B E W i j h b l : PTm k) :
    Γ ⊢[PRAAx] inst3 splitBody h b (splitData P C U V A B E W i j l) ≐ splitTerm P C U V A B E W i j h b l := by
  simp only [splitBody, inst3, subst_splitTerm, subst_field, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have read (r : Fin 11) : Γ ⊢[PRAAx] field (splitData P C U V A B E W i j l) r ≐ ![P,C,U,V,A,B,E,W,i,j,l] r :=
    pairVectorField_eq 10 ![P,C,U,V,A,B,E,W,i,j,l] (.eqRefl _) r
  ipra_congr (splitTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9)
      (var 10) (var 11) (var 12) : PTm 13)
    with [read 0, read 1, read 2, read 3, read 4, read 5, read 6, read 7, read 8, read 9, .eqRefl h, .eqRefl b, read 10]

private theorem edgewise_masked_product_summand_at (q D F S U V A B H E W i j s l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i ((H*E)*W)) (hj : Γ ⊢[PRAAx] lt j ((H*E)*W))
    (hs : Γ ⊢[PRAAx] lt s ((H*E)*W)) (same : Γ ⊢[PRAAx] edgeOf E W i ≐ edgeOf E W j) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let L := edgewiseBlock P C U A H E W
    let K := edgewiseBlock P C V B H E W
    let e := edgeOf E W i
    let data := splitData P C U V A B E W i j l
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] inst2 dotBody s (dotData P C L K i j l) ≐
      inst2 (BlockSum.flatB (edgeMonomialMaskBody splitBody)) s (pairT W (pairT E (pairT e data)))) := by
  intro C P L K e data hl
  let a := edgeOf E W s
  let h := weightOf E W s
  let b := rem s W
  let target := splitTerm P C U V A B E W i j h b l
  have mask := (masked_edge_monomial_term_at (Γ := Γ) splitBody s W E e data).eqTrans
    (congrMul (.eqRefl _) (split_body_at P C U V A B E W i j h b l))
  refine .orE (eq_or_ne e a) ?_ ?_
  · let Δ := (e ≐ a) :: Γ
    have eq : Δ ⊢[PRAAx] e ≐ a := Prf.hyp0
    have summand : Δ ⊢[PRAAx] inst2 dotBody s (dotData P C L K i j l) ≐ target :=
      monic_edgewise_product_same_edge_summand_at q D F S U V A B H E W i j s l hq.wk hD.wk hF.wk
        hi.wk hj.wk hs.wk eq (eq.eqSymm.eqTrans same.wk)
    exact summand.eqTrans ((mask.wk.eqTrans
      ((congrMul (eqb_of_eq eq) (.eqRefl target)).eqTrans (one_mul target))).eqSymm)
  · let Δ := neg (e ≐ a) :: Γ
    have ne : Δ ⊢[PRAAx] neg (e ≐ a) := Prf.hyp0
    have off := edgewise_block_distinct_edges_at P C U A H E W i s hi.wk hs.wk ne
    let r := modulus P
    let d := width P
    let T := productTable P C
    let X := cell L i s
    let Y := cell K s j
    have z := zero_coordinates_congr d off.eqSymm (packed_zero_coordinates r d)
    have src := (dot_body_at (Γ := Δ) P C L K i j s l).eqTrans
      (zero_coordinates_at (productVector r T d X Y) d l (product_vector_zero r T d X Y (.orI₁ z)) hl.wk)
    exact src.eqTrans ((mask.wk.eqTrans
      ((congrMul (eqb_of_ne ne) (.eqRefl target)).eqTrans (zero_mul target))).eqSymm)

/-- The center product between the two edge incidence matrices,
at a common edge, uses exactly its original weight and monomial
summation ranges, with no summand from a different edge. -/
theorem monic_edgewise_product_same_edge_at (q D F S U V A B H E W i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W)
    (hi : Γ ⊢[PRAAx] lt i ((H*E)*W)) (hj : Γ ⊢[PRAAx] lt j ((H*E)*W))
    (same : Γ ⊢[PRAAx] edgeOf E W i ≐ edgeOf E W j) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let n := (H*E)*W
    let L := edgewiseBlock P C U A H E W
    let K := edgewiseBlock P C V B H E W
    let data := splitData P C U V A B E W i j l
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProduct P C L K n) i j) l ≐
      rem (ap2 (sumF (oB splitBody)) H (pairT W data)) (modulus P)) := by
  intro C P n L K data hl
  let e := edgeOf E W i
  let y := pairT W (pairT E (pairT e data))
  let f := BlockSum.flatB (edgeMonomialMaskBody splitBody)
  have he : Γ ⊢[PRAAx] lt e E := rem_lt _ _ hE
  have read : Γ ⊢[PRAAx] carryDotSum P C L K n i j l ≐ ap2 (sumF (oB splitBody)) H (pairT W data) := by
    refine (sum_congr_bounded dotBody f (dotData P C L K i j l) y n (.allI (.impI ?_))).eqTrans
      (sum_fixed_edge_and_monomial splitBody H E W e data hE hW he)
    let s : PTm (k+1) := var 0
    let Δ := lt s (Syn.shift n) :: Γ.map Fm.shift
    let sh (u : PTm k) := Syn.shift u
    have hq' : Δ ⊢[PRAAx] le two (sh q) := by
      change Δ ⊢[PRAAx] le (num 2) (sh q)
      exact (shift_two_le hq).wk
    have hD' : Δ ⊢[PRAAx] le one (sh D) := (Order.shift_one_le hD).wk
    have hF' : Δ ⊢[PRAAx] lt (sh F) (pw (sh q) (sh D)) := by
      simpa only [sh, Syn.shift, pw, subst_ap2] using (Order.shift_lt hF).wk
    have hi' : Δ ⊢[PRAAx] lt (sh i) ((sh H*sh E)*sh W) := by
      simpa only [sh, Syn.shift, PTm.subst_mul] using (Order.shift_lt hi).wk
    have hj' : Δ ⊢[PRAAx] lt (sh j) ((sh H*sh E)*sh W) := by
      simpa only [sh, Syn.shift, PTm.subst_mul] using (Order.shift_lt hj).wk
    have hs' : Δ ⊢[PRAAx] lt s ((sh H*sh E)*sh W) := by
      simpa only [Δ, n, sh, Syn.shift, PTm.subst_mul] using (Prf.hyp0 : Δ ⊢[PRAAx] lt s (Syn.shift n))
    have same' : Δ ⊢[PRAAx] edgeOf (sh E) (sh W) (sh i) ≐ edgeOf (sh E) (sh W) (sh j) := by
      simpa only [sh, Syn.shift, Fm.shift, Fm.subst_eq, subst_edgeOf] using same.shift.wk
    have hl' : Δ ⊢[PRAAx] lt (sh l)
        (width (rawPacketFromTensor (sh q) (sh D) (monicProductWord (sh q) (sh D) (sh F)) (sh S))) := by
      simpa only [sh, Syn.shift, width, P, C, subst_rawPacketFromTensor, subst_monicProductWord,
        subst_fstT, subst_sndT] using (Order.shift_lt hl).wk
    have term := edgewise_masked_product_summand_at (sh q) (sh D) (sh F) (sh S) (sh U) (sh V) (sh A)
      (sh B) (sh H) (sh E) (sh W) (sh i) (sh j) s (sh l) hq' hD' hF' hi' hj' hs' same' hl'
    simpa only [Δ, s, sh, Syn.shift, P, C, L, K, e, data, y, f, subst_dotData, subst_edgeOf, subst_edgewiseBlock,
      subst_rawPacketFromTensor, subst_monicProductWord, subst_pairT, subst_splitData] using term
  exact (residue_matrix_product_at P C L K n i j l hi hj hl).eqTrans
    (congrAp2 remF read (.eqRefl (modulus P)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthEdgewiseProductSum
