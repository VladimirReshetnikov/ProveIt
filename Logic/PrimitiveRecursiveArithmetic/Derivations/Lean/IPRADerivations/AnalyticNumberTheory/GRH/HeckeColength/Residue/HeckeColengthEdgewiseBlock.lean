import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixProduct
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueZeroFold
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicCommutative
import IPRADerivations.Core.BlockSum

/-! Pack the original edgewise Kronecker matrices in the order
`((weight, edge), monomial)`. Distinct edges have zero contraction. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthEdgewiseBlock

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthCarryCoefficientSum (dotBody dotData subst_dotData dot_body_at carryDotSum)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (zeroVector)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct residue_matrix_product_at)
open HeckeColengthResidueZeroFold (packed_zero_coordinates product_vector_zero)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)
open TerminalJetResidueProducts (zero_coordinates_at zero_coordinates_congr)

set_option autoImplicit false
set_option maxHeartbeats 570000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The edge component of an ambient index. The monomial coordinate
runs faster than the edge, which runs faster than the weight. -/
def edgeOf (E B i : PTm k) : PTm k := rem (quo i B) E
ipra_subst edgeOf [rem, quo, subst_ap2]

/-- The weight component of an ambient index. -/
def weightOf (E B i : PTm k) : PTm k := quo (quo i B) E
ipra_subst weightOf [quo, subst_ap2]

/-- The source-relative address of a weight, edge and monomial. -/
def edgeIndex (E B h e β : PTm k) : PTm k := (h*E+e)*B+β
ipra_subst edgeIndex [PTm.subst_mul, PTm.subst_add]

theorem edge_index_lt (H E B h e β : PTm k)
    (hh : Γ ⊢[PRAAx] lt h H) (he : Γ ⊢[PRAAx] lt e E) (hβ : Γ ⊢[PRAAx] lt β B) :
    Γ ⊢[PRAAx] lt (edgeIndex E B h e β) ((H*E)*B) :=
  Order.mul_add_lt_mul (Order.mul_add_lt_mul hh he) hβ

/-- The bounded address reads back the three original coordinates. -/
theorem edge_index_coordinates (E B h e β : PTm k)
    (hE : Γ ⊢[PRAAx] le one E) (hB : Γ ⊢[PRAAx] le one B)
    (he : Γ ⊢[PRAAx] lt e E) (hβ : Γ ⊢[PRAAx] lt β B) :
    let i := edgeIndex E B h e β
    Γ ⊢[PRAAx] (weightOf E B i ≐ h) ⋏ (edgeOf E B i ≐ e) ⋏ (rem i B ≐ β) := by
  intro i
  have outer := BlockSum.qr_block (Common.pos_of_one_le hB) hβ (i := h*E+e)
  have inner := BlockSum.qr_block (Common.pos_of_one_le hE) he (i := h)
  exact .andI ((congrAp2 quoF outer.andE₁ (.eqRefl E)).eqTrans inner.andE₁)
    (.andI ((congrAp2 remF outer.andE₁ (.eqRefl E)).eqTrans inner.andE₂) outer.andE₂)

private def blockData (P C U A E B : PTm k) : PTm k := pairVector 5 ![P,C,U,A,E,B]
ipra_subst blockData [pairVector, subst_pairT]

private def get (X : PTm k) (i : Fin 6) : PTm k := pairVectorField 5 X i
private theorem subst_get {n : ℕ} (s : Fin k → PTm n) (X : PTm k) (i : Fin 6) :
    Syn.subst s (get X i) = get (Syn.subst s X) i := subst_pairVectorField s 5 X i

private theorem get_at (P C U A E B : PTm k) (i : Fin 6) :
    Γ ⊢[PRAAx] get (blockData P C U A E B) i ≐ ![P,C,U,A,E,B] i :=
  pairVectorField_eq 5 ![P,C,U,A,E,B] (.eqRefl _) i

private def blockEntry (P C U A E B i j : PTm k) : PTm k :=
  sel (eqb (edgeOf E B i) (edgeOf E B j))
    (productVector (modulus P) (productTable P C) (width P)
      (cell (entry U (edgeOf E B i)) (weightOf E B i) (weightOf E B j))
      (cell A (rem i B) (rem j B)))
    (zeroVector P)
ipra_subst blockEntry [sel, subst_eqb, subst_edgeOf, subst_weightOf, subst_entry, subst_cell, subst_productVector,
  subst_productTable, residueWordVector, subst_digitRows, modulus, width, subst_fstT, subst_sndT, rem, subst_ap2]

private def blockBody : PTm 3 :=
  let x := var 2
  blockEntry (get x 0) (get x 1) (get x 2) (get x 3) (get x 4) (get x 5) (var 0) (var 1)

/-- The packet for (\mathrm{blockDiagonal}(U)\otimes A\), with
the dimensions in the source product order. -/
def edgewiseBlock (P C U A H E B : PTm k) : PTm k :=
  let n := (H*E)*B
  table blockBody n n (blockData P C U A E B)
ipra_subst edgewiseBlock [subst_table, PTm.subst_mul, subst_blockData]

private theorem edgewise_block_at (P C U A H E B i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i ((H*E)*B)) (hj : Γ ⊢[PRAAx] lt j ((H*E)*B)) :
    Γ ⊢[PRAAx] cell (edgewiseBlock P C U A H E B) i j ≐ blockEntry P C U A E B i j := by
  refine (table_lookup blockBody ((H*E)*B) ((H*E)*B) (blockData P C U A E B) i j hi hj).eqTrans ?_
  simp only [blockBody, subst_blockEntry, subst_get, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ipra_congr (blockEntry (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [get_at P C U A E B 0, get_at P C U A E B 1, get_at P C U A E B 2, get_at P C U A E B 3,
      get_at P C U A E B 4, get_at P C U A E B 5, .eqRefl i, .eqRefl j]

/-- On a common edge, read the literal exponent and weight factors. -/
theorem edgewise_block_same_edge_at (P C U A H E B i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i ((H*E)*B)) (hj : Γ ⊢[PRAAx] lt j ((H*E)*B))
    (h : Γ ⊢[PRAAx] edgeOf E B i ≐ edgeOf E B j) :
    Γ ⊢[PRAAx] cell (edgewiseBlock P C U A H E B) i j ≐
      productVector (modulus P) (productTable P C) (width P)
        (cell (entry U (edgeOf E B i)) (weightOf E B i) (weightOf E B j))
        (cell A (rem i B) (rem j B)) :=
  (edgewise_block_at P C U A H E B i j hi hj).eqTrans (sel_one (eqb_of_eq h))

/-- A cross-edge entry reads the original packet zero. -/
theorem edgewise_block_distinct_edges_at (P C U A H E B i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i ((H*E)*B)) (hj : Γ ⊢[PRAAx] lt j ((H*E)*B))
    (h : Γ ⊢[PRAAx] neg (edgeOf E B i ≐ edgeOf E B j)) :
    Γ ⊢[PRAAx] cell (edgewiseBlock P C U A H E B) i j ≐ zeroVector P :=
  (edgewise_block_at P C U A H E B i j hi hj).eqTrans (sel_zero (eqb_of_ne h))

private theorem edgewise_product_cross_term (P C U V A B H E W i j s l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i ((H*E)*W)) (hj : Γ ⊢[PRAAx] lt j ((H*E)*W))
    (hs : Γ ⊢[PRAAx] lt s ((H*E)*W)) (hl : Γ ⊢[PRAAx] lt l (width P))
    (off : Γ ⊢[PRAAx] neg (edgeOf E W i ≐ edgeOf E W j)) :
    let L := edgewiseBlock P C U A H E W
    let K := edgewiseBlock P C V B H E W
    Γ ⊢[PRAAx] inst2 dotBody s (dotData P C L K i j l) ≐ zero := by
  intro L K
  let q := modulus P
  let d := width P
  let T := productTable P C
  let X := cell L i s
  let Y := cell K s j
  refine (dot_body_at P C L K i j s l).eqTrans ?_
  apply zero_coordinates_at (productVector q T d X Y) d l _ hl
  apply product_vector_zero q T d X Y
  refine .orE (eq_or_ne (edgeOf E W i) (edgeOf E W s)) ?_ ?_
  · have sep : (edgeOf E W i ≐ edgeOf E W s) :: Γ ⊢[PRAAx]
        neg (edgeOf E W s ≐ edgeOf E W j) :=
      .impI (off.wk.wk.impE ((Prf.hyp0.wk).eqTrans Prf.hyp0))
    have right := edgewise_block_distinct_edges_at P C V B H E W s j hs.wk hj.wk sep
    exact .orI₂ (zero_coordinates_congr d right.eqSymm (packed_zero_coordinates q d))
  · have left := edgewise_block_distinct_edges_at P C U A H E W i s hi.wk hs.wk Prf.hyp0
    exact .orI₁ (zero_coordinates_congr d left.eqSymm (packed_zero_coordinates q d))

/-- The actual product fold of two original edgewise factors has
identically zero cross-edge entries, without any cancellation or
averaging assumptions on the individual blocks. -/
theorem edgewise_product_distinct_edges_at (P C U V A B H E W i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P))
    (hi : Γ ⊢[PRAAx] lt i ((H*E)*W)) (hj : Γ ⊢[PRAAx] lt j ((H*E)*W))
    (hl : Γ ⊢[PRAAx] lt l (width P))
    (off : Γ ⊢[PRAAx] neg (edgeOf E W i ≐ edgeOf E W j)) :
    let n := (H*E)*W
    let L := edgewiseBlock P C U A H E W
    let K := edgewiseBlock P C V B H E W
    Γ ⊢[PRAAx] entry (cell (residueMatrixProduct P C L K n) i j) l ≐ zero := by
  intro n L K
  have total : Γ ⊢[PRAAx] carryDotSum P C L K n i j l ≐ zero := by
    refine (sum_congr_bounded dotBody (zero : PTm 2) (dotData P C L K i j l) zero n (.allI (.impI ?_))).eqTrans
      (sum_zeroB n zero)
    let s : PTm (k+1) := var 0
    let Δ := lt s (Syn.shift n) :: Γ.map Fm.shift
    let P' := Syn.shift P
    let C' := Syn.shift C
    let U' := Syn.shift U
    let V' := Syn.shift V
    let A' := Syn.shift A
    let B' := Syn.shift B
    let H' := Syn.shift H
    let E' := Syn.shift E
    let W' := Syn.shift W
    let i' := Syn.shift i
    let j' := Syn.shift j
    let l' := Syn.shift l
    have hi' : Δ ⊢[PRAAx] lt i' ((H'*E')*W') := by
      simpa only [i', H', E', W', Syn.shift, PTm.subst_mul] using (Order.shift_lt hi).wk
    have hj' : Δ ⊢[PRAAx] lt j' ((H'*E')*W') := by
      simpa only [j', H', E', W', Syn.shift, PTm.subst_mul] using (Order.shift_lt hj).wk
    have hs' : Δ ⊢[PRAAx] lt s ((H'*E')*W') := by
      simpa only [Δ, n, H', E', W', Syn.shift, PTm.subst_mul] using (Prf.hyp0 : Δ ⊢[PRAAx] lt s (Syn.shift n))
    have hl' : Δ ⊢[PRAAx] lt l' (width P') := by
      simpa only [l', P', width, Syn.shift, subst_fstT, subst_sndT] using (Order.shift_lt hl).wk
    have off' : Δ ⊢[PRAAx] neg (edgeOf E' W' i' ≐ edgeOf E' W' j') := by
      simpa only [Δ, E', W', i', j', Syn.shift, Fm.shift, neg, Fm.subst_imp, Fm.subst_eq, Fm.subst_bot, subst_edgeOf]
        using off.shift.wk
    simpa only [Δ, s, P', C', U', V', A', B', H', E', W', i', j', l', L, K, Syn.shift, subst_dotData,
      subst_edgewiseBlock, inst2, ConciseIPRA.PTm.subst_zero] using
        edgewise_product_cross_term P' C' U' V' A' B' H' E' W' i' j' s l' hi' hj' hs' hl' off'
  exact (residue_matrix_product_at P C L K n i j l hi hj hl).eqTrans
    ((congrAp2 remF total (.eqRefl (modulus P))).eqTrans (rem_zero_left hq))

/-- On the fixed edge, the summand of the original packed product
splits into a Schur-weight product and a monomial-block product. -/
theorem monic_edgewise_product_same_edge_summand_at (q D F S U V A B H E W i j s l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i ((H*E)*W)) (hj : Γ ⊢[PRAAx] lt j ((H*E)*W))
    (hs : Γ ⊢[PRAAx] lt s ((H*E)*W))
    (same₁ : Γ ⊢[PRAAx] edgeOf E W i ≐ edgeOf E W s)
    (same₂ : Γ ⊢[PRAAx] edgeOf E W s ≐ edgeOf E W j) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let L := edgewiseBlock P C U A H E W
    let K := edgewiseBlock P C V B H E W
    let e := edgeOf E W i
    let u := cell (entry U e) (weightOf E W i) (weightOf E W s)
    let v := cell (entry V e) (weightOf E W s) (weightOf E W j)
    let a := cell A (rem i W) (rem s W)
    let b := cell B (rem s W) (rem j W)
    let mul := productVector (modulus P) (productTable P C) (width P)
    Γ ⊢[PRAAx] inst2 dotBody s (dotData P C L K i j l) ≐ entry (mul (mul u v) (mul a b)) l := by
  intro C P L K e u v a b mul
  have left : Γ ⊢[PRAAx] cell L i s ≐ mul u a :=
    edgewise_block_same_edge_at P C U A H E W i s hi hs same₁
  have right : Γ ⊢[PRAAx] cell K s j ≐ mul v b := by
    refine (edgewise_block_same_edge_at P C V B H E W s j hs hj same₂).eqTrans ?_
    have read : Γ ⊢[PRAAx] cell (entry V (edgeOf E W s)) (weightOf E W s) (weightOf E W j) ≐ v :=
      entry_congr (entry_congr (entry_congr (.eqRefl V) same₁.eqSymm) (.eqRefl _)) (.eqRefl _)
    unfold mul
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl _, .eqRefl _, .eqRefl _, read, .eqRefl b]
  have args : Γ ⊢[PRAAx] mul (cell L i s) (cell K s j) ≐ mul (mul u a) (mul v b) := by
    unfold mul
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl _, .eqRefl _, .eqRefl _, left, right]
  have mulCongr {x y x' y' : PTm k} (h₁ : Γ ⊢[PRAAx] x ≐ x') (h₂ : Γ ⊢[PRAAx] y ≐ y') :
      Γ ⊢[PRAAx] mul x y ≐ mul x' y' := by
    unfold mul
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl _, .eqRefl _, .eqRefl _, h₁, h₂]
  have assoc (x y z : PTm k) : Γ ⊢[PRAAx] mul (mul x y) z ≐ mul x (mul y z) :=
    monic_raw_residue_tensor_assoc q D F S x y z hq hD hF
  have comm : Γ ⊢[PRAAx] mul a v ≐ mul v a :=
    monic_raw_product_vector_comm q D F S a v (le_trans le_one_two hq) hD
  have ordered := (assoc u a (mul v b)).eqTrans
    ((mulCongr (.eqRefl u) ((assoc a v b).eqSymm.eqTrans
      ((mulCongr comm (.eqRefl b)).eqTrans (assoc v a b)))).eqTrans (assoc u v (mul a b)).eqSymm)
  exact (dot_body_at P C L K i j s l).eqTrans (entry_congr (args.eqTrans ordered) (.eqRefl l))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthEdgewiseBlock
