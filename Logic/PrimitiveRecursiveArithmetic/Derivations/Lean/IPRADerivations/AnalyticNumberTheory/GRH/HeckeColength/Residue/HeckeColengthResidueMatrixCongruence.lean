import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixProduct
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicResidueRepack

/-! Matrix multiplication is independent of representatives in the packet residue basis. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMatrixCongruence

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryCoefficientSum (dotBody dotData subst_dotData dot_body_at)
open HeckeColengthMonicResidueRepack (product_vector_congr_residues)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct residueMatrixProductDims residue_matrix_product_dims_at)
open TerminalJetResidueProducts (equalResidues subst_equalResidues)

set_option autoImplicit false
set_option maxHeartbeats 560000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def equalResidueRow (q d n A B i : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift n) ⟶ equalResidues (Syn.shift q) (Syn.shift d)
    (cell (Syn.shift A) (Syn.shift i) (var 0)) (cell (Syn.shift B) (Syn.shift i) (var 0)))
ipra_subst equalResidueRow [subst_equalResidues, subst_cell, Syn.subst_shift, Syn.shift_subst]

/-- The original matrix coordinates have the same residue representatives
for every live row and column. -/
def equalResidueMatricesDims (q d rows cols A B : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift rows) ⟶ equalResidueRow (Syn.shift q) (Syn.shift d)
    (Syn.shift cols) (Syn.shift A) (Syn.shift B) (var 0))
ipra_subst equalResidueMatricesDims [subst_equalResidueRow, Syn.subst_shift, Syn.shift_subst]

/-- Read the residue comparison at an actual live matrix cell. -/
theorem equal_residue_matrix_dims_at (q d rows cols A B i j : PTm k)
    (eq : Γ ⊢[PRAAx] equalResidueMatricesDims q d rows cols A B)
    (hi : Γ ⊢[PRAAx] lt i rows) (hj : Γ ⊢[PRAAx] lt j cols) :
    Γ ⊢[PRAAx] equalResidues q d (cell A i j) (cell B i j) := by
  have row : Γ ⊢[PRAAx] lt i rows ⟶ equalResidueRow q d cols A B i := by
    ipra_simpa_inst [equalResidueMatricesDims, Fm.subst_imp, subst_lt, subst_equalResidueRow] using Prf.allE i eq
  have atCol : Γ ⊢[PRAAx] lt j cols ⟶ equalResidues q d (cell A i j) (cell B i j) := by
    ipra_simpa_inst [equalResidueRow, Fm.subst_imp, subst_lt, subst_equalResidues, subst_cell] using Prf.allE j (row.impE hi)
  exact atCol.impE hj

/-- Compare the residues of two square packed matrices. -/
def equalResidueMatrices (q d n A B : PTm k) : Fm PTm k := equalResidueMatricesDims q d n n A B
ipra_subst equalResidueMatrices [subst_equalResidueMatricesDims]

/-- Read the residue comparison at an actual live matrix cell. -/
theorem equal_residue_matrix_at (q d n A B i j : PTm k)
    (eq : Γ ⊢[PRAAx] equalResidueMatrices q d n A B)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] equalResidues q d (cell A i j) (cell B i j) :=
  equal_residue_matrix_dims_at q d n n A B i j eq hi hj

/-- Replacing the input residue representatives does not alter any live
coordinate of the packed matrix product. -/
theorem residue_matrix_product_dims_congr_at (P C A B A₀ B₀ rows n cols i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hi : Γ ⊢[PRAAx] lt i rows)
    (hj : Γ ⊢[PRAAx] lt j cols) (hl : Γ ⊢[PRAAx] lt l (width P))
    (ha : Γ ⊢[PRAAx] equalResidueMatricesDims (modulus P) (width P) rows n A A₀)
    (hb : Γ ⊢[PRAAx] equalResidueMatricesDims (modulus P) (width P) n cols B B₀) :
    Γ ⊢[PRAAx] entry (cell (residueMatrixProductDims P C A B rows n cols) i j) l ≐
      entry (cell (residueMatrixProductDims P C A₀ B₀ rows n cols) i j) l := by
  refine (residue_matrix_product_dims_at P C A B rows n cols i j l hi hj hl).eqTrans (Prf.eqTrans ?_
    (residue_matrix_product_dims_at P C A₀ B₀ rows n cols i j l hi hj hl).eqSymm)
  refine rem_sum_congr dotBody dotBody (dotData P C A B i j l) (dotData P C A₀ B₀ i j l) n
    (Common.pos_of_one_le hq) (.allI (.impI ?_))
  let P' := Syn.shift P
  let C' := Syn.shift C
  let q' := modulus P'
  let d' := width P'
  let T' := productTable P' C'
  let A' := Syn.shift A
  let B' := Syn.shift B
  let A₀' := Syn.shift A₀
  let B₀' := Syn.shift B₀
  let i' := Syn.shift i
  let j' := Syn.shift j
  let l' := Syn.shift l
  let rows' := Syn.shift rows
  let n' := Syn.shift n
  let cols' := Syn.shift cols
  let s : PTm (k+1) := var 0
  let Δ := lt s n' :: Γ.map Fm.shift
  have hq' : Δ ⊢[PRAAx] le one q' := by
    simpa only [Δ, q', P', Syn.shift, modulus, subst_fstT, subst_sndT] using (Order.shift_one_le hq).wk
  have atA : Δ ⊢[PRAAx] equalResidueMatricesDims q' d' rows' n' A' A₀' := by
    simpa only [Δ, P', q', d', rows', n', A', A₀', Fm.shift, Syn.shift, subst_equalResidueMatricesDims,
      modulus, width, subst_fstT, subst_sndT] using ha.shift.wk
  have atB : Δ ⊢[PRAAx] equalResidueMatricesDims q' d' n' cols' B' B₀' := by
    simpa only [Δ, P', q', d', n', cols', B', B₀', Fm.shift, Syn.shift, subst_equalResidueMatricesDims,
      modulus, width, subst_fstT, subst_sndT] using hb.shift.wk
  have u := equal_residue_matrix_dims_at q' d' rows' n' A' A₀' i' s atA (Order.shift_lt hi).wk Prf.hyp0
  have v := equal_residue_matrix_dims_at q' d' n' cols' B' B₀' s j' atB Prf.hyp0 (Order.shift_lt hj).wk
  have prod := product_vector_congr_residues q' T' d' (cell A' i' s) (cell B' s j')
    (cell A₀' i' s) (cell B₀' s j') hq' u v
  have term := (dot_body_at (Γ := Δ) P' C' A' B' i' j' s l').eqTrans
    ((entry_congr prod (.eqRefl l')).eqTrans (dot_body_at P' C' A₀' B₀' i' j' s l').eqSymm)
  simpa only [Δ, n', P', C', q', A', B', A₀', B₀', i', j', l', s, Syn.shift, subst_dotData, rem,
    modulus, subst_fstT, subst_sndT] using congrAp2 remF term (.eqRefl q')

theorem residue_matrix_product_congr_at (P C A B A₀ B₀ n i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hi : Γ ⊢[PRAAx] lt i n)
    (hj : Γ ⊢[PRAAx] lt j n) (hl : Γ ⊢[PRAAx] lt l (width P))
    (ha : Γ ⊢[PRAAx] equalResidueMatrices (modulus P) (width P) n A A₀)
    (hb : Γ ⊢[PRAAx] equalResidueMatrices (modulus P) (width P) n B B₀) :
    Γ ⊢[PRAAx] entry (cell (residueMatrixProduct P C A B n) i j) l ≐
      entry (cell (residueMatrixProduct P C A₀ B₀ n) i j) l :=
  residue_matrix_product_dims_congr_at P C A B A₀ B₀ n n n i j l hq hi hj hl ha hb

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMatrixCongruence
