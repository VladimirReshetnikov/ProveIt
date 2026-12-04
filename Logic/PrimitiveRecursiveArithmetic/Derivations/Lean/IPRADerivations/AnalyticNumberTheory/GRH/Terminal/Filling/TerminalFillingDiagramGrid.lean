import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingDiagramFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingGridReverse
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowSubspaceSupport

/-!
# The literal reverse action of the marked filling diagram

At each grid point, the indexed product of the original identity
minor and the increasing filling value is the corresponding compact
Cauchy–Binet summand. This gives the whole scalar matrix product.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingDiagramGrid

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalMatrixFiniteSums (scalarDot scalarData subst_scalarData scalar_body_at)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell right_map_row_at)
open GaussianRationalFiberVandermonde (row subst_row table table_row)
open GaussianRationalRowSpan (rowCombination subst_rowCombination)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalRowSubspaceSupport (generated_sequence_eq)
open GaussianRationalRowElimination (shape)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianTranslatedNonconstant (recode subst_recode recode_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingDiagramFactors (evaluatedDiagram subst_evaluatedDiagram diagram_shape
  marked_identity_product decoded_right_product)
open TerminalFillingDiagramRows
  (diagramRowValid subst_diagramRowValid row_labels_valid rowLabels subst_rowLabels
    increasingFillings subst_increasingFillings increasing_filling_at decodedFilling
    diagramHeights subst_diagramHeights diagramPolynomials subst_diagramPolynomials diagram_polynomial_at)
open TerminalFillingGridReverse (gridExpansion coefficient_reverse_of_grid)
open TerminalFillingPaddedCoefficients (fillingGrid subst_fillingGrid filling_grid_at)
open TerminalFillingPolynomialProduct (fillingValue subst_fillingValue)
open TerminalFillingPolynomialRows (coefficientTable commonHorizon subst_commonHorizon)
open TerminalFillingValueRows (valueRows value_rows_rank)
open TerminalFillingProductAction
  (fillingValid subst_fillingValid selectedLabelColumns subst_selectedLabelColumns
    retainedFillingCount subst_retainedFillingCount retained_count_of_shape
    compactActionBody compactActionData subst_compactActionData compactIdentityActionSum compact_summand_at
    evaluated_labels_identity_expansion identity_action_compact)
open TerminalWeylCoefficientSplit
  (splitting subst_splitting splitting_at identityFilling subst_identityFilling coefficientAgreement equalRow
    coefficient_split fillingCoordinates)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

def increasingPolynomials (D d : PTm n) : PTm n :=
  diagramPolynomials D (increasingFillings D d) d (retainedFillingCount D d)

ipra_subst increasingPolynomials [subst_diagramPolynomials,subst_increasingFillings,subst_retainedFillingCount]

def identityMatrix (D P d count : PTm n) : PTm n :=
  splitting P (increasingFillings D d) (diagramHeights D d) d count (retainedFillingCount D d)

ipra_subst identityMatrix [subst_splitting,subst_increasingFillings,subst_diagramHeights,subst_retainedFillingCount]

private theorem literal_identity_at (D P d count i u : PTm n)
    (hi : Γ ⊢[PRAAx] lt i count) (hu : Γ ⊢[PRAAx] lt u (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (identityMatrix D P d count) i u ≐
      identityFilling (entry P i) (decodedFilling D d u) (diagramHeights D d) d := by
  refine (splitting_at P (increasingFillings D d) (diagramHeights D d) d count
    (retainedFillingCount D d) i u hi hu).eqTrans ?_
  ipra_congr (identityFilling (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl _,increasing_filling_at D d u hu,.eqRefl _, .eqRefl _]

private theorem literal_value_at (D b d H u j : PTm n)
    (hu : Γ ⊢[PRAAx] lt u (retainedFillingCount D d)) (hj : Γ ⊢[PRAAx] lt j (succ H)) :
    Γ ⊢[PRAAx] cell (fillingGrid (increasingPolynomials D d) b d (retainedFillingCount D d) H) u j ≐
      fillingValue (selectedLabelColumns (rowLabels D (decodedFilling D d u) d) d) b d (gridPoint j) := by
  let F := increasingPolynomials D d
  let R := retainedFillingCount D d
  have poly := diagram_polynomial_at (Γ := Γ) D (increasingFillings D d) d R u hu
  have selected : Γ ⊢[PRAAx] entry F u ≐ selectedLabelColumns (rowLabels D (decodedFilling D d u) d) d := by
    refine poly.eqTrans ?_
    ipra_congr (selectedLabelColumns (rowLabels (var 0) (var 1) (var 2)) (var 2) : PTm 3)
      with [.eqRefl D,increasing_filling_at D d u hu,.eqRefl d]
  refine (filling_grid_at F b d R H u j hu hj).eqTrans ?_
  ipra_congr (fillingValue (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [selected,.eqRefl b,.eqRefl d,.eqRefl (gridPoint j)]

private theorem sum_term_at (D P b d count H i j u : PTm n)
    (hv : Γ ⊢[PRAAx] fillingValid D d) (hi : Γ ⊢[PRAAx] lt i count)
    (hj : Γ ⊢[PRAAx] lt j (succ H)) (hu : Γ ⊢[PRAAx] lt u (retainedFillingCount D d)) :
    let A := evaluatedDiagram D (entry P i) b d (gridPoint j)
    let S := identityMatrix D P d count
    let V := fillingGrid (increasingPolynomials D d) b d (retainedFillingCount D d) H
    Γ ⊢[PRAAx] inst2 compactActionBody u (compactActionData A d) ≐
      inst2 GaussianRationalMatrixFiniteSums.scalarBody u (scalarData S V i j) := by
  let A := evaluatedDiagram D (entry P i) b d (gridPoint j)
  let S := identityMatrix D P d count
  let V := fillingGrid (increasingPolynomials D d) b d (retainedFillingCount D d) H
  have left := (marked_identity_product D (entry P i) b d (gridPoint j) u hu).eqTrans
    (literal_identity_at D P d count i u hi hu).eqSymm
  have right := (decoded_right_product D (entry P i) b d (gridPoint j) u hv hu).eqTrans
    (literal_value_at D b d H u j hu hj).eqSymm
  exact (compact_summand_at A d u).eqTrans ((qmul_congr left right).eqTrans
    (scalar_body_at S V i j u).eqSymm)

private theorem compact_grid_dot (D P b d count H i j : PTm n)
    (hv : Γ ⊢[PRAAx] fillingValid D d) (hi : Γ ⊢[PRAAx] lt i count)
    (hj : Γ ⊢[PRAAx] lt j (succ H)) :
    let A := evaluatedDiagram D (entry P i) b d (gridPoint j)
    let S := identityMatrix D P d count
    let R := retainedFillingCount D d
    let V := fillingGrid (increasingPolynomials D d) b d R H
    Γ ⊢[PRAAx] compactIdentityActionSum A d ≐ scalarDot S V R i j := by
  let A := evaluatedDiagram D (entry P i) b d (gridPoint j)
  let R := retainedFillingCount D d
  unfold compactIdentityActionSum scalarDot
  refine (sum_index_congr compactActionBody
    (retained_count_of_shape A D d (diagram_shape D (entry P i) b d (gridPoint j))) (.eqRefl _)).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let sh (x : PTm n) := Syn.shift x
  let u : PTm (n+1) := var 0
  let Δ := lt u (sh R) :: Γ.map Fm.shift
  have hD : Δ ⊢[PRAAx] fillingValid (sh D) (sh d) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_fillingValid] using hv.shift.wk
  have hI : Δ ⊢[PRAAx] lt (sh i) (sh count) := (Order.shift_lt hi).wk
  have hJ : Δ ⊢[PRAAx] lt (sh j) (succ (sh H)) := by
    simpa only [Δ,sh,Syn.shift,ConciseIPRA.PTm.subst_succ] using (Order.shift_lt hj).wk
  have hU : Δ ⊢[PRAAx] lt u (retainedFillingCount (sh D) (sh d)) := by
    simpa only [Δ,R,sh,Syn.shift,subst_retainedFillingCount] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt u (sh R))
  have result := sum_term_at (Γ := Δ) (sh D) (sh P) (sh b) (sh d) (sh count) (sh H) (sh i) (sh j) u
    hD hI hJ hU
  simpa only [Δ,R,A,sh,u,Syn.shift,subst_entry,subst_gridPoint,subst_evaluatedDiagram,
    subst_retainedFillingCount,subst_compactActionData,subst_identityMatrix,subst_fillingGrid,
    subst_increasingPolynomials,subst_scalarData] using result

private theorem grid_cell (D P b d count H i j : PTm n)
    (hv : Γ ⊢[PRAAx] fillingValid D d) (hp : Γ ⊢[PRAAx] diagramRowValid D (entry P i) d)
    (hi : Γ ⊢[PRAAx] lt i count) (hj : Γ ⊢[PRAAx] lt j (succ H)) :
    let R := retainedFillingCount D d
    let V := fillingGrid (increasingPolynomials D d) b d R H
    let T := diagramPolynomials D P d count
    Γ ⊢[PRAAx] cell (rightMap (identityMatrix D P d count) V count R (succ H)) i j ≐
      cell (fillingGrid T b d count H) i j := by
  let P' := entry P i
  let z := gridPoint j
  let A := evaluatedDiagram D P' b d z
  let T := diagramPolynomials D P d count
  have data := row_labels_valid D P' d hv hp
  have poly := diagram_polynomial_at (Γ := Γ) D P d count i hi
  have value : Γ ⊢[PRAAx] fillingValue (entry T i) b d z ≐
      fillingValue (selectedLabelColumns (rowLabels D P' d) d) b d z := by
    ipra_congr (fillingValue (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [poly,.eqRefl b,.eqRefl d,.eqRefl z]
  have compact := (evaluated_labels_identity_expansion (rowLabels D P' d) b d z data).eqTrans
    (identity_action_compact A d)
  have row := (filling_grid_at T b d count H i j hi hj).eqTrans (value.eqTrans compact)
  exact (right_map_cell _ _ _ _ _ i j hi hj).eqTrans
    ((compact_grid_dot D P b d count H i j hv hi hj).eqSymm.eqTrans row.eqSymm)

/-- Every marked filling uses rows from the fixed diagram. -/
def markedRowsValid (D P d count : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift count) ⟶
    diagramRowValid (Syn.shift D) (entry (Syn.shift P) (var 0)) (Syn.shift d))

ipra_subst markedRowsValid [Syn.subst_shift,Syn.shift_subst,subst_diagramRowValid,subst_entry]

theorem marked_rows_at (D P d count i : PTm n) (h : Γ ⊢[PRAAx] markedRowsValid D P d count)
    (hi : Γ ⊢[PRAAx] lt i count) : Γ ⊢[PRAAx] diagramRowValid D (entry P i) d := by
  refine .impE ?_ hi
  simpa only [markedRowsValid,Fm.subst_imp,subst_lt,subst_diagramRowValid,subst_entry,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE i

/-- Cauchy–Binet gives the reverse matrix identity on the literal common interpolation grid. -/
theorem diagram_grid_expansion (D P b d count : PTm n)
    (hv : Γ ⊢[PRAAx] fillingValid D d) (hp : Γ ⊢[PRAAx] markedRowsValid D P d count) :
    Γ ⊢[PRAAx] gridExpansion (identityMatrix D P d count) (increasingPolynomials D d)
      (diagramPolynomials D P d count) b d (retainedFillingCount D d) count := by
  let H := commonHorizon (increasingPolynomials D d) (diagramPolynomials D P d count)
    b d (retainedFillingCount D d) count
  unfold gridExpansion coefficientAgreement equalRow
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let i : PTm (n+1+1) := var (Fin.succ 0)
  let j : PTm (n+1+1) := var 0
  let Δ := lt j (sh (succ H)) :: (lt (var 0) (Syn.shift count) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (sh count) :=
    (Order.shift_lt (Prf.hyp0 : (lt (var 0) (Syn.shift count) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (Syn.shift count))).wk
  have hj : Δ ⊢[PRAAx] lt j (succ (sh H)) := by
    simpa only [Δ,sh,Syn.shift,ConciseIPRA.PTm.subst_succ] using (Prf.hyp0 : Δ ⊢[PRAAx] lt j (sh (succ H)))
  have hD : Δ ⊢[PRAAx] fillingValid (sh D) (sh d) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_fillingValid] using hv.shift.wk.shift.wk
  have hP : Δ ⊢[PRAAx] markedRowsValid (sh D) (sh P) (sh d) (sh count) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_markedRowsValid] using hp.shift.wk.shift.wk
  have eq := grid_cell (Γ := Δ) (sh D) (sh P) (sh b) (sh d) (sh count) (sh H) i j hD
    (marked_rows_at (sh D) (sh P) (sh d) (sh count) i hP hi) hi hj
  simpa only [Δ,sh,i,j,H,Syn.shift,Syn.subst_var,subst_cell,subst_recode,subst_rightMap,
    subst_identityMatrix,subst_fillingGrid,subst_increasingPolynomials,subst_diagramPolynomials,
    subst_commonHorizon,subst_retainedFillingCount,ConciseIPRA.PTm.subst_succ,subst_lt] using recode_congr eq

theorem diagram_grid_expansion_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    ((fillingValid (var 0) (var 3) ⋏ markedRowsValid (var 0) (var 1) (var 3) (var 4)) ⟶
      gridExpansion (identityMatrix (var 0) (var 1) (var 3) (var 4))
        (increasingPolynomials (var 0) (var 3))
        (diagramPolynomials (var 0) (var 1) (var 3) (var 4))
        (var 2) (var 3) (retainedFillingCount (var 0) (var 3)) (var 4)) :=
  closeUniv 5 (.impI (diagram_grid_expansion _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂))

/-- The full generated value table is literally the marked filling grid, with its original rows
and the same ordered grid points. -/
theorem diagram_value_grid_eq (D P b d count H : PTm n)
    (hv : Γ ⊢[PRAAx] fillingValid D d) (hp : Γ ⊢[PRAAx] markedRowsValid D P d count) :
    let R := retainedFillingCount D d
    Γ ⊢[PRAAx] valueRows (identityMatrix D P d count)
      (fillingGrid (increasingPolynomials D d) b d R H) count R (succ H) ≐
      fillingGrid (diagramPolynomials D P d count) b d count H := by
  intro R
  let A := identityMatrix D P d count
  let V := fillingGrid (increasingPolynomials D d) b d R H
  let G := diagramPolynomials D P d count
  change Γ ⊢[PRAAx] rightMap A V count R (succ H) ≐ fillingGrid G b d count H
  unfold rightMap fillingGrid table
  refine generated_sequence_eq _ _ count _ _ (.allI (.impI ?_))
  let i : PTm (n+1) := var 0
  let sh (t : PTm n) := Syn.shift t
  let Δ := lt i (sh count) :: Γ.map Fm.shift
  let D' := sh D
  let P' := sh P
  let b' := sh b
  let d' := sh d
  let c' := sh count
  let H' := sh H
  let R' := retainedFillingCount D' d'
  let A' := identityMatrix D' P' d' c'
  let V' := fillingGrid (increasingPolynomials D' d') b' d' R' H'
  let G' := diagramPolynomials D' P' d' c'
  let raw := fillingGrid G' b' d' c' H'
  let mapped := rightMap A' V' c' R' (succ H')
  have live : Δ ⊢[PRAAx] lt i c' := Prf.hyp0
  have left := right_map_row_at (Γ := Δ) A' V' c' R' (succ H') i live
  have right : Δ ⊢[PRAAx] entry raw i ≐ _ := table_row _ _ _ _ i live
  have full : Δ ⊢[PRAAx] entry mapped i ≐ entry raw i := by
    refine left.eqTrans (Prf.eqTrans ?_ right.eqSymm)
    unfold rowCombination row
    refine generated_sequence_eq _ _ (succ H') _ _ (.allI (.impI ?_))
    let sh' (t : PTm (n+1)) := Syn.shift t
    let j : PTm (n+1+1) := var 0
    let Ε := lt j (sh' (succ H')) :: Δ.map Fm.shift
    have hV : Ε ⊢[PRAAx] fillingValid (sh' D') (sh' d') := by
      simpa only [Ε, Δ, D', d', sh, sh', Fm.shift, Syn.shift, subst_fillingValid] using hv.shift.wk.shift.wk
    have hP : Ε ⊢[PRAAx] markedRowsValid (sh' D') (sh' P') (sh' d') (sh' c') := by
      simpa only [Ε, Δ, D', P', d', c', sh, sh', Fm.shift, Syn.shift, subst_markedRowsValid] using hp.shift.wk.shift.wk
    have hi : Ε ⊢[PRAAx] lt (sh' i) (sh' c') := (Order.shift_lt live).wk
    have hj : Ε ⊢[PRAAx] lt j (succ (sh' H')) := by
      simpa only [Ε, sh', Syn.shift, ConciseIPRA.PTm.subst_succ] using
        (Prf.hyp0 : Ε ⊢[PRAAx] lt j (sh' (succ H')))
    have core := grid_cell (Γ := Ε) (sh' D') (sh' P') (sh' b') (sh' d') (sh' c') (sh' H')
      (sh' i) j hV (marked_rows_at _ _ _ _ _ hP hi) hi hj
    have read : Ε ⊢[PRAAx] cell (sh' mapped) (sh' i) j ≐ cell (sh' raw) (sh' i) j := by
      simpa only [mapped, raw, V', A', G', R', sh', Syn.shift, subst_rightMap, subst_fillingGrid, subst_identityMatrix,
        subst_increasingPolynomials, subst_retainedFillingCount, subst_diagramPolynomials, ConciseIPRA.PTm.subst_succ] using core
    have l := entry_congr (Γ := Ε) left.shift.wk (.eqRefl j)
    have q := entry_congr (Γ := Ε) right.shift.wk (.eqRefl j)
    simp only [cell, sh', Syn.shift] at read
    simp only [subst_entry] at l q
    simpa only [Ε, sh', j, rowCombination, row, Syn.shift, subst_entry] using l.eqSymm.eqTrans (read.eqTrans q)
  show Δ ⊢[PRAAx] entry (sh (rightMap A V count R (succ H))) i ≐ entry (sh (fillingGrid G b d count H)) i
  simpa only [Δ, mapped, raw, sh, Syn.shift, A', V', G', D', P', b', d', c', H', R', A, V, G, R,
    subst_rightMap, subst_fillingGrid, subst_identityMatrix, subst_increasingPolynomials, subst_retainedFillingCount,
    subst_diagramPolynomials, ConciseIPRA.PTm.subst_succ] using full

private def markedHorizon (D P b d count : PTm n) : PTm n :=
  commonHorizon (increasingPolynomials D d) (diagramPolynomials D P d count)
    b d (retainedFillingCount D d) count

private def markedCoefficients (D P b d count : PTm n) : PTm n :=
  coefficientTable (diagramPolynomials D P d count) b d count (markedHorizon D P b d count)

def markedFullRank (D P b d count : PTm n) : Fm PTm n :=
  let L := succ (markedHorizon D P b d count)
  rank (transpose (markedCoefficients D P b d count) count L) L count ≐ count

/-- Transport the rank of the original marked value matrix to the computed filling coordinates. -/
def valueRankIdentity (D P b d count X k : PTm n) : Fm PTm n :=
  let R := retainedFillingCount D d
  let H := markedHorizon D P b d count
  let M := coefficientTable (increasingPolynomials D d) b d R H
  let C := fillingCoordinates M (markedCoefficients D P b d count) R count (succ H)
  rank (valueRows C X R count k) R k ≐ rank X count k

/-- The actual marked rows give the value-rank identity once their coefficient matrix has full rank. -/
theorem diagram_value_rows_rank (D P b d count X k : PTm n)
    (hv : Γ ⊢[PRAAx] fillingValid D d) (hp : Γ ⊢[PRAAx] markedRowsValid D P d count)
    (hr : Γ ⊢[PRAAx] markedFullRank D P b d count) (hx : Γ ⊢[PRAAx] shape X count k) :
    Γ ⊢[PRAAx] valueRankIdentity D P b d count X k := by
  let S := identityMatrix D P d count
  let F := increasingPolynomials D d
  let B := diagramPolynomials D P d count
  let R := retainedFillingCount D d
  have grid := diagram_grid_expansion D P b d count hv hp
  have coefficients := coefficient_reverse_of_grid S F B b d R count grid
  exact value_rows_rank _ S X R count k hx (coefficient_split S _ _ R count _ hr coefficients)

/-- The computed grid and coefficient actions preserve the marked value rank in object iPRA. -/
theorem diagram_value_rows_rank_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    ((fillingValid (var 0) (var 3) ⋏ markedRowsValid (var 0) (var 1) (var 3) (var 4)) ⟶
      markedFullRank (var 0) (var 1) (var 2) (var 3) (var 4) ⟶ shape (var 5) (var 4) (var 6) ⟶
      valueRankIdentity (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)) :=
  closeUniv 7 (.impI (.impI (.impI (diagram_value_rows_rank _ _ _ _ _ _ _
    Prf.hyp1.wk.andE₁ Prf.hyp1.wk.andE₂ Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingDiagramGrid
