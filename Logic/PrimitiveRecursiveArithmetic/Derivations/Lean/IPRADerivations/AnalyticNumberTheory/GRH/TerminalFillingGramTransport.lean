import IPRADerivations.AnalyticNumberTheory.GRH.TerminalFillingValueRows
import IPRADerivations.AnalyticNumberTheory.GRH.TerminalRowWeightedGram
import IPRADerivations.AnalyticNumberTheory.GRH.TerminalRowSubspaceSupport
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugationFiniteOperations

/-!
# Pull the filling Gram matrix back to the marked coordinates

Compute the weighted Gram matrix on the original filling rows. Its
pullback along the marked input coordinates equals the actual Gram
matrix of the resulting value rows at each cell.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingGramTransport

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell right_map_row_at)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapComposition (right_map_assoc_at)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianScalarColumnSelection (cell_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianReciprocalHorner (qmul_associative)
open LeanProofs.IPRA.Analysis.GaussianRationalPowerAlgebra (qmul_commutative)
open LeanProofs.IPRA.Analysis.GaussianRationalConjugation (point point_congr point_mul subst_point)
open LeanProofs.IPRA.Analysis.GaussianRationalConjugationFiniteOperations (pointBody point_body_at point_sum)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (multiplyBody multiply_body_at sum_multiply)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums
  (scalarDot scalarBody scalarData subst_scalarData scalar_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalRowSpan (rowCombination subst_rowCombination)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalRowSubspaceSupport (sameColumnPrefix subst_sameColumnPrefix same_column_prefix_at generated_sequence_eq)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet scalarCellsEqual scalar_det_congr subst_scalarDet)
open LeanProofs.IPRA.Analysis.GaussianRationalValueEquality (value_equal_of_code)
open TerminalRowWeightedGram (weightedAdjoint subst_weightedAdjoint weighted_adjoint_at weightedGram subst_weightedGram)
open TerminalFillingValueRows (valueRows subst_valueRows)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "gsum" => LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum

private def adjointBody : PTm 3 := point (cell (var 2) (var 1) (var 0))

/-- The actual Gaussian conjugate transpose of the coded coordinate table. -/
def adjoint (X N k : PTm n) : PTm n := table adjointBody k N X

ipra_subst adjoint [subst_table]

private theorem adjoint_at (X N k i j : PTm n) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (adjoint X N k) i j ≐ point (cell X j i) := by
  simpa only [adjoint, adjointBody, subst_point, subst_cell, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
    table_lookup adjointBody k N X i j hi hj

private theorem adjoint_dot (w : PTm 2) (F X b N k x i r : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] scalarDot (adjoint X N k) (weightedAdjoint w F b N x) N i r ≐
      qmul (naturalPoint (inst2 w r x)) (point (scalarDot F X N r i)) := by
  let a := naturalPoint (inst2 w r x)
  let data := scalarData F X r i
  have distributed : Γ ⊢[PRAAx] scalarDot (adjoint X N k) (weightedAdjoint w F b N x) N i r ≐
      gsum (multiplyBody (pointBody scalarBody)) N (pairT a data) := by
    refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let F' := Syn.shift F
    let X' := Syn.shift X
    let b' := Syn.shift b
    let N' := Syn.shift N
    let k' := Syn.shift k
    let x' := Syn.shift x
    let i' := Syn.shift i
    let r' := Syn.shift r
    let a' := naturalPoint (inst2 w r' x')
    let z := cell X' (var 0) i'
    let y := cell F' r' (var 0)
    have lhs := scalar_body_at (Γ := Δ) (adjoint X' N' k') (weightedAdjoint w F' b' N' x') i' r' (var 0)
    have first := adjoint_at X' N' k' i' (var 0) (Order.shift_lt hi).wk (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) N')
    have second := weighted_adjoint_at (Γ := Δ) w F' b' N' x' Prf.hyp0 (Order.shift_lt hr).wk
    have move : Δ ⊢[PRAAx] qmul (point z) (qmul a' (point y)) ≐ qmul a' (point (qmul y z)) :=
      (qmul_commutative _ _).eqTrans ((qmul_associative _ _ _).eqTrans
        (qmul_congr (.eqRefl _) (point_mul _ _).eqSymm))
    have base := scalar_body_at (Γ := Δ) F' X' r' i' (var 0)
    have rhs := multiply_body_at (Γ := Δ) (pointBody scalarBody) a' (var 0) (scalarData F' X' r' i')
    rw [point_body_at] at rhs
    simpa only [Δ, a, data, a', F', X', b', N', k', x', i', r', Syn.shift, subst_naturalPoint,
      subst_inst2, subst_scalarData, subst_pairT, subst_adjoint, subst_weightedAdjoint] using
      lhs.eqTrans ((qmul_congr first second).eqTrans
        (move.eqTrans ((qmul_congr (.eqRefl _) (point_congr base.eqSymm)).eqTrans rhs.eqSymm)))
  exact distributed.eqTrans ((sum_multiply _ a N data).eqTrans
    (qmul_congr (.eqRefl _) (point_sum scalarBody N data).eqSymm))

private theorem adjoint_product_at (w : PTm 2) (F X b N k x i r : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] cell (weightedAdjoint w (valueRows F X b N k) b k x) i r ≐
      cell (rightMap (adjoint X N k) (weightedAdjoint w F b N x) k N b) i r := by
  have a := weighted_adjoint_at w (valueRows F X b N k) b k x hi hr
  have bDot := right_map_cell F X b N k r i hr hi
  have c := right_map_cell (adjoint X N k) (weightedAdjoint w F b N x) k N b i r hi hr
  exact a.eqTrans ((qmul_congr (.eqRefl _) (point_congr bDot)).eqTrans
    (c.eqTrans (adjoint_dot w F X b N k x i r hi hr)).eqSymm)

private theorem map_left_congr_at (A B T M N K i j : PTm n)
    (h : Γ ⊢[PRAAx] sameColumnPrefix A B M N) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] cell (rightMap A T M N K) i j ≐ cell (rightMap B T M N K) i j := by
  refine (right_map_cell A T M N K i j hi hj).eqTrans
    ((?_ : Γ ⊢[PRAAx] scalarDot A T N i j ≐ scalarDot B T N i j).eqTrans
      (right_map_cell B T M N K i j hi hj).eqSymm)
  refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] sameColumnPrefix (Syn.shift A) (Syn.shift B) (Syn.shift M) (Syn.shift N) := by
    simpa only [Δ, Fm.shift, Syn.shift, subst_sameColumnPrefix] using h.shift.wk
  have e := same_column_prefix_at hs (Order.shift_lt hi).wk Prf.hyp0
  simpa only [Δ, Syn.shift, subst_scalarData] using
    (scalar_body_at (Γ := Δ) (Syn.shift A) (Syn.shift T) (Syn.shift i) (Syn.shift j) (var 0)).eqTrans
      ((qmul_congr e (.eqRefl _)).eqTrans (scalar_body_at (Syn.shift B) (Syn.shift T) (Syn.shift i) (Syn.shift j) (var 0)).eqSymm)

private theorem weighted_adjoint_composition (w : PTm 2) (F X b N k x : PTm n) :
    Γ ⊢[PRAAx] sameColumnPrefix (weightedAdjoint w (valueRows F X b N k) b k x)
      (rightMap (adjoint X N k) (weightedAdjoint w F b N x) k N b) k b := by
  refine .allI (.impI (.allI (.impI ?_)))
  let k' := Syn.shift (Syn.shift k)
  let b' := Syn.shift (Syn.shift b)
  let Δ := lt (var 0) b' :: List.map Fm.shift (lt (var 0) (Syn.shift k) :: Γ.map Fm.shift)
  have hi : Δ ⊢[PRAAx] lt (var 1) k' :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift k) Prf.hyp0).wk
  have hr : Δ ⊢[PRAAx] lt (var 0) b' := Prf.hyp0
  have e := adjoint_product_at (Γ := Δ) w (Syn.shift (Syn.shift F)) (Syn.shift (Syn.shift X))
    b' (Syn.shift (Syn.shift N)) k' (Syn.shift (Syn.shift x)) (var 1) (var 0) hi hr
  simpa only [Δ, b', k', Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one, subst_valueRows,
    subst_adjoint, subst_weightedAdjoint, subst_rightMap] using e

private theorem compose_prefix (A B C M N K L : PTm n) :
    Γ ⊢[PRAAx] sameColumnPrefix (rightMap (rightMap A B M N K) C M K L)
      (rightMap A (rightMap B C N K L) M N L) M L := by
  refine .allI (.impI (.allI (.impI ?_)))
  let M' := Syn.shift (Syn.shift M)
  let L' := Syn.shift (Syn.shift L)
  let Δ := lt (var 0) L' :: List.map Fm.shift (lt (var 0) (Syn.shift M) :: Γ.map Fm.shift)
  have hi : Δ ⊢[PRAAx] lt (var 1) M' :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift M) Prf.hyp0).wk
  have hj : Δ ⊢[PRAAx] lt (var 0) L' := Prf.hyp0
  simpa only [Δ, M', L', Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one, subst_rightMap] using
    (right_map_assoc_at (Γ := Δ) (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift B))
      (Syn.shift (Syn.shift C)) M' (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift K)) L'
      (var 1) (var 0) hi hj)

/-- Pull back the Gram of the filling map along the original marked coordinate table. -/
def coordinateGram (w : PTm 2) (F X b N k x : PTm n) : PTm n :=
  rightMap (rightMap (adjoint X N k) (weightedGram w F b N x) k N N) X k N k

ipra_subst coordinateGram [subst_rightMap, subst_adjoint, subst_weightedGram]

/-- The actual value-row Gram cells agree with the pullback of the Gram of the filling matrix. -/
theorem value_gram_at (w : PTm 2) (F X b N k x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (weightedGram w (valueRows F X b N k) b k x) i j ≐
      cell (coordinateGram w F X b N k x) i j := by
  let Y := valueRows F X b N k
  let U := weightedAdjoint w F b N x
  let V := adjoint X N k
  let W := rightMap V U k N b
  have lhs := map_left_congr_at (weightedAdjoint w Y b k x) W Y k b k i j
    (weighted_adjoint_composition w F X b N k x) hi hj
  have reorder := right_map_assoc_at W F X k b N k i j hi hj
  have tail := map_left_congr_at (rightMap W F k b N) (rightMap V (weightedGram w F b N x) k N N) X k N k i j
    (compose_prefix V U F k N b N) hi hj
  exact lhs.eqTrans (reorder.eqSymm.eqTrans tail)

/-- The pullback and the original value-row Gram determinant are the same literal Gaussian value. -/
theorem value_gram_det (w : PTm 2) (F X b N k x : PTm n) :
    Γ ⊢[PRAAx] scalarDet (weightedGram w (valueRows F X b N k) b k x) k ≐
      scalarDet (coordinateGram w F X b N k x) k := by
  refine scalar_det_congr _ _ k (.allI (.impI (.allI (.impI ?_))))
  let k' := Syn.shift (Syn.shift k)
  let Δ := lt (var 0) k' :: List.map Fm.shift (lt (var 0) (Syn.shift k) :: Γ.map Fm.shift)
  have hi : Δ ⊢[PRAAx] lt (var 1) k' :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift k) Prf.hyp0).wk
  have hj : Δ ⊢[PRAAx] lt (var 0) k' := Prf.hyp0
  have e := value_gram_at (Γ := Δ) w (Syn.shift (Syn.shift F)) (Syn.shift (Syn.shift X))
    (Syn.shift (Syn.shift b)) (Syn.shift (Syn.shift N)) k' (Syn.shift (Syn.shift x))
    (var 1) (var 0) hi hj
  simpa only [Δ, k', Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one, subst_valueRows, subst_weightedGram,
    subst_coordinateGram] using value_equal_of_code e

private theorem composed_row_eq (A B C M N K L i : PTm n) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] rowCombination C K L (entry (rightMap A B M N K) i) ≐
      rowCombination (rightMap B C N K L) N L (entry A i) := by
  unfold rowCombination
  refine generated_sequence_eq _ _ L _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift
  let A' := Syn.shift A
  let B' := Syn.shift B
  let C' := Syn.shift C
  let M' := Syn.shift M
  let N' := Syn.shift N
  let K' := Syn.shift K
  let L' := Syn.shift L
  let i' := Syn.shift i
  let H := rightMap A' B' M' N' K'
  let J := rightMap B' C' N' K' L'
  have ht : Δ ⊢[PRAAx] lt i' M' := (Order.shift_lt hi).wk
  have e := right_map_assoc_at (Γ := Δ) A' B' C' M' N' K' L' i' (var 0) ht Prf.hyp0
  have lhs := entry_congr (right_map_row_at H C' M' K' L' i' ht) (.eqRefl (var 0))
  have rhs := entry_congr (right_map_row_at A' J M' N' L' i' ht) (.eqRefl (var 0))
  change Δ ⊢[PRAAx] entry (Syn.shift (rowCombination C K L (entry (rightMap A B M N K) i))) (var 0) ≐
    entry (Syn.shift (rowCombination (rightMap B C N K L) N L (entry A i))) (var 0)
  simpa only [Δ, A', B', C', M', N', K', L', i', H, J, Syn.shift, subst_entry, subst_rightMap, subst_rowCombination] using
    lhs.eqSymm.eqTrans (e.eqTrans rhs)

/-- The two literal compositions have the same generated table code. -/
theorem right_map_compose (A B C M N K L : PTm n) :
    Γ ⊢[PRAAx] rightMap (rightMap A B M N K) C M K L ≐ rightMap A (rightMap B C N K L) M N L := by
  unfold rightMap
  refine generated_sequence_eq _ _ M _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
  let A' := Syn.shift A
  let B' := Syn.shift B
  let C' := Syn.shift C
  let M' := Syn.shift M
  let N' := Syn.shift N
  let K' := Syn.shift K
  let L' := Syn.shift L
  let H := rightMap A' B' M' N' K'
  let J := rightMap B' C' N' K' L'
  have hi : Δ ⊢[PRAAx] lt (var 0) M' := Prf.hyp0
  have e := composed_row_eq (Γ := Δ) A' B' C' M' N' K' L' (var 0) hi
  have lhs := right_map_row_at H C' M' K' L' (var 0) hi
  have rhs := right_map_row_at A' J M' N' L' (var 0) hi
  change Δ ⊢[PRAAx] entry (Syn.shift (rightMap (rightMap A B M N K) C M K L)) (var 0) ≐
    entry (Syn.shift (rightMap A (rightMap B C N K L) M N L)) (var 0)
  simpa only [Δ, A', B', C', M', N', K', L', H, J, Syn.shift, subst_rightMap] using
    lhs.eqTrans (e.eqTrans rhs.eqSymm)

/-- Restricting the actual value rows gives the Gram determinant of the corresponding marked coordinates. -/
theorem restricted_value_gram_det (w : PTm 2) (F X T b N V k x : PTm n) :
    Γ ⊢[PRAAx] scalarDet (weightedGram w (rightMap (valueRows F X b N V) T b V k) b k x) k ≐
      scalarDet (coordinateGram w F (rightMap X T N V k) b N k x) k := by
  let X₀ := rightMap X T N V k
  have same : Γ ⊢[PRAAx] rightMap (valueRows F X b N V) T b V k ≐ valueRows F X₀ b N k :=
    right_map_compose F X T b N V k
  have h : Γ ⊢[PRAAx] scalarDet (weightedGram w (rightMap (valueRows F X b N V) T b V k) b k x) k ≐
      scalarDet (weightedGram w (valueRows F X₀ b N k) b k x) k := by
    ipra_congr (scalarDet (weightedGram w (var 0) (var 1) (var 2) (var 3)) (var 2) : PTm 4)
      with [same, .eqRefl b, .eqRefl k, .eqRefl x] using [subst_scalarDet, subst_weightedGram]
  exact h.eqTrans (value_gram_det w F X₀ b N k x)

theorem restricted_value_gram_det_closed (w : PTm 2) : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (scalarDet (weightedGram w
      (rightMap (valueRows (var 0) (var 1) (var 3) (var 4) (var 5)) (var 2) (var 3) (var 5) (var 6))
      (var 3) (var 6) (var 7)) (var 6) ≐
      scalarDet (coordinateGram w (var 0) (rightMap (var 1) (var 2) (var 4) (var 5) (var 6))
        (var 3) (var 4) (var 6) (var 7)) (var 6)) :=
  closeUniv 8 (restricted_value_gram_det w _ _ _ _ _ _ _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingGramTransport
