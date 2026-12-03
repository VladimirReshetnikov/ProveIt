import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightInverseRank

/-!
# Composition of the actual rectangular right maps

A column of the middle product is the pullback of the original
column vector. Applying the checked dot law to this vector gives
the original finite matrix-product cells in either order.
-/

namespace LeanProofs.IPRA.Analysis.GaussianRationalRightMapComposition

open_ipra
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell right_map_dot pullback subst_pullback pullback_at)
open GaussianRationalRightInverseRank (identityCells identity_dot)
open GaussianRationalRowElimination (rowDot dotBody dotData subst_dotData dot_body_at nullRows subst_nullRows null_at)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalar_body_at subst_scalarData)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalFubini (zero_body_sum)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarColumnSelection (cell_congr)
open GaussianTranslatedNonconstant (recode recode_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode entry)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def columnBody : PTm 2 := cell (fstT (var 1)) (var 0) (sndT (var 1))

/-- The actual column vector, of length `K`, of the input table. -/
def columnVector (A K j : PTm n) : PTm n := sequence columnBody K (pairT A j)

ipra_subst columnVector [subst_sequence, subst_pairT]

theorem column_vector_at (A K i j : PTm n) (hi : Γ ⊢[PRAAx] lt i K) :
    Γ ⊢[PRAAx] entry (columnVector A K j) i ≐ cell A i j := by
  refine (sequence_decode columnBody hi).eqTrans ?_
  simp only [columnBody, inst2, subst_cell, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact cell_congr (fst_pair _ _) (.eqRefl _) (snd_pair _ _)

/-- Finite scalar multiplication against a column is the actual row dot law. -/
theorem dot_column (A B K i j : PTm n) :
    Γ ⊢[PRAAx] rowDot A K (columnVector B K j) i ≐ scalarDot A B K i j := by
  unfold rowDot scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift K) :: Γ.map Fm.shift
  have col := column_vector_at (Γ := Δ) (Syn.shift B) (Syn.shift K) (var 0) (Syn.shift j) Prf.hyp0
  have lhs := dot_body_at (Γ := Δ) (Syn.shift A) (columnVector (Syn.shift B) (Syn.shift K) (Syn.shift j))
    (Syn.shift i) (var 0)
  have rhs := scalar_body_at (Γ := Δ) (Syn.shift A) (Syn.shift B) (Syn.shift i) (Syn.shift j) (var 0)
  simpa only [Δ, Syn.shift, subst_dotData, subst_scalarData, subst_columnVector] using
    lhs.eqTrans ((qmul_congr (.eqRefl _) col).eqTrans rhs.eqSymm)

private theorem pullback_column_at (B C N K L t j : PTm n) (ht : Γ ⊢[PRAAx] lt t N)
    (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] entry (pullback B N K (columnVector C K j)) t ≐ cell (rightMap B C N K L) t j :=
  (pullback_at B N K (columnVector C K j) t ht).eqTrans
    ((dot_column B C K t j).eqTrans (right_map_cell B C N K L t j ht hj).eqSymm)

private theorem dot_pullback_column (A B C N K L i j : PTm n) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] rowDot A N (pullback B N K (columnVector C K j)) i ≐
      scalarDot A (rightMap B C N K L) N i j := by
  unfold rowDot scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let A' := Syn.shift A
  let B' := Syn.shift B
  let C' := Syn.shift C
  let N' := Syn.shift N
  let K' := Syn.shift K
  let L' := Syn.shift L
  let i' := Syn.shift i
  let j' := Syn.shift j
  have col := pullback_column_at (Γ := Δ) B' C' N' K' L' (var 0) j' Prf.hyp0 (Order.shift_lt hj).wk
  have lhs := dot_body_at (Γ := Δ) A' (pullback B' N' K' (columnVector C' K' j')) i' (var 0)
  have rhs := scalar_body_at (Γ := Δ) A' (rightMap B' C' N' K' L') i' j' (var 0)
  simpa only [Δ, A', B', C', N', K', L', i', j', Syn.shift, subst_dotData, subst_pullback,
    subst_columnVector, subst_rightMap, subst_scalarData] using
    lhs.eqTrans ((qmul_congr (.eqRefl _) col).eqTrans rhs.eqSymm)

/-- Associating the actual rectangular composition in either order gives the same cell code. -/
theorem right_map_assoc_at (A B C M N K L i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] cell (rightMap (rightMap A B M N K) C M K L) i j ≐
      cell (rightMap A (rightMap B C N K L) M N L) i j :=
  (right_map_cell (rightMap A B M N K) C M K L i j hi hj).eqTrans
    ((dot_column (rightMap A B M N K) C K i j).eqSymm.eqTrans
      ((right_map_dot A B M N K (columnVector C K j) i hi).eqTrans
        ((dot_pullback_column A B C N K L i j hj).eqTrans
          (right_map_cell A (rightMap B C N K L) M N L i j hi hj).eqSymm)))

/-- A certified left inverse recovers each original marked coordinate through the actual composed maps. -/
theorem left_inverse_map_at (F Q X b N L i j : PTm n)
    (h : Γ ⊢[PRAAx] identityCells (rightMap Q F N b N) N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] cell (rightMap Q (rightMap F X b N L) N b L) i j ≐ recode (cell X i j) := by
  let I := rightMap Q F N b N
  exact (right_map_assoc_at Q F X N b N L i j hi hj).eqSymm.eqTrans
    ((right_map_cell I X N N L i j hi hj).eqTrans
      ((dot_column I X N i j).eqSymm.eqTrans
        ((identity_dot I N (columnVector X N j) i h hi).eqTrans
          (recode_congr (column_vector_at X N i j hi)))))

private theorem zero_pullback_dot (A B N K l i : PTm n) (h : Γ ⊢[PRAAx] nullRows B N K l) :
    Γ ⊢[PRAAx] rowDot A N (pullback B N K l) i ≐ qzero := by
  unfold rowDot
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ (qzero : PTm 2) N _ l
    (.allI (.impI ?_))).eqTrans (zero_body_sum _ _)
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] nullRows (Syn.shift B) (Syn.shift N) (Syn.shift K) (Syn.shift l) := by
    simpa only [Δ, Fm.shift, Syn.shift, subst_nullRows] using h.shift.wk
  have z := (pullback_at (Γ := Δ) (Syn.shift B) (Syn.shift N) (Syn.shift K) (Syn.shift l) (var 0) Prf.hyp0).eqTrans
    (null_at _ _ _ _ _ hs Prf.hyp0)
  have lhs := dot_body_at (Γ := Δ) (Syn.shift A)
    (pullback (Syn.shift B) (Syn.shift N) (Syn.shift K) (Syn.shift l)) (Syn.shift i) (var 0)
  simpa only [Δ, Syn.shift, subst_dotData, subst_pullback, inst2, subst_qzero] using
    lhs.eqTrans ((qmul_congr (.eqRefl _) z).eqTrans (qmul_zero_right _))

/-- Left multiplication preserves every right null vector of the original table. -/
theorem left_map_preserves_null (A B M N K l : PTm n) (h : Γ ⊢[PRAAx] nullRows B N K l) :
    Γ ⊢[PRAAx] nullRows (rightMap A B M N K) M K l := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] nullRows (Syn.shift B) (Syn.shift N) (Syn.shift K) (Syn.shift l) := by
    simpa only [Δ, Fm.shift, Syn.shift, subst_nullRows] using h.shift.wk
  have e := (right_map_dot (Γ := Δ) (Syn.shift A) (Syn.shift B) (Syn.shift M) (Syn.shift N)
    (Syn.shift K) (Syn.shift l) (var 0) Prf.hyp0).eqTrans
      (zero_pullback_dot _ _ _ _ _ _ hs)
  simpa only [Δ, Syn.shift, subst_rightMap] using e

end LeanProofs.IPRA.Analysis.GaussianRationalRightMapComposition
