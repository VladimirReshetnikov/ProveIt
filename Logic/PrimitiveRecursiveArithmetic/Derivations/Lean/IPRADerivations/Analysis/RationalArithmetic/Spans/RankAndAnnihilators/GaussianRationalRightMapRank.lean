import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalPivotRowBasis
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalSpanRankBound

/-!
# A right coordinate map cannot increase the computed Gaussian rank

A rectangular right map applies the same literal row combination to every
input row. The existing finite matrix-vector dot identity sends a null vector
of the mapped table to a null vector of the original. Apply this identity
also to the rank-many pivot rows and use kernel inclusion.
-/

namespace LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank

open_ipra exports
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalSpanRankBound (rank_le_of_null_inclusion)
open GaussianRationalPivotRowBasis (pivotRows subst_pivotRows pivot_rows_null_iff row_dot_congr_of_entry)
open GaussianRationalHorner (qzero)
open GaussianRationalRowElimination (shape subst_shape rowDot subst_rowDot row_dot_congr dotBody
  dotData subst_dotData dot_body_at nullRows subst_nullRows)
open GaussianRationalRowSpan (rowCombination subst_rowCombination combination_length combination_dot
  combinationAt combination_lookup column_body_at subst_columnData vectorDot weightedDot subst_weightedData
  weighted_body_at)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalMonicReduction (singleton singleton_lookup)
open GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode sequence_length)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rightData (A T N K : PTm n) : PTm n := pairT A (pairT T (pairT N K))

ipra_subst rightData [subst_pairT]

private def rightBody : PTm 2 :=
  rowCombination (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1))))
    (entry (fstT (var 1)) (var 0))

/-- The literal rectangular product of an `M × N` table with an `N × K` coordinate map. -/
def rightMap (A T M N K : PTm n) : PTm n := sequence rightBody M (rightData A T N K)

ipra_subst rightMap [subst_sequence, subst_rightData]

/-- The mapped row contains the actual finite linear combinations of coordinates. -/
theorem right_map_row_at (A T M N K i : PTm n) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] entry (rightMap A T M N K) i ≐ rowCombination T N K (entry A i) := by
  refine (sequence_decode rightBody hi).eqTrans ?_
  simp only [rightBody, inst2, subst_rowCombination, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let d := rightData A T N K
  have outer : Γ ⊢[PRAAx] fstT d ≐ A := fst_pair _ _
  have middle : Γ ⊢[PRAAx] sndT d ≐ pairT T (pairT N K) := snd_pair _ _
  have inner := (congrSnd middle).eqTrans (snd_pair T (pairT N K))
  ipra_congr (rowCombination (var 0) (var 1) (var 2) (entry (var 3) (var 4)) : PTm 5)
    with [(congrFst middle).eqTrans (fst_pair _ _), (congrFst inner).eqTrans (fst_pair _ _),
      (congrSnd inner).eqTrans (snd_pair _ _), outer, .eqRefl i]
    using [subst_rowCombination, subst_entry]

/-- Each entry agrees with the existing scalar matrix-product program. -/
theorem right_map_cell (A T M N K i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] cell (rightMap A T M N K) i j ≐ scalarDot A T N i j := by
  have read := (LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr
    (right_map_row_at A T M N K i hi) (.eqRefl j)).eqTrans (combination_lookup T N K (entry A i) j hj)
  refine read.eqTrans ?_
  unfold combinationAt scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp only [Syn.shift, subst_columnData, subst_scalarData, subst_entry]
  exact (column_body_at _ _ _ _).eqTrans (scalar_body_at _ _ _ _ _).eqSymm

/-- The output has the declared rectangular shape. -/
theorem right_map_shape (A T M N K : PTm n) :
    Γ ⊢[PRAAx] shape (rightMap A T M N K) M K := by
  refine .andI (sequence_length _ _ _) (.allI (.impI ?_))
  simp only [Syn.shift, subst_rightMap]
  exact (congrFst (right_map_row_at _ _ _ _ _ _ Prf.hyp0)).eqTrans (combination_length _ _ _ _)

private def pullbackData (T K l : PTm n) : PTm n := pairT T (pairT K l)

ipra_subst pullbackData [subst_pairT]

private def pullbackBody : PTm 2 :=
  rowDot (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- Apply the coordinate map to a column vector, giving one dot product per map row. -/
def pullback (T N K l : PTm n) : PTm n := sequence pullbackBody N (pullbackData T K l)

ipra_subst pullback [subst_sequence, subst_pullbackData]

theorem pullback_at (T N K l i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (pullback T N K l) i ≐ rowDot T K l i := by
  refine (sequence_decode pullbackBody hi).eqTrans ?_
  simp only [pullbackBody, inst2, subst_rowDot, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let d := pullbackData T K l
  have ht : Γ ⊢[PRAAx] fstT d ≐ T := fst_pair _ _
  have rest : Γ ⊢[PRAAx] sndT d ≐ pairT K l := snd_pair _ _
  exact row_dot_congr ht (rest.fstE) (rest.sndE) (.eqRefl _)

private theorem weighted_dot_at_pullback (A T N K l i : PTm n) :
    Γ ⊢[PRAAx] weightedDot T N K (entry A i) l ≐ rowDot A N (pullback T N K l) i := by
  unfold weightedDot rowDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp only [Syn.shift, subst_weightedData, subst_entry, subst_dotData, subst_pullback]
  have read := pullback_at (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift)
    (Syn.shift T) (Syn.shift N) (Syn.shift K) (Syn.shift l) (var 0) Prf.hyp0
  exact (weighted_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) read.eqSymm).eqTrans (dot_body_at _ _ _ _).eqSymm)

/-- Pairing with a mapped row equals pairing with the original row after pulling back the column vector. -/
theorem right_map_dot (A T M N K l i : PTm n) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] rowDot (rightMap A T M N K) K l i ≐ rowDot A N (pullback T N K l) i := by
  let row := rowCombination T N K (entry A i)
  have select : Γ ⊢[PRAAx] entry (rightMap A T M N K) i ≐ entry (singleton row) zero :=
    (right_map_row_at A T M N K i hi).eqTrans (singleton_lookup row).eqSymm
  have dot : Γ ⊢[PRAAx] rowDot (rightMap A T M N K) K l i ≐ vectorDot K row l :=
    row_dot_congr_of_entry select
  exact dot.eqTrans ((combination_dot T N K (entry A i) l).eqTrans (weighted_dot_at_pullback A T N K l i))

/-- The mapped right kernel is the inverse image of the original right kernel. -/
theorem right_map_null_iff (A T M N K l : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (nullRows (rightMap A T M N K) M K l) (nullRows A M N (pullback T N K l)) := by
  refine .andI (.impI (.allI (.impI ?_))) (.impI (.allI (.impI ?_)))
  · have h : (nullRows (rightMap A T M N K) M K l) :: Γ ⊢[PRAAx]
        nullRows (rightMap A T M N K) M K l := Prf.hyp0
    have vanish := Prf.impE h.allOpen.wk Prf.hyp0
    simp only [Syn.shift, subst_rightMap] at vanish
    simpa only [Syn.shift, subst_rightMap, subst_pullback] using
      (right_map_dot (Syn.shift A) (Syn.shift T) (Syn.shift M) (Syn.shift N) (Syn.shift K)
        (Syn.shift l) (var 0) Prf.hyp0).eqSymm.eqTrans vanish
  · have h : (nullRows A M N (pullback T N K l)) :: Γ ⊢[PRAAx]
        nullRows A M N (pullback T N K l) := Prf.hyp0
    have vanish := Prf.impE h.allOpen.wk Prf.hyp0
    simp only [Syn.shift, subst_pullback] at vanish
    simpa only [Syn.shift, subst_rightMap, subst_pullback] using
      (right_map_dot (Syn.shift A) (Syn.shift T) (Syn.shift M) (Syn.shift N) (Syn.shift K)
        (Syn.shift l) (var 0) Prf.hyp0).eqTrans vanish

/-- An arbitrary rectangular right coordinate map cannot increase the computed rank. -/
theorem rank_right_map_le (A T M N K : PTm n) (hA : Γ ⊢[PRAAx] shape A M N) :
    Γ ⊢[PRAAx] le (rank (rightMap A T M N K) M K) (rank A M N) := by
  let basis := rightMap (pivotRows A M N) T (rank A M N) N K
  refine rank_le_of_null_inclusion (rightMap A T M N K) basis M (rank A M N) K
    (right_map_shape A T M N K) (.allI (.impI ?_))
  simp only [basis, Syn.shift, subst_rightMap, subst_pivotRows, subst_rank]
  let A' := Syn.shift A
  let T' := Syn.shift T
  let M' := Syn.shift M
  let N' := Syn.shift N
  let K' := Syn.shift K
  let l : PTm (n + 1) := var 0
  let R' := rank A' M' N'
  let B' := pivotRows A' M' N'
  let Δ := nullRows (rightMap B' T' R' N' K') R' K' l :: Γ.map Fm.shift
  have shape' : Γ.map Fm.shift ⊢[PRAAx] shape A' M' N' := by
    simpa only [Fm.shift, Syn.shift, subst_shape, A', M', N'] using hA.shift
  have z := (right_map_null_iff (Γ := Δ) B' T' R' N' K' l).iffMp Prf.hyp0
  have a := (pivot_rows_null_iff A' M' N' (pullback T' N' K' l) shape'.wk).iffMp z
  exact (right_map_null_iff A' T' M' N' K' l).iffMpr a

theorem actual_right_map_rank_bound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (shape (var 0) (var 2) (var 3) ⟶
      le (rank (rightMap (var 0) (var 1) (var 2) (var 3) (var 4)) (var 2) (var 4))
        (rank (var 0) (var 2) (var 3))) :=
  closeUniv 5 (.impI (rank_right_map_le _ _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank
