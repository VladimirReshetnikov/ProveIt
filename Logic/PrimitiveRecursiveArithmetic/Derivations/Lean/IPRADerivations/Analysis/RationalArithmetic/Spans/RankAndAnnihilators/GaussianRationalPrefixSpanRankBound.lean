import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalSpanRankBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct

/-!
# A span bound on a column prefix bounds the ambient rank

Extend the spanning rows by zero and append the coordinate rows of
the omitted suffix. For each vector, append its actual suffix to
its original prefix coefficients. Splitting the ambient combination
at the number of original spanning rows proves that these coefficients
represent the full vector.
-/

namespace LeanProofs.IPRA.Analysis.GaussianRationalPrefixSpanRankBound

open_ipra exports
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde
  (table table_length table_row_length table_lookup subst_table delta subst_delta)
open GaussianRationalHorner (qzero qmul)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalLinearProduct (padded padded_inside padded_outside padded_congr subst_padded)
open GaussianRationalRankNullityCriterion (rank reader reader_at)
open GaussianRationalRowElimination (shape)
open GaussianRationalRowSpan (membership subst_membership combinationAt columnBody columnData subst_columnData
  column_body_at combination_lookup combination_canonical membership_at)
open GaussianRationalSpanRankBound (rowsInSpan subst_rowsInSpan rows_in_span_at rank_le_spanning_rows)
open GaussianRationalSumSegments (segment subst_segment segment_length segment_lookup)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right qzero_add qadd_congr)
open GaussianRationalValueEquality (valueEqual value_equal_of_code value_equal_trans equal_values_of_recode_equal)
open GaussianSuperellipticSubspaceFromSpan (hasCoefficients)
open GaussianTranslatedNonconstant (recode recode_eq)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (append subst_append append_length append_left append_right length subst_length entry_congr)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def paddedBody : PTm 3 :=
  padded (entry (fstT (var 2)) (var 0)) (sndT (var 2)) (var 1)
private def coordinateBody : PTm 3 := delta (var 2 + var 0) (var 1)
private def paddedRows (B R N V : PTm n) : PTm n := table paddedBody R V (pairT B N)
private def coordinateRows (N V : PTm n) : PTm n := table coordinateBody (monus V N) V N

/-- Pad the R spanning rows and append the coordinate rows beyond the first N columns. -/
def ambientSpanningTable (B R N V : PTm n) : PTm n :=
  append (paddedRows B R N V) (coordinateRows N V)

ipra_subst ambientSpanningTable [subst_append, paddedRows, coordinateRows, subst_table, subst_pairT]

theorem ambient_table_length (B R N V : PTm n) :
    Γ ⊢[PRAAx] length (ambientSpanningTable B R N V) ≐ R + monus V N :=
  (append_length _ _).eqTrans (congrAdd (table_length _ _ _ _) (table_length _ _ _ _))

private theorem ambient_old_row (B R N V i : PTm n) (hi : Γ ⊢[PRAAx] lt i R) :
    Γ ⊢[PRAAx] entry (ambientSpanningTable B R N V) i ≐ entry (paddedRows B R N V) i :=
  append_left (lt_congr (.eqRefl _) (table_length _ _ _ _).eqSymm hi)

private theorem ambient_coordinate_row (B R N V k : PTm n) (hk : Γ ⊢[PRAAx] lt k (monus V N)) :
    Γ ⊢[PRAAx] entry (ambientSpanningTable B R N V) (R + k) ≐ entry (coordinateRows N V) k := by
  let head := paddedRows B R N V
  let tail := coordinateRows N V
  have len : Γ ⊢[PRAAx] length head ≐ R := table_length _ _ _ _
  exact (entry_congr (.eqRefl (append head tail)) (congrAdd len.eqSymm (.eqRefl k))).eqTrans
    (append_right (lt_congr (.eqRefl _) (table_length _ _ _ _).eqSymm hk))

private theorem suffix_index_lt {a i d : PTm n} (ha : Γ ⊢[PRAAx] le a i) (hi : Γ ⊢[PRAAx] lt i (a + d)) :
    Γ ⊢[PRAAx] lt (monus i a) d := by
  have expanded := lt_congr ((eq_add_of_le ha).eqTrans (add_comm _ _)) (add_comm _ _) hi
  exact le_of_add_le_add_right (c := a) (le_congr (succ_add _ _).eqSymm (.eqRefl _) expanded)

/-- The actual appended table has R plus the omitted column count rows, each of ambient width V. -/
theorem ambient_table_shape (B R N V : PTm n) :
    Γ ⊢[PRAAx] shape (ambientSpanningTable B R N V) (R + monus V N) V := by
  refine .andI (ambient_table_length _ _ _ _) (.allI (.impI ?_))
  let B' := Syn.shift B
  let R' := Syn.shift R
  let N' := Syn.shift N
  let V' := Syn.shift V
  let i : PTm (n + 1) := var 0
  let Δ := lt i (Syn.shift (R + monus V N)) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (R' + monus V' N') := by
    simpa only [Δ, i, R', N', V', Syn.shift, PTm.subst_add, PTm.subst_monus] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift (R + monus V N)))
  have rowLength : Δ ⊢[PRAAx] length (entry (ambientSpanningTable B' R' N' V') i) ≐ V' := by
    refine .orE (lt_or_le i R') ?_ ?_
    · exact (congrFst (ambient_old_row B' R' N' V' i Prf.hyp0)).eqTrans
        (table_row_length paddedBody R' V' (pairT B' N') i Prf.hyp0)
    · let k := monus i R'
      have start : le R' i :: Δ ⊢[PRAAx] le R' i := Prf.hyp0
      have inTail := suffix_index_lt start hi.wk
      have offset := entry_congr (.eqRefl (ambientSpanningTable B' R' N' V')) (eq_add_of_le start)
      exact (congrFst (offset.eqTrans (ambient_coordinate_row B' R' N' V' k inTail))).eqTrans
        (table_row_length coordinateBody (monus V' N') V' N' k inTail)
  simpa only [Δ, B', R', N', V', i, Syn.shift, PTm.subst_add, PTm.subst_monus, subst_ambientSpanningTable]
    using rowLength

theorem ambient_old_cell (B R N V i j : PTm n) (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] cell (ambientSpanningTable B R N V) i j ≐ padded (entry B i) N j := by
  refine (entry_congr (ambient_old_row B R N V i hi) (.eqRefl j)).eqTrans ?_
  refine (table_lookup paddedBody R V (pairT B N) i j hi hj).eqTrans ?_
  simp only [paddedBody, subst_padded, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact padded_congr (entry_congr (fst_pair B N) (.eqRefl i)) (snd_pair B N) (.eqRefl j)

theorem ambient_coordinate_cell (B R N V k j : PTm n)
    (hk : Γ ⊢[PRAAx] lt k (monus V N)) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] cell (ambientSpanningTable B R N V) (R + k) j ≐ delta (N + k) j := by
  exact (entry_congr (ambient_coordinate_row B R N V k hk) (.eqRefl j)).eqTrans
    (by simpa [cell, coordinateRows, coordinateBody, subst_delta] using table_lookup coordinateBody (monus V N) V N k j hk hj)

/-- Retain the prefix coefficients and append the original vector's omitted coordinates. -/
def ambientCoefficients (C v N V : PTm n) : PTm n := append C (segment v N (monus V N))

ipra_subst ambientCoefficients [subst_append, subst_segment]

theorem ambient_coefficients_length (C v R N V : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ R) :
    Γ ⊢[PRAAx] length (ambientCoefficients C v N V) ≐ R + monus V N :=
  (append_length _ _).eqTrans (congrAdd hC (segment_length _ _ _))

private theorem ambient_coefficients_old (C v R N V i : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ R) (hi : Γ ⊢[PRAAx] lt i R) :
    Γ ⊢[PRAAx] entry (ambientCoefficients C v N V) i ≐ entry C i :=
  append_left (lt_congr (.eqRefl _) hC.eqSymm hi)

private theorem ambient_coefficients_tail (C v R N V k : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ R) (hk : Γ ⊢[PRAAx] lt k (monus V N)) :
    Γ ⊢[PRAAx] entry (ambientCoefficients C v N V) (R + k) ≐ entry (segment v N (monus V N)) k :=
  (entry_congr (.eqRefl _) (congrAdd hC.eqSymm (.eqRefl k))).eqTrans
    (append_right (lt_congr (.eqRefl _) (segment_length _ _ _).eqSymm hk))

private theorem old_summand (B C v R N V i j : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ R)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] inst2 columnBody i (columnData (ambientSpanningTable B R N V) (ambientCoefficients C v N V) j) ≐
      qmul (entry C i) (padded (entry B i) N j) :=
  (column_body_at _ _ _ _).eqTrans (qmul_congr (ambient_coefficients_old C v R N V i hC hi)
    (ambient_old_cell B R N V i j hi hj))

private theorem coordinate_summand (B C v R N V k j : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ R)
    (hk : Γ ⊢[PRAAx] lt k (monus V N)) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] inst2 (offB columnBody) k
      (pairT R (columnData (ambientSpanningTable B R N V) (ambientCoefficients C v N V) j)) ≐
      qmul (entry (segment v N (monus V N)) k) (delta (N + k) j) := by
  rw [inst2_offB]
  exact (congrInst2 columnBody (congrAdd (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)).eqTrans
    ((column_body_at _ _ _ _).eqTrans (qmul_congr (ambient_coefficients_tail C v R N V k hC hk)
      (ambient_coordinate_cell B R N V k j hk hj)))

private theorem old_sum_prefix (B C v R N V j : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ R) (hjN : Γ ⊢[PRAAx] lt j N) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum columnBody R
      (columnData (ambientSpanningTable B R N V) (ambientCoefficients C v N V) j) ≐ combinationAt B R C j := by
  unfold combinationAt
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift R) :: Γ.map Fm.shift
  have len : Γ.map Fm.shift ⊢[PRAAx] length (Syn.shift C) ≐ Syn.shift R := by
    simpa only [Fm.shift, Fm.subst_eq, Syn.shift, subst_length] using hC.shift
  have read := old_summand (Γ := Δ) (Syn.shift B) (Syn.shift C) (Syn.shift v)
    (Syn.shift R) (Syn.shift N) (Syn.shift V) (var 0) (Syn.shift j) len.wk Prf.hyp0 (Order.shift_lt hj).wk
  have clear := padded_inside (Γ := Δ) (entry (Syn.shift B) (var 0)) (Syn.shift N) (Syn.shift j)
    (Order.shift_lt hjN).wk
  have e := (qmul_congr (.eqRefl (entry (Syn.shift C) (var 0))) clear).eqTrans
    (column_body_at (Syn.shift B) (Syn.shift C) (Syn.shift j) (var 0)).eqSymm
  simpa only [Δ, Syn.shift, subst_columnData, subst_ambientSpanningTable, subst_ambientCoefficients]
    using read.eqTrans e

private theorem old_sum_suffix (B C v R N V j : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ R) (hjN : Γ ⊢[PRAAx] le N j) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum columnBody R
      (columnData (ambientSpanningTable B R N V) (ambientCoefficients C v N V) j) ≐ qzero := by
  refine GaussianRationalMatrixFiniteSums.sum_zero_of_terms _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift R) :: Γ.map Fm.shift
  have len : Γ.map Fm.shift ⊢[PRAAx] length (Syn.shift C) ≐ Syn.shift R := by
    simpa only [Fm.shift, Fm.subst_eq, Syn.shift, subst_length] using hC.shift
  have read := old_summand (Γ := Δ) (Syn.shift B) (Syn.shift C) (Syn.shift v)
    (Syn.shift R) (Syn.shift N) (Syn.shift V) (var 0) (Syn.shift j) len.wk Prf.hyp0 (Order.shift_lt hj).wk
  simpa only [Δ, Syn.shift, subst_columnData, subst_ambientSpanningTable, subst_ambientCoefficients]
    using read.eqTrans ((qmul_congr (.eqRefl _) (padded_outside _ _ _ (Order.shift_le hjN).wk)).eqTrans
      (qmul_zero_right _))

private theorem coordinate_sum_prefix (B C v R N V j : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ R) (hjN : Γ ⊢[PRAAx] lt j N) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (offB columnBody) (monus V N)
      (pairT R (columnData (ambientSpanningTable B R N V) (ambientCoefficients C v N V) j)) ≐ qzero := by
  refine GaussianRationalMatrixFiniteSums.sum_zero_of_terms _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift (monus V N)) :: Γ.map Fm.shift
  have len : Γ.map Fm.shift ⊢[PRAAx] length (Syn.shift C) ≐ Syn.shift R := by
    simpa only [Fm.shift, Fm.subst_eq, Syn.shift, subst_length] using hC.shift
  have hk : Δ ⊢[PRAAx] lt (var 0) (monus (Syn.shift V) (Syn.shift N)) := by
    simpa only [Δ, Syn.shift, PTm.subst_monus] using (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (monus V N)))
  have read := coordinate_summand (Γ := Δ) (Syn.shift B) (Syn.shift C) (Syn.shift v)
    (Syn.shift R) (Syn.shift N) (Syn.shift V) (var 0) (Syn.shift j) len.wk hk (Order.shift_lt hj).wk
  have separate : Δ ⊢[PRAAx] neg (Syn.shift N + var 0 ≐ Syn.shift j) := Order.ne_symm (Common.ne_of_lt
    (lt_of_lt_of_le (Order.shift_lt hjN).wk (le_add_right (Syn.shift N) (var 0))))
  simpa only [Δ, Syn.shift, subst_columnData, subst_pairT, PTm.subst_monus,
    subst_ambientSpanningTable, subst_ambientCoefficients] using
    read.eqTrans ((qmul_congr (.eqRefl _) (delta_unequal _ _ separate)).eqTrans (qmul_zero_right _))

private theorem delta_offset (N k t j : PTm n) (hj : Γ ⊢[PRAAx] j ≐ N + t) :
    Γ ⊢[PRAAx] delta (N + k) j ≐ delta t k := by
  refine .orE (eq_or_ne k t) ?_ ?_
  · have same := (congrAdd (.eqRefl N) (Prf.hyp0 : (k ≐ t) :: Γ ⊢[PRAAx] k ≐ t)).eqTrans hj.wk.eqSymm
    exact (delta_equal _ _ same).eqTrans (delta_equal _ _ Prf.hyp0.eqSymm).eqSymm
  · have different : neg (k ≐ t) :: Γ ⊢[PRAAx] neg (N + k ≐ j) :=
      .impI (.impE Prf.hyp1 (add_left_cancel (Prf.hyp0.eqTrans hj.wk.wk)))
    exact (delta_unequal _ _ different).eqTrans (delta_unequal _ _ (Order.ne_symm Prf.hyp0)).eqSymm

private theorem coordinate_sum_suffix (B C v R N V j : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ R) (hjN : Γ ⊢[PRAAx] le N j) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (offB columnBody) (monus V N)
      (pairT R (columnData (ambientSpanningTable B R N V) (ambientCoefficients C v N V) j)) ≐
      recode (entry v j) := by
  let t := monus j N
  let D := monus V N
  let tail := segment v N D
  have address : Γ ⊢[PRAAx] j ≐ N + t := eq_add_of_le hjN
  have width : Γ ⊢[PRAAx] V ≐ N + D := eq_add_of_le (le_trans hjN (le_of_lt hj))
  have range : Γ ⊢[PRAAx] lt t D := suffix_index_lt hjN (lt_congr (.eqRefl _) width hj)
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ (GaussianRationalMatrixFiniteSums.deltaBody reader)
    D _ (pairT t tail) (.allI (.impI ?_))).eqTrans ?_
  · let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
    have len : Γ.map Fm.shift ⊢[PRAAx] length (Syn.shift C) ≐ Syn.shift R := by
      simpa only [Fm.shift, Fm.subst_eq, Syn.shift, subst_length] using hC.shift
    have addr : Γ.map Fm.shift ⊢[PRAAx] Syn.shift j ≐ Syn.shift N + Syn.shift t := by
      simpa only [Fm.shift, Fm.subst_eq, Syn.shift, PTm.subst_add] using address.shift
    have hk : Δ ⊢[PRAAx] lt (var 0) (monus (Syn.shift V) (Syn.shift N)) := by
      simpa only [Δ, D, Syn.shift, PTm.subst_monus] using (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift D))
    let tail' := segment (Syn.shift v) (Syn.shift N) (monus (Syn.shift V) (Syn.shift N))
    have read := coordinate_summand (Γ := Δ) (Syn.shift B) (Syn.shift C) (Syn.shift v)
      (Syn.shift R) (Syn.shift N) (Syn.shift V) (var 0) (Syn.shift j) len.wk hk (Order.shift_lt hj).wk
    have deltaRead := GaussianRationalMatrixFiniteSums.delta_body_at (Γ := Δ) reader
      (Syn.shift t) (var 0) tail'
    rw [reader_at] at deltaRead
    simpa only [Δ, D, tail, tail', Syn.shift, subst_columnData, subst_pairT, PTm.subst_monus,
      subst_segment, subst_ambientSpanningTable, subst_ambientCoefficients] using
      read.eqTrans ((qmul_congr (.eqRefl _) (delta_offset _ _ _ _ addr.wk)).eqTrans
        ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans deltaRead.eqSymm))
  · have pick := GaussianRationalMatrixFiniteSums.sum_delta reader D t tail range
    rw [reader_at] at pick
    exact pick.eqTrans (GaussianTranslatedNonconstant.recode_congr
      ((segment_lookup v N D t range).eqTrans (entry_congr (.eqRefl _) address.eqSymm)))

theorem ambient_combination_prefix (B C v R N V j : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ R) (hjN : Γ ⊢[PRAAx] lt j N) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] combinationAt (ambientSpanningTable B R N V) (R + monus V N) (ambientCoefficients C v N V) j ≐
      combinationAt B R C j :=
  (GaussianRationalMatrixFiniteSums.sum_split columnBody R (monus V N) _).eqTrans
    ((qadd_congr (old_sum_prefix B C v R N V j hC hjN hj) (coordinate_sum_prefix B C v R N V j hC hjN hj)).eqTrans
      (GaussianReciprocalHorner.qadd_zero_right _ (GaussianRationalFiniteSum.sum_canonical _ _ _)))

theorem ambient_combination_suffix (B C v R N V j : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ R) (hjN : Γ ⊢[PRAAx] le N j) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] combinationAt (ambientSpanningTable B R N V) (R + monus V N) (ambientCoefficients C v N V) j ≐
      recode (entry v j) :=
  (GaussianRationalMatrixFiniteSums.sum_split columnBody R (monus V N) _).eqTrans
    ((qadd_congr (old_sum_suffix B C v R N V j hC hjN hj) (coordinate_sum_suffix B C v R N V j hC hjN hj)).eqTrans
      (qzero_add _ (GaussianTranslatedNonconstant.recode_canonical _)))

/-- The explicit ambient coefficients represent the full vector. -/
theorem ambient_membership (B C v R N V : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ R) (h : Γ ⊢[PRAAx] membership B R N C v) :
    Γ ⊢[PRAAx] membership (ambientSpanningTable B R N V) (R + monus V N) V (ambientCoefficients C v N V) v := by
  refine .allI (.impI ?_)
  let B' := Syn.shift B
  let C' := Syn.shift C
  let v' := Syn.shift v
  let R' := Syn.shift R
  let N' := Syn.shift N
  let V' := Syn.shift V
  let j : PTm (n + 1) := var 0
  let Δ := lt j V' :: Γ.map Fm.shift
  let S := ambientSpanningTable B' R' N' V'
  let K := R' + monus V' N'
  let D := ambientCoefficients C' v' N' V'
  have len : Γ.map Fm.shift ⊢[PRAAx] length C' ≐ R' := by
    simpa only [C', R', Fm.shift, Fm.subst_eq, Syn.shift, subst_length] using hC.shift
  have ms : Γ.map Fm.shift ⊢[PRAAx] membership B' R' N' C' v' := by
    simpa only [B', C', v', R', N', Fm.shift, Syn.shift, subst_membership] using h.shift
  have hj : Δ ⊢[PRAAx] lt j V' := Prf.hyp0
  have reads := combination_lookup S K V' D j hj
  have same : Δ ⊢[PRAAx] valueEqual (entry v' j) (entry (GaussianRationalRowSpan.rowCombination S K V' D) j) := by
    refine .orE (lt_or_le j N') ?_ ?_
    · have hjN : lt j N' :: Δ ⊢[PRAAx] lt j N' := Prf.hyp0
      have original := membership_at B' R' N' C' v' j ms.wk.wk hjN
      have ambient := (reads.wk.eqTrans (ambient_combination_prefix B' C' v' R' N' V' j len.wk.wk hjN hj.wk)).eqTrans
        (combination_lookup B' R' N' C' j hjN).eqSymm
      exact value_equal_trans _ _ _ original (value_equal_of_code ambient.eqSymm)
    · have e := reads.wk.eqTrans (ambient_combination_suffix B' C' v' R' N' V' j len.wk.wk Prf.hyp0 hj.wk)
      have can := combination_canonical (Γ := le N' j :: Δ) S K V' D j hj.wk
      exact equal_values_of_recode_equal _ _ (e.eqSymm.eqTrans (recode_eq _ can).eqSymm)
  simpa only [Δ, S, K, D, B', C', v', R', N', V', j, Syn.shift, subst_ambientSpanningTable,
    subst_ambientCoefficients, PTm.subst_add, PTm.subst_monus] using same

/-- A witness for the first N coordinates yields a witness in the explicit ambient spanning table. -/
theorem has_ambient_coefficients (B v R N V : PTm n)
    (h : Γ ⊢[PRAAx] hasCoefficients B R N v) :
    Γ ⊢[PRAAx] hasCoefficients (ambientSpanningTable B R N V) (R + monus V N) V v := by
  refine .exE h ?_
  let B' := Syn.shift B
  let R' := Syn.shift R
  let N' := Syn.shift N
  let V' := Syn.shift V
  let v' := Syn.shift v
  let C : PTm (n + 1) := var 0
  let Δ := ((length C ≐ R') ⋏ membership B' R' N' C v') :: Γ.map Fm.shift
  have given : Δ ⊢[PRAAx] (length C ≐ R') ⋏ membership B' R' N' C v' := Prf.hyp0
  have returns : Δ ⊢[PRAAx] hasCoefficients (ambientSpanningTable B' R' N' V') (R' + monus V' N') V' v' := by
    refine .exI (ambientCoefficients C v' N' V') ?_
    simpa [hasCoefficients] using Prf.andI
      (ambient_coefficients_length C v' R' N' V' given.andE₁)
      (ambient_membership B' C v' R' N' V' given.andE₁ given.andE₂)
  simpa only [Δ, B', R', N', V', v', Fm.shift, Syn.shift, PTm.subst_add, PTm.subst_monus,
    subst_ambientSpanningTable, GaussianSuperellipticSubspaceFromSpan.subst_hasCoefficients] using returns

/-- If all first-N coordinate vectors lie in the spanning rows, deleting the other columns
loses at most one unit of computed rank per deleted column. -/
theorem rank_le_prefix_span (A B M R N V : PTm n)
    (hA : Γ ⊢[PRAAx] shape A M V)
    (h : Γ ⊢[PRAAx] rowsInSpan A B M R N) :
    Γ ⊢[PRAAx] le (rank A M V) (R + monus V N) := by
  apply rank_le_spanning_rows A (ambientSpanningTable B R N V) M (R + monus V N) V hA
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
  have raised : Γ.map Fm.shift ⊢[PRAAx] rowsInSpan (Syn.shift A) (Syn.shift B) (Syn.shift M) (Syn.shift R) (Syn.shift N) := by
    simpa only [Fm.shift, Syn.shift, subst_rowsInSpan] using h.shift
  have hi := rows_in_span_at (Γ := Δ) (Syn.shift A) (Syn.shift B) (Syn.shift M) (Syn.shift R)
    (Syn.shift N) (var 0) raised.wk Prf.hyp0
  simpa only [Δ, Syn.shift, PTm.subst_add, PTm.subst_monus, subst_ambientSpanningTable] using
    has_ambient_coefficients (Syn.shift B) (entry (Syn.shift A) (var 0)) (Syn.shift R) (Syn.shift N) (Syn.shift V) hi

theorem actual_rank_le_prefix_span_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (shape (var 0) (var 2) (var 5) ⟶
      rowsInSpan (var 0) (var 1) (var 2) (var 3) (var 4) ⟶
      le (rank (var 0) (var 2) (var 5)) (var 3 + monus (var 5) (var 4))) :=
  closeUniv 6 (.impI (.impI (rank_le_prefix_span _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.Analysis.GaussianRationalPrefixSpanRankBound
