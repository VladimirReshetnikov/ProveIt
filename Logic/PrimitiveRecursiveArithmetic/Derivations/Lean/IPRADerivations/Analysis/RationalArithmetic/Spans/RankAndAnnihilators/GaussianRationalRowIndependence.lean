import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRankNullityCriterion
import IPRADerivations.Analysis.RationalArithmetic.Spans.Pivoting.GaussianRationalRowSpanPivotTransfer
import IPRADerivations.Analysis.RationalArithmetic.Spans.GaussianRationalRowSpan
import IPRADerivations.Analysis.Polynomials.Elimination.Superelliptic.Subspaces.GaussianSuperellipticSubspaceFromSpan

/-!
# Prepending a row outside a Gaussian rational span

The computed column rank of the transpose tests independence of the
original rows. A relation for the extended table splits into the new
first row with its leading coefficient and the combination of the
original rows with the remaining coefficients. If the leading
coefficient is nonzero, its negative reciprocal gives a representation
of the new row in the original span. Otherwise the remaining
coefficients form a relation in the original rows.
-/

namespace LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence

open_ipra exports
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalCoefficientScaling (scaled scaled_length scaled_lookup subst_scaled)
open GaussianRationalFiberVandermonde (table table_length table_row_length table_lookup subst_table)
open GaussianRationalFiniteSum (sum sum_canonical sum_shift_first
  multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qzero qmul qadd qmul_canonical subst_qzero)
open GaussianRationalMetric (qnegative qnegative_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRankNullityCriterion
  (rank rank_bound zeroVector zero_vector_at zero_nonzero_absurd full_count_null_zero)
open GaussianRationalRowElimination (shape rowDot dot_body_at nullRows null_at)
open GaussianRationalRowSpan
  (combinationAt columnBody columnData column_body_at combination_lookup subst_columnData)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left qmul_recode_right)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr qmul_zero_left qzero_add)
open GaussianSuperellipticSubspaceFromSpan (hasCoefficients)
open GaussianTranslatedNonconstant (recode recode_canonical recode_congr recode_eq)
open GaussianRationalValueEquality (equal_values_of_recode_equal)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length subst_entry subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr subst_length)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def transposeBody : PTm 3 := cell (var 2) (var 1) (var 0)

/-- The actual transpose of the selected rectangular cells. -/
def transpose (A R N : PTm n) : PTm n := table transposeBody N R A

ipra_subst transpose [subst_table]

theorem transpose_shape (A R N : PTm n) : Γ ⊢[PRAAx] shape (transpose A R N) N R := by
  refine .andI (table_length _ _ _ _) (.allI (.impI ?_))
  simpa only [transpose, Syn.shift, subst_table] using
    table_row_length transposeBody (Syn.shift N) (Syn.shift R) (Syn.shift A) (var 0) Prf.hyp0

theorem transpose_lookup (A R N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j R) :
    Γ ⊢[PRAAx] cell (transpose A R N) i j ≐ cell A j i := by
  simpa [transpose, transposeBody, subst_cell] using table_lookup transposeBody N R A i j hi hj

theorem transpose_dot (A R N C j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rowDot (transpose A R N) R C j ≐ combinationAt A R C j := by
  unfold rowDot combinationAt
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let A' := Syn.shift A
  let R' := Syn.shift R
  let N' := Syn.shift N
  let C' := Syn.shift C
  let j' := Syn.shift j
  let k : PTm (n + 1) := var 0
  let Δ := lt k R' :: Γ.map Fm.shift
  have lookup := transpose_lookup (Γ := Δ) A' R' N' j' k (Order.shift_lt hj).wk Prf.hyp0
  have row := dot_body_at (Γ := Δ) (transpose A' R' N') C' j' k
  have col := column_body_at (Γ := Δ) A' C' j' k
  simpa only [Δ, A', R', N', C', j', k, Syn.shift, subst_transpose, subst_columnData,
    GaussianRationalRowElimination.subst_dotData] using
    row.eqTrans ((qmul_congr lookup (.eqRefl _)).eqTrans ((qmul_commutative _ _).eqTrans col.eqSymm))

/-- The first row of the child is the new vector, in canonical scalar codes. -/
def firstRow (B v N : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift N) ⟶
  cell (Syn.shift B) zero (var 0) ≐ recode (entry (Syn.shift v) (var 0)))

/-- The remaining rows of the child agree with the old rows in order. -/
def laterRow (A B i N : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift N) ⟶
  cell (Syn.shift B) (succ (Syn.shift i)) (var 0) ≐ cell (Syn.shift A) (Syn.shift i) (var 0))

def laterRows (A B R N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift R) ⟶ laterRow (Syn.shift A) (Syn.shift B) (var 0) (Syn.shift N))

ipra_subst firstRow [Syn.subst_shift, Syn.shift_subst]
ipra_subst laterRow [Syn.subst_shift, Syn.shift_subst]
ipra_subst laterRows [Syn.subst_shift, Syn.shift_subst]

theorem first_row_at (B v N j : PTm n) (h : Γ ⊢[PRAAx] firstRow B v N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell B zero j ≐ recode (entry v j) := by
  have rule : Γ ⊢[PRAAx] lt j N ⟶ cell B zero j ≐ recode (entry v j) := by
    simpa [firstRow] using h.allE j
  exact .impE rule hj

theorem later_rows_at (A B R N i j : PTm n) (h : Γ ⊢[PRAAx] laterRows A B R N)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell B (succ i) j ≐ cell A i j := by
  have row : Γ ⊢[PRAAx] lt i R ⟶ laterRow A B i N := by simpa [laterRows] using h.allE i
  have col : Γ ⊢[PRAAx] lt j N ⟶ cell B (succ i) j ≐ cell A i j := by
    simpa [laterRow] using (Prf.impE row hi).allE j
  exact .impE col hj

private def tailBody : PTm 2 := entry (var 1) (succ (var 0))
private def tail (C R : PTm n) : PTm n := sequence tailBody R C
ipra_subst tail [subst_sequence]

private theorem tail_length (C R : PTm n) : Γ ⊢[PRAAx] length (tail C R) ≐ R := sequence_length _ _ _

private theorem tail_at (C R i : PTm n) (hi : Γ ⊢[PRAAx] lt i R) :
    Γ ⊢[PRAAx] entry (tail C R) i ≐ entry C (succ i) := by
  simpa [tail, tailBody, inst2, subst_entry] using sequence_decode tailBody hi (x := C)

private theorem split_combination (A B v R N C j : PTm n)
    (head : Γ ⊢[PRAAx] firstRow B v N) (rest : Γ ⊢[PRAAx] laterRows A B R N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] combinationAt B (succ R) C j ≐
      qadd (qmul (recode (entry C zero)) (entry v j)) (combinationAt A R (tail C R) j) := by
  have first := (column_body_at (Γ := Γ) B C j zero).eqTrans
    ((qmul_congr (.eqRefl _) (first_row_at B v N j head hj)).eqTrans
      ((qmul_recode_right _ _).eqTrans (qmul_recode_left _ _).eqSymm))
  have remaining : Γ ⊢[PRAAx] sum (shiftBody columnBody) R (columnData B C j) ≐
      combinationAt A R (tail C R) j := by
    unfold combinationAt
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let A' := Syn.shift A
    let B' := Syn.shift B
    let R' := Syn.shift R
    let N' := Syn.shift N
    let C' := Syn.shift C
    let j' := Syn.shift j
    let i : PTm (n + 1) := var 0
    let Δ := lt i R' :: Γ.map Fm.shift
    have rs : Γ.map Fm.shift ⊢[PRAAx] laterRows A' B' R' N' := by
      simpa only [A', B', R', N', Fm.shift, Syn.shift, subst_laterRows] using rest.shift
    have hi : Δ ⊢[PRAAx] lt i R' := Prf.hyp0
    have read := later_rows_at (Γ := Δ) A' B' R' N' i j' rs.wk hi (Order.shift_lt hj).wk
    have l := column_body_at (Γ := Δ) B' C' j' (succ i)
    have r := column_body_at (Γ := Δ) A' (tail C' R') j' i
    simpa only [Δ, A', B', R', C', j', i, Syn.shift, subst_columnData, subst_tail, inst2_shiftBody] using
      l.eqTrans ((qmul_congr (tail_at C' R' i hi).eqSymm read).eqTrans r.eqSymm)
  exact (sum_shift_first columnBody R (columnData B C j)).eqTrans (qadd_congr first remaining)

private theorem scaled_combination (A R C s j : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ R) :
    Γ ⊢[PRAAx] combinationAt A R (scaled C s) j ≐ qmul s (combinationAt A R C j) := by
  unfold combinationAt
  refine (GaussianRationalFiniteSum.sum_congr_bounded columnBody (multiplyBody columnBody) _ _ _
    (.allI (.impI ?_))).eqTrans (sum_multiply _ _ _ _)
  let A' := Syn.shift A
  let R' := Syn.shift R
  let C' := Syn.shift C
  let s' := Syn.shift s
  let j' := Syn.shift j
  let i : PTm (n + 1) := var 0
  let Δ := lt i R' :: Γ.map Fm.shift
  have len : Γ.map Fm.shift ⊢[PRAAx] length C' ≐ R' := by
    simpa only [C', R', Fm.shift, Fm.subst_eq, Syn.shift, subst_length] using hC.shift
  have hi : Δ ⊢[PRAAx] lt i (length C') := lt_congr (.eqRefl _) len.wk.eqSymm Prf.hyp0
  have source := (column_body_at (Γ := Δ) A' (scaled C' s') j' i).eqTrans
    ((qmul_congr (scaled_lookup C' s' i hi) (.eqRefl _)).eqTrans
      (GaussianReciprocalHorner.qmul_associative _ _ _))
  have target := (multiply_body_at (Γ := Δ) columnBody s' i (columnData A' C' j')).eqTrans
    (qmul_congr (.eqRefl _) (column_body_at A' C' j' i))
  simpa only [Δ, A', R', C', s', j', i, Syn.shift, subst_columnData, subst_scaled, subst_pairT]
    using source.eqTrans target.eqSymm

private theorem solve_leading_coefficient (a x y : PTm n) (ha : Γ ⊢[PRAAx] GaussianRationalHorner.canonical a)
    (hne : Γ ⊢[PRAAx] neg (a ≐ qzero)) (h : Γ ⊢[PRAAx] qadd (qmul a x) y ≐ qzero) :
    Γ ⊢[PRAAx] qmul (qnegative (GaussianRationalReciprocal.reciprocal a)) y ≐ recode x := by
  let w := GaussianRationalReciprocal.reciprocal a
  have unit : Γ ⊢[PRAAx] qmul a w ≐ qone := GaussianRationalReciprocal.reciprocal_identity _
    (GaussianRationalFiniteRoots.norm_positive_of_nonzero _ ha hne)
  have separate : Γ ⊢[PRAAx] qmul a x ≐ qnegative y := by
    refine (GaussianReciprocalHorner.qsub_add_cancel (qmul a x) y (qmul_canonical a x)).eqSymm.eqTrans ?_
    exact (qsub_congr h (.eqRefl _)).eqTrans (qzero_add _ (qnegative_canonical y))
  exact (GaussianRationalRowSpanPivotTransfer.negative_cross w y).eqTrans
    ((qmul_commutative _ _).eqTrans ((qmul_congr (.eqRefl w) separate.eqSymm).eqTrans
      ((GaussianReciprocalHorner.qmul_associative _ _ _).eqSymm.eqTrans
        ((qmul_congr ((qmul_commutative _ _).eqTrans unit) (.eqRefl _)).eqTrans
          (GaussianRationalFiniteProduct.raw_one_left x)))))

private def leading (C : PTm n) : PTm n := recode (entry C zero)
ipra_subst leading

private def splitZero (A v R N C : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    qadd (qmul (leading (Syn.shift C)) (entry (Syn.shift v) (var 0)))
      (combinationAt (Syn.shift A) (Syn.shift R) (tail (Syn.shift C) (Syn.shift R)) (var 0)) ≐ qzero)

ipra_subst splitZero [Syn.subst_shift, Syn.shift_subst]

private theorem split_zero_at (A v R N C j : PTm n) (h : Γ ⊢[PRAAx] splitZero A v R N C)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] qadd (qmul (leading C) (entry v j)) (combinationAt A R (tail C R) j) ≐ qzero := by
  have rule : Γ ⊢[PRAAx] lt j N ⟶
      qadd (qmul (leading C) (entry v j)) (combinationAt A R (tail C R) j) ≐ qzero := by
    simpa [splitZero] using h.allE j
  exact .impE rule hj

private theorem child_null_split (A B v R N C : PTm n)
    (head : Γ ⊢[PRAAx] firstRow B v N) (rest : Γ ⊢[PRAAx] laterRows A B R N)
    (h : Γ ⊢[PRAAx] nullRows (transpose B (succ R) N) N (succ R) C) :
    Γ ⊢[PRAAx] splitZero A v R N C := by
  refine .allI (.impI ?_)
  let A' := Syn.shift A
  let B' := Syn.shift B
  let v' := Syn.shift v
  let R' := Syn.shift R
  let N' := Syn.shift N
  let C' := Syn.shift C
  let j : PTm (n + 1) := var 0
  let Δ := lt j N' :: Γ.map Fm.shift
  have fs : Γ.map Fm.shift ⊢[PRAAx] firstRow B' v' N' := by
    simpa [B', v', N', Fm.shift, Syn.shift, subst_firstRow] using head.shift
  have rs : Γ.map Fm.shift ⊢[PRAAx] laterRows A' B' R' N' := by
    simpa [A', B', R', N', Fm.shift, Syn.shift, subst_laterRows] using rest.shift
  have zs : Γ.map Fm.shift ⊢[PRAAx] nullRows (transpose B' (succ R') N') N' (succ R') C' := by
    simpa [B', R', N', C', Fm.shift, Syn.shift, subst_transpose] using h.shift
  have hj : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
  exact (split_combination A' B' v' R' N' C' j fs.wk rs.wk hj).eqSymm.eqTrans
    ((transpose_dot B' (succ R') N' C' j hj).eqSymm.eqTrans (null_at _ _ _ _ _ zs.wk hj))

private theorem member_of_nonzero_leading (A v R N C : PTm n)
    (h : Γ ⊢[PRAAx] splitZero A v R N C)
    (hne : Γ ⊢[PRAAx] neg (leading C ≐ qzero)) :
    Γ ⊢[PRAAx] hasCoefficients A R N v := by
  let factor := qnegative (GaussianRationalReciprocal.reciprocal (leading C))
  let coeff := scaled (tail C R) factor
  have len := (scaled_length (Γ := Γ) (tail C R) factor).eqTrans (tail_length C R)
  have fits : Γ ⊢[PRAAx] GaussianRationalRowSpan.membership A R N coeff v := by
    refine .allI (.impI ?_)
    let A' := Syn.shift A
    let v' := Syn.shift v
    let R' := Syn.shift R
    let N' := Syn.shift N
    let C' := Syn.shift C
    let factor' := qnegative (GaussianRationalReciprocal.reciprocal (leading C'))
    let coeff' := scaled (tail C' R') factor'
    let j : PTm (n + 1) := var 0
    let Δ := lt j N' :: Γ.map Fm.shift
    have hs : Γ.map Fm.shift ⊢[PRAAx] splitZero A' v' R' N' C' := by
      simpa [A', v', R', N', C', Fm.shift, Syn.shift, subst_splitZero] using h.shift
    have hn : Γ.map Fm.shift ⊢[PRAAx] neg (leading C' ≐ qzero) := by
      simpa [C', Fm.shift, Syn.shift, subst_leading] using hne.shift
    have hj : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
    have solved := solve_leading_coefficient (leading C') (entry v' j)
      (combinationAt A' R' (tail C' R') j) (recode_canonical _) hn.wk (split_zero_at A' v' R' N' C' j hs.wk hj)
    have read := (combination_lookup A' R' N' coeff' j hj).eqTrans
      ((scaled_combination A' R' (tail C' R') factor' j (tail_length C' R')).eqTrans solved)
    have canon := GaussianRationalRowSpan.combination_canonical A' R' N' coeff' j hj
    simpa only [Δ, A', R', N', C', v', factor', coeff', j, factor, coeff, Syn.shift, subst_scaled,
      subst_tail, subst_leading, GaussianRationalReciprocal.subst_reciprocal, GaussianRationalMetric.subst_qnegative]
      using equal_values_of_recode_equal _ _ (read.eqSymm.eqTrans (recode_eq _ canon).eqSymm)
  refine .exI coeff ?_
  simpa [hasCoefficients] using Prf.andI len fits

private theorem tail_null (A v R N C : PTm n)
    (h : Γ ⊢[PRAAx] splitZero A v R N C) (hz : Γ ⊢[PRAAx] leading C ≐ qzero) :
    Γ ⊢[PRAAx] nullRows (transpose A R N) N R (tail C R) := by
  refine .allI (.impI ?_)
  let A' := Syn.shift A
  let v' := Syn.shift v
  let R' := Syn.shift R
  let N' := Syn.shift N
  let C' := Syn.shift C
  let j : PTm (n + 1) := var 0
  let Δ := lt j N' :: Γ.map Fm.shift
  have hs : Γ.map Fm.shift ⊢[PRAAx] splitZero A' v' R' N' C' := by
    simpa [A', v', R', N', C', Fm.shift, Syn.shift, subst_splitZero] using h.shift
  have zs : Γ.map Fm.shift ⊢[PRAAx] leading C' ≐ qzero := by
    simpa [C', Fm.shift, Syn.shift, subst_leading] using hz.shift
  have hj : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
  let y := combinationAt A' R' (tail C' R') j
  have vanish : Δ ⊢[PRAAx] qadd (qmul (leading C') (entry v' j)) y ≐ y :=
    (qadd_congr ((qmul_congr zs.wk (.eqRefl _)).eqTrans (qmul_zero_left _)) (.eqRefl _)).eqTrans
      (qzero_add _ (sum_canonical _ _ _))
  simpa only [Δ, A', R', N', C', j, y, Syn.shift, subst_transpose, subst_tail] using
    (transpose_dot A' R' N' (tail C' R') j hj).eqTrans
      (vanish.eqSymm.eqTrans (split_zero_at A' v' R' N' C' j hs.wk hj))

private theorem zero_vector_from_parts (C R : PTm n)
    (h0 : Γ ⊢[PRAAx] leading C ≐ qzero) (hs : Γ ⊢[PRAAx] zeroVector (tail C R) R) :
    Γ ⊢[PRAAx] zeroVector C (succ R) := by
  refine .allI (.impI ?_)
  let C' := Syn.shift C
  let R' := Syn.shift R
  let i : PTm (n + 1) := var 0
  let Δ := lt i (succ R') :: Γ.map Fm.shift
  have head : Γ.map Fm.shift ⊢[PRAAx] leading C' ≐ qzero := by simpa [C', Fm.shift, Syn.shift] using h0.shift
  have tailZero : Γ.map Fm.shift ⊢[PRAAx] zeroVector (tail C' R') R' := by
    simpa [C', R', Fm.shift, Syn.shift, subst_tail] using hs.shift
  have hi : Δ ⊢[PRAAx] lt i (succ R') := Prf.hyp0
  refine .orE (zero_or_succ i) ?_ ?_
  · exact (recode_congr (entry_congr (.eqRefl _) Prf.hyp0)).eqTrans head.wk.wk
  · have atSucc : (i ≐ succ (pred i)) :: Δ ⊢[PRAAx] i ≐ succ (pred i) := Prf.hyp0
    have earlier : (i ≐ succ (pred i)) :: Δ ⊢[PRAAx] lt (pred i) R' :=
      Order.le_of_lt_succ (lt_congr atSucc (.eqRefl _) hi.wk)
    exact (recode_congr ((entry_congr (.eqRefl _) atSucc).eqTrans (tail_at C' R' (pred i) earlier).eqSymm)).eqTrans
      (zero_vector_at _ _ _ tailZero.wk.wk earlier)

/-- An independent list remains independent when the first new row is outside its span. -/
theorem prepend_rank (A B v R N : PTm n)
    (head : Γ ⊢[PRAAx] firstRow B v N) (rest : Γ ⊢[PRAAx] laterRows A B R N)
    (oldRank : Γ ⊢[PRAAx] rank (transpose A R N) N R ≐ R)
    (outside : Γ ⊢[PRAAx] neg (hasCoefficients A R N v)) :
    Γ ⊢[PRAAx] rank (transpose B (succ R) N) N (succ R) ≐ succ R := by
  let T := transpose B (succ R) N
  refine .orE (lt_or_eq_of_le (rank_bound T N (succ R))) ?_ Prf.hyp0
  let Δ := lt (rank T N (succ R)) (succ R) :: Γ
  let C := GaussianRationalAnnihilatorVector.run T N (succ R)
  have cert := GaussianRationalAnnihilatorVector.returned_certificate (Γ := Δ) T N (succ R)
    (.andI (transpose_shape B (succ R) N) Prf.hyp0)
  have split := child_null_split (Γ := Δ) A B v R N C head.wk rest.wk cert.andE₂.andE₂
  have h0 : Δ ⊢[PRAAx] leading C ≐ qzero := by
    refine .orE (eq_or_ne (leading C) qzero) Prf.hyp0 ?_
    exact .botE _ (.impE outside.wk.wk (member_of_nonzero_leading A v R N C split.wk Prf.hyp0))
  have rem := full_count_null_zero (transpose A R N) N R (tail C R)
    (transpose_shape A R N) oldRank.wk (tail_null A v R N C split h0)
  exact .botE _ (zero_nonzero_absurd C (succ R) (zero_vector_from_parts C R h0 rem) cert.andE₂.andE₁)

theorem actual_prepend_rank_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (firstRow (var 1) (var 2) (var 4) ⟶ laterRows (var 0) (var 1) (var 3) (var 4) ⟶
      rank (transpose (var 0) (var 3) (var 4)) (var 4) (var 3) ≐ var 3 ⟶
      neg (hasCoefficients (var 0) (var 3) (var 4) (var 2)) ⟶
      rank (transpose (var 1) (succ (var 3)) (var 4)) (var 4) (succ (var 3)) ≐ succ (var 3)) :=
  closeUniv 5 (.impI (.impI (.impI (.impI
    (prepend_rank _ _ _ _ _ Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence
