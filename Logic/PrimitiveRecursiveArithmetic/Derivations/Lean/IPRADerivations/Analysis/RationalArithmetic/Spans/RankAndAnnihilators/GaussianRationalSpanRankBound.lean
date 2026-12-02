import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRankRowBound
import IPRADerivations.Analysis.RationalArithmetic.Spans.Pivoting.GaussianRationalPivotColumnRestriction
import IPRADerivations.Analysis.RationalArithmetic.Spans.Membership.GaussianRationalOriginalSpanMembership

/-!
# A given spanning table bounds the computed rank

Restrict the spanning table to the computed pivot columns of the
original table. If those columns outnumber the spanning rows, this
restriction has a nonzero null vector. Its zero extension annihilates
the spanning rows and therefore the original rows. The delta entries
in the reduced pivot columns force every retained coordinate to be
zero, contradicting the checked null-vector certificate.
-/

namespace LeanProofs.IPRA.Analysis.GaussianRationalSpanRankBound

open_ipra exports
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qzero)
open GaussianRationalPivotColumnRestriction (retainedCount retainedColumn retained_count retained_column_marked
  restrictColumns restricted_shape subst_restrictColumns scatter subst_scatter scatter_unmarked scatter_retained restricted_dot)
open GaussianRationalPivotHistoryCount (marked_zero)
open GaussianRationalRankNullityCriterion (rank finalHistory subst_finalHistory finalMatrix subst_finalMatrix reader reader_at
  marked_cell tag_row_bound zeroVector zero_nonzero_absurd)
open GaussianRationalRowElimination (shape rowDot nullRows subst_nullRows null_at dotBody dotData subst_dotData dot_body_at)
open GaussianRationalRowSpan (vectorDot vector_dot_term)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianSuperellipticSubspaceFromSpan (hasCoefficients subst_hasCoefficients span_dot_zero)
open GaussianTranslatedNonconstant (recode recode_congr)
open GaussianRationalFreeColumnVector (pivotRow subst_pivotRow)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (sel_spec)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Each actual row of the original table has a coefficient vector in the spanning rows. -/
def rowsInSpan (A B M R N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶
    hasCoefficients (Syn.shift B) (Syn.shift R) (Syn.shift N) (entry (Syn.shift A) (var 0)))

ipra_subst rowsInSpan [subst_hasCoefficients, subst_entry, Syn.subst_shift, Syn.shift_subst]

theorem rows_in_span_at (A B M R N i : PTm n) (h : Γ ⊢[PRAAx] rowsInSpan A B M R N)
    (hi : Γ ⊢[PRAAx] lt i M) : Γ ⊢[PRAAx] hasCoefficients B R N (entry A i) := by
  have rule : Γ ⊢[PRAAx] lt i M ⟶ hasCoefficients B R N (entry A i) := by simpa [rowsInSpan] using h.allE i
  exact .impE rule hi

private theorem row_dot_as_vector_dot (A N C i : PTm n) :
    Γ ⊢[PRAAx] rowDot A N C i ≐ vectorDot N (entry A i) C := by
  unfold vectorDot rowDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let A' := Syn.shift A
  let N' := Syn.shift N
  let C' := Syn.shift C
  let i' := Syn.shift i
  let j : PTm (n + 1) := var 0
  let Δ := lt j N' :: Γ.map Fm.shift
  have original := dot_body_at (Γ := Δ) A' C' i' j
  have vector := vector_dot_term (Γ := Δ) (entry A' i') C' j
  simpa only [Δ, A', N', C', i', j, cell, Syn.shift, subst_dotData, subst_entry,
    GaussianRationalMonicReduction.subst_singleton, ConciseIPRA.PTm.subst_zero] using original.eqTrans vector.eqSymm

/-- Every vector annihilating the spanning rows annihilates the original rows. -/
theorem null_of_rows_in_span (A B M R N C : PTm n)
    (h : Γ ⊢[PRAAx] rowsInSpan A B M R N) (null : Γ ⊢[PRAAx] nullRows B R N C) :
    Γ ⊢[PRAAx] nullRows A M N C := by
  refine .allI (.impI ?_)
  let A' := Syn.shift A
  let B' := Syn.shift B
  let M' := Syn.shift M
  let R' := Syn.shift R
  let N' := Syn.shift N
  let C' := Syn.shift C
  let i : PTm (n + 1) := var 0
  let Δ := lt i M' :: Γ.map Fm.shift
  have ws : Γ.map Fm.shift ⊢[PRAAx] rowsInSpan A' B' M' R' N' := by
    simpa only [A', B', M', R', N', Fm.shift, Syn.shift, subst_rowsInSpan] using h.shift
  have ns : Γ.map Fm.shift ⊢[PRAAx] nullRows B' R' N' C' := by
    simpa only [B', R', N', C', Fm.shift, Syn.shift, subst_nullRows] using null.shift
  have wi := rows_in_span_at (Γ := Δ) A' B' M' R' N' i ws.wk Prf.hyp0
  exact (row_dot_as_vector_dot A' N' C' i).eqTrans (span_dot_zero B' R' N' (entry A' i) C' wi ns.wk)

private theorem null_scatter (B R N H C : PTm n)
    (h : Γ ⊢[PRAAx] nullRows (restrictColumns B R N H) R (retainedCount H N) C) :
    Γ ⊢[PRAAx] nullRows B R N (scatter H N C) := by
  refine .allI (.impI ?_)
  let B' := Syn.shift B
  let R' := Syn.shift R
  let N' := Syn.shift N
  let H' := Syn.shift H
  let C' := Syn.shift C
  let i : PTm (n + 1) := var 0
  let Δ := lt i R' :: Γ.map Fm.shift
  have hs : Γ.map Fm.shift ⊢[PRAAx] nullRows (restrictColumns B' R' N' H') R' (retainedCount H' N') C' := by
    simpa only [B', R', N', H', C', Fm.shift, Syn.shift, subst_nullRows, subst_restrictColumns, subst_ap2]
      using h.shift
  have zi := null_at (Γ := Δ) (restrictColumns B' R' N' H') R' (retainedCount H' N') C' i hs.wk Prf.hyp0
  simpa only [Δ, B', R', N', H', C', i, Syn.shift, subst_scatter] using
    (restricted_dot B' R' N' H' C' i Prf.hyp0).eqSymm.eqTrans zi

private theorem pivot_dot_scatter (A M N C j : PTm n) (hA : Γ ⊢[PRAAx] shape A M N)
    (hj : Γ ⊢[PRAAx] lt j N) (mark : Γ ⊢[PRAAx] neg (entry (finalHistory A M N) j ≐ zero)) :
    Γ ⊢[PRAAx] rowDot (finalMatrix A M N) N (scatter (finalHistory A M N) N C) (pivotRow (finalHistory A M N) j) ≐
      recode (entry (scatter (finalHistory A M N) N C) j) := by
  let H := finalHistory A M N
  let L := scatter H N C
  have aligned : Γ ⊢[PRAAx] rowDot (finalMatrix A M N) N L (pivotRow H j) ≐ GaussianRationalMatrixFiniteSums.deltaSum reader N j L := by
    unfold rowDot GaussianRationalMatrixFiniteSums.deltaSum
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let A' := Syn.shift A
    let M' := Syn.shift M
    let N' := Syn.shift N
    let C' := Syn.shift C
    let j' := Syn.shift j
    let k : PTm (n + 1) := var 0
    let Δ := lt k N' :: Γ.map Fm.shift
    let H' := finalHistory A' M' N'
    let E' := finalMatrix A' M' N'
    let L' := scatter H' N' C'
    let r := pivotRow H' j'
    have hs : Γ.map Fm.shift ⊢[PRAAx] shape A' M' N' := by
      simpa [A', M', N', Fm.shift, Syn.shift] using hA.shift
    have ms : Γ.map Fm.shift ⊢[PRAAx] neg (entry H' j' ≐ zero) := by
      simpa only [H', A', M', N', j', Fm.shift, Syn.shift, Fm.subst_imp, Fm.subst_eq, Fm.subst_bot,
        subst_neg, subst_finalHistory, subst_entry, ConciseIPRA.PTm.subst_zero] using mark.shift
    have original := dot_body_at (Γ := Δ) E' L' r k
    have delta := GaussianRationalMatrixFiniteSums.delta_body_at (Γ := Δ) reader j' k L'
    rw [reader_at] at delta
    have read : Δ ⊢[PRAAx] inst2 dotBody k (dotData E' L' r) ≐ inst2 (GaussianRationalMatrixFiniteSums.deltaBody reader) k (pairT j' L') := by
      refine .orE (eq_or_ne (entry H' k) zero) ?_ ?_
      · have z := scatter_unmarked H' N' C' k (Prf.hyp1 : _ :: Δ ⊢[PRAAx] lt k N')
          (marked_zero H' k Prf.hyp0)
        have productZero := (qmul_congr (.eqRefl (cell E' r k)) z).eqTrans (qmul_zero_right _)
        exact (original.wk.eqTrans productZero).eqTrans (delta.wk.eqTrans
          ((qmul_congr (.eqRefl _) z).eqTrans (qmul_zero_right _))).eqSymm
      · have atPivot := marked_cell A' M' N' j' k hs.wk.wk (Order.shift_lt hj).wk.wk
          (Prf.hyp1 : _ :: Δ ⊢[PRAAx] lt k N') ms.wk.wk Prf.hyp0
        exact original.wk.eqTrans ((qmul_recode_left _ _).eqSymm.eqTrans
          ((qmul_congr atPivot (.eqRefl _)).eqTrans delta.wk.eqSymm))
    simpa only [Δ, H, L, A', M', N', C', j', k, H', E', L', r, Syn.shift, subst_dotData, subst_pairT,
      subst_finalMatrix, subst_finalHistory, subst_pivotRow, subst_scatter] using read
  exact aligned.eqTrans (by simpa only [reader_at] using GaussianRationalMatrixFiniteSums.sum_delta (Γ := Γ) reader N j L hj)

private theorem retained_zero (A M N C : PTm n) (hA : Γ ⊢[PRAAx] shape A M N)
    (h : Γ ⊢[PRAAx] nullRows A M N (scatter (finalHistory A M N) N C)) :
    Γ ⊢[PRAAx] zeroVector C (retainedCount (finalHistory A M N) N) := by
  refine .allI (.impI ?_)
  let A' := Syn.shift A
  let M' := Syn.shift M
  let N' := Syn.shift N
  let C' := Syn.shift C
  let k : PTm (n + 1) := var 0
  let H' := finalHistory A' M' N'
  let E' := finalMatrix A' M' N'
  let L' := scatter H' N' C'
  let j := retainedColumn H' N' k
  let r := pivotRow H' j
  let Δ := lt k (retainedCount H' N') :: Γ.map Fm.shift
  have hs : Γ.map Fm.shift ⊢[PRAAx] shape A' M' N' := by
    simpa [A', M', N', Fm.shift, Syn.shift] using hA.shift
  have ns : Γ.map Fm.shift ⊢[PRAAx] nullRows A' M' N' L' := by
    simpa only [A', M', N', C', H', L', Fm.shift, Syn.shift, subst_nullRows, subst_scatter, subst_finalHistory] using h.shift
  have hk : Δ ⊢[PRAAx] lt k (retainedCount H' N') := Prf.hyp0
  have hj : Δ ⊢[PRAAx] lt j N' := (sel_spec GaussianRationalPivotHistoryCount.markedBody hk).andE₁
  have mark := retained_column_marked H' N' k hk
  have reduced : Δ ⊢[PRAAx] nullRows E' M' N' L' :=
    (GaussianRationalEliminationLoop.final_null_equivalence A' M' N' L' hs.wk).iffMp ns.wk
  have vanished := null_at E' M' N' L' r reduced (tag_row_bound A' M' N' j hj mark)
  have actual := (recode_congr (scatter_retained H' N' C' k hk)).eqSymm.eqTrans
    ((pivot_dot_scatter A' M' N' C' j hs.wk hj mark).eqSymm.eqTrans vanished)
  simpa only [Δ, A', M', N', C', k, H', Syn.shift, subst_ap2, subst_finalHistory] using actual

/-- Every right null vector of `B` is a right null vector of `A`. -/
def nullInclusion (A B M R N : PTm n) : Fm PTm n :=
  .all (nullRows (Syn.shift B) (Syn.shift R) (Syn.shift N) (var 0) ⟶
    nullRows (Syn.shift A) (Syn.shift M) (Syn.shift N) (var 0))

/-- Kernel inclusion gives a computed rank bound by the row count of the other table. -/
theorem rank_le_of_null_inclusion (A B M R N : PTm n)
    (hA : Γ ⊢[PRAAx] shape A M N) (hNull : Γ ⊢[PRAAx] nullInclusion A B M R N) :
    Γ ⊢[PRAAx] le (rank A M N) R := by
  refine .orE (lt_or_le R (rank A M N)) ?_ Prf.hyp0
  let Δ := lt R (rank A M N) :: Γ
  let H := finalHistory A M N
  let K := retainedCount H N
  let T := restrictColumns B R N H
  let C := GaussianRationalAnnihilatorVector.run T R K
  have more : Δ ⊢[PRAAx] lt R K := lt_congr (.eqRefl _) (retained_count H N).eqSymm Prf.hyp0
  have deficit := le_trans (Order.succ_le_succ (GaussianRationalRankRowBound.rank_le_rows (Γ := Δ) T R K)) more
  have cert := GaussianRationalAnnihilatorVector.returned_certificate (Γ := Δ) T R K
    (.andI (restricted_shape B R N H) deficit)
  have nullB := null_scatter B R N H C cert.andE₂.andE₂
  have rule : Δ ⊢[PRAAx] nullRows B R N (scatter H N C) ⟶ nullRows A M N (scatter H N C) := by
    simpa only [nullInclusion, Fm.subst_imp, subst_nullRows, Syn.subst_inst_shift, Syn.subst_var,
      Syn.inst_zero] using hNull.wk.allE (scatter H N C)
  have nullA := Prf.impE rule nullB
  exact .botE _ (zero_nonzero_absurd C K (retained_zero A M N C hA.wk nullA) cert.andE₂.andE₁)

/-- If every row is in the span of an R-row table, the computed rank is at most R. -/
theorem rank_le_spanning_rows (A B M R N : PTm n)
    (hA : Γ ⊢[PRAAx] shape A M N) (hSpan : Γ ⊢[PRAAx] rowsInSpan A B M R N) :
    Γ ⊢[PRAAx] le (rank A M N) R := by
  refine rank_le_of_null_inclusion A B M R N hA (.allI (.impI ?_))
  have hs : Γ.map Fm.shift ⊢[PRAAx]
      rowsInSpan (Syn.shift A) (Syn.shift B) (Syn.shift M) (Syn.shift R) (Syn.shift N) := by
    simpa only [Fm.shift, Syn.shift, subst_rowsInSpan] using hSpan.shift
  exact null_of_rows_in_span (Syn.shift A) (Syn.shift B) (Syn.shift M) (Syn.shift R)
    (Syn.shift N) (var 0) hs.wk Prf.hyp0

/-- Exact acceptance of every row by the computed span-membership test supplies the rank bound. -/
theorem rank_le_spanning_rows_of_tests (A B M R N : PTm n)
    (hA : Γ ⊢[PRAAx] shape A M N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      GaussianRationalOriginalSpanMembership.test (Syn.shift B) (Syn.shift R) (Syn.shift N)
        (entry (Syn.shift A) (var 0)) ≐ one)) :
    Γ ⊢[PRAAx] le (rank A M N) R :=
  rank_le_spanning_rows A B M R N hA (.allI (.impI
    (GaussianRationalOriginalSpanMembership.accepted_hasCoefficients (Syn.shift B) (Syn.shift R)
      (Syn.shift N) (entry (Syn.shift A) (var 0)) (.impE h.allOpen.wk Prf.hyp0))))

theorem actual_rank_le_spanning_rows_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (shape (var 0) (var 2) (var 4) ⟶ rowsInSpan (var 0) (var 1) (var 2) (var 3) (var 4) ⟶
      le (rank (var 0) (var 2) (var 4)) (var 3)) :=
  closeUniv 5 (.impI (.impI (rank_le_spanning_rows _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.Analysis.GaussianRationalSpanRankBound
