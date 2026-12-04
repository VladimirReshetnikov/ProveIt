import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapComposition

/-!
# The numerical value rows of a presented filling block

The original filling map multiplies the table of marked coordinates.
A supplied left inverse recovers the actual coordinates, and proves
that the value rows retain the entire right kernel and computed rank.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingValueRows

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap subst_rightMap right_map_shape)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapComposition (left_inverse_map_at left_map_preserves_null)
open LeanProofs.IPRA.Analysis.GaussianRationalRightInverseRank (identityCells subst_identityCells)
open LeanProofs.IPRA.Analysis.GaussianRationalRankKernelComparison
  (sameKernel rank_eq_of_same_kernel null_iff_of_row_dots)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (rank)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape rowDot dot_body_at subst_dotData nullRows)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Multiply the presented filling matrix by the marked value coordinates. -/
def valueRows (F X b N k : PTm n) : PTm n := rightMap F X b N k

ipra_subst valueRows [subst_rightMap]

/-- Applying the certified numerical left inverse returns the original marked coordinate. -/
theorem recover_value_at (F Q X b N k i j : PTm n)
    (h : Γ ⊢[PRAAx] identityCells (rightMap Q F N b N) N) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (rightMap Q (valueRows F X b N k) N b k) i j ≐ recode (cell X i j) :=
  left_inverse_map_at F Q X b N k i j h hi hj

private theorem recovered_dot (F Q X b N k l i : PTm n)
    (h : Γ ⊢[PRAAx] identityCells (rightMap Q F N b N) N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rowDot (rightMap Q (valueRows F X b N k) N b k) k l i ≐ rowDot X k l i := by
  unfold rowDot
  refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift k) :: Γ.map Fm.shift
  let F' := Syn.shift F
  let Q' := Syn.shift Q
  let X' := Syn.shift X
  let b' := Syn.shift b
  let N' := Syn.shift N
  let k' := Syn.shift k
  let l' := Syn.shift l
  let i' := Syn.shift i
  have hs : Δ ⊢[PRAAx] identityCells (rightMap Q' F' N' b' N') N' := by
    simpa only [Δ, F', Q', N', b', Fm.shift, Syn.shift, subst_identityCells, subst_rightMap] using h.shift.wk
  have cellEq := recover_value_at (Γ := Δ) F' Q' X' b' N' k' i' (var 0) hs (Order.shift_lt hi).wk Prf.hyp0
  have left := dot_body_at (Γ := Δ) (rightMap Q' (valueRows F' X' b' N' k') N' b' k') l' i' (var 0)
  have right := dot_body_at (Γ := Δ) X' l' i' (var 0)
  simpa only [Δ, F', Q', X', b', N', k', l', i', Syn.shift, subst_rightMap, subst_valueRows, subst_dotData] using
    left.eqTrans ((qmul_congr cellEq (.eqRefl _)).eqTrans ((qmul_recode_left _ _).eqTrans right.eqSymm))

private theorem recovered_null (F Q X b N k l : PTm n) (hi : Γ ⊢[PRAAx] identityCells (rightMap Q F N b N) N)
    (h : Γ ⊢[PRAAx] nullRows (valueRows F X b N k) b k l) :
    Γ ⊢[PRAAx] nullRows X N k l := by
  let Y := rightMap Q (valueRows F X b N k) N b k
  have null := left_map_preserves_null Q (valueRows F X b N k) N b k l h
  refine (null_iff_of_row_dots Y X N k l (.allI (.impI ?_))).iffMp null
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] identityCells (rightMap (Syn.shift Q) (Syn.shift F)
      (Syn.shift N) (Syn.shift b) (Syn.shift N)) (Syn.shift N) := by
    simpa only [Δ, Fm.shift, Syn.shift, subst_identityCells, subst_rightMap] using hi.shift.wk
  simpa only [Δ, Y, Syn.shift, subst_rightMap, subst_valueRows] using
    (recovered_dot (Γ := Δ) (Syn.shift F) (Syn.shift Q) (Syn.shift X) (Syn.shift b) (Syn.shift N)
      (Syn.shift k) (Syn.shift l) (var 0) hs Prf.hyp0)

/-- The marked values and the computed filling rows have the same right kernel. -/
theorem value_rows_same_kernel (F Q X b N k : PTm n)
    (h : Γ ⊢[PRAAx] identityCells (rightMap Q F N b N) N) :
    Γ ⊢[PRAAx] sameKernel (valueRows F X b N k) X b N k := by
  refine .allI ?_
  have hs : Γ.map Fm.shift ⊢[PRAAx] identityCells
      (rightMap (Syn.shift Q) (Syn.shift F) (Syn.shift N) (Syn.shift b) (Syn.shift N)) (Syn.shift N) := by
    simpa only [Fm.shift, Syn.shift, subst_identityCells, subst_rightMap] using h.shift
  change Γ.map Fm.shift ⊢[PRAAx] Fm.iff
    (nullRows (Syn.shift (valueRows F X b N k)) (Syn.shift b) (Syn.shift k) (var 0))
    (nullRows (Syn.shift X) (Syn.shift N) (Syn.shift k) (var 0))
  simp only [Syn.shift, subst_valueRows]
  exact .andI (.impI (recovered_null _ (Syn.shift Q) _ _ _ _ _ hs.wk Prf.hyp0))
    (.impI (left_map_preserves_null _ _ _ _ _ _ Prf.hyp0))

/-- A presented filling left inverse makes the filling value-row rank the original marked rank. -/
theorem value_rows_rank (F Q X b N k : PTm n) (hX : Γ ⊢[PRAAx] shape X N k)
    (h : Γ ⊢[PRAAx] identityCells (rightMap Q F N b N) N) :
    Γ ⊢[PRAAx] rank (valueRows F X b N k) b k ≐ rank X N k :=
  rank_eq_of_same_kernel _ _ _ _ _ (right_map_shape _ _ _ _ _) hX (value_rows_same_kernel F Q X b N k h)

theorem value_rows_rank_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (shape (var 2) (var 4) (var 5) ⟶
      identityCells (rightMap (var 1) (var 0) (var 4) (var 3) (var 4)) (var 4) ⟶
      rank (valueRows (var 0) (var 2) (var 3) (var 4) (var 5)) (var 3) (var 5) ≐
        rank (var 2) (var 4) (var 5)) :=
  closeUniv 6 (.impI (.impI (value_rows_rank _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingValueRows
