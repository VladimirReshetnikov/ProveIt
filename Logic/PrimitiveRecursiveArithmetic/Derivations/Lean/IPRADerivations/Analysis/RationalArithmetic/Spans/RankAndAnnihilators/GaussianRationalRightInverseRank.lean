import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapRank
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRankKernelComparison

/-!
# A presented right inverse preserves computed rank

The actual coefficient product of the coordinate map and its presented
inverse is checked against the Gaussian delta entry by entry. The two
right maps then preserve every numerical right-null test. The rank
comparison uses the actual pivot counts on both tables.
-/

namespace LeanProofs.IPRA.Analysis.GaussianRationalRightInverseRank

open_ipra exports
open GaussianRationalRankNullityCriterion (rank reader reader_at)
open GaussianRationalRankKernelComparison (sameKernel rank_eq_of_same_kernel null_iff_of_row_dots)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_shape right_map_dot rank_right_map_le
  pullback subst_pullback pullback_at)
open GaussianRationalRowElimination (shape rowDot subst_rowDot dotBody dotData subst_dotData dot_body_at nullRows)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalMatrixFiniteSums (delta_body_at)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left qmul_recode_right)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianTranslatedNonconstant (recode subst_recode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The bounded entries of row `i` are its identity coordinates. -/
def identityRow (T N i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    recode (cell (Syn.shift T) (Syn.shift i) (var 0)) ≐ delta (Syn.shift i) (var 0))

ipra_subst identityRow [Syn.subst_shift, Syn.shift_subst, subst_recode, subst_cell, subst_delta]

/-- Each bounded entry of the table is the actual Gaussian identity entry. -/
def identityCells (T N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ identityRow (Syn.shift T) (Syn.shift N) (var 0))

ipra_subst identityCells [Syn.subst_shift, Syn.shift_subst, subst_identityRow]

private theorem identity_dot (T N l i : PTm n) (h : Γ ⊢[PRAAx] identityCells T N)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rowDot T N l i ≐ recode (entry l i) := by
  have ident : Γ ⊢[PRAAx] lt i N ⟶ identityRow T N i := by
    simpa only [identityCells, Fm.subst_imp, subst_lt, subst_identityRow, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using h.allE i
  have row : Γ ⊢[PRAAx] identityRow T N i := .impE ident hi
  suffices E : Γ ⊢[PRAAx] rowDot T N l i ≐ GaussianRationalMatrixFiniteSums.deltaSum reader N i l by
    exact E.eqTrans (by simpa only [reader_at] using GaussianRationalMatrixFiniteSums.sum_delta reader N i l hi)
  unfold rowDot GaussianRationalMatrixFiniteSums.deltaSum
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp only [Syn.shift, subst_dotData, subst_pairT]
  let j : PTm (n + 1) := var 0
  let T' := Syn.shift T
  let i' := Syn.shift i
  let l' := Syn.shift l
  let Δ := lt j (Syn.shift N) :: Γ.map Fm.shift
  have deltaEntry : Δ ⊢[PRAAx] recode (cell T' i' j) ≐ delta i' j :=
    Prf.impE row.allOpen.wk Prf.hyp0
  have matchDelta : Δ ⊢[PRAAx] inst2 (GaussianRationalMatrixFiniteSums.deltaBody reader) j (pairT i' l') ≐
      GaussianRationalHorner.qmul (delta i' j) (entry l' j) := by
    simpa only [reader_at] using delta_body_at (Γ := Δ) reader i' j l'
  exact (dot_body_at T' l' i' j).eqTrans ((qmul_recode_left _ _).eqSymm.eqTrans
    ((qmul_congr deltaEntry (.eqRefl _)).eqTrans matchDelta.eqSymm))

/-- A right inverse pulls a column vector back to its original coordinates up to canonical recoding. -/
theorem pullback_right_inverse_at (T U N K l i : PTm n)
    (h : Γ ⊢[PRAAx] identityCells (rightMap T U N K N) N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (pullback T N K (pullback U K N l)) i ≐ recode (entry l i) :=
  (pullback_at T N K (pullback U K N l) i hi).eqTrans
    ((right_map_dot T U N K N l i hi).eqSymm.eqTrans (identity_dot _ _ _ _ h hi))

private theorem dot_of_inverse_pullback (A T U N K l i : PTm n)
    (h : Γ ⊢[PRAAx] identityCells (rightMap T U N K N) N) :
    Γ ⊢[PRAAx] rowDot A N (pullback T N K (pullback U K N l)) i ≐ rowDot A N l i := by
  unfold rowDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp only [Syn.shift, subst_dotData, subst_pullback]
  have hs : Γ.map Fm.shift ⊢[PRAAx] identityCells
      (rightMap (Syn.shift T) (Syn.shift U) (Syn.shift N) (Syn.shift K) (Syn.shift N)) (Syn.shift N) := by
    simpa only [Fm.shift, Syn.shift, subst_identityCells, subst_rightMap] using h.shift
  have entryEq := pullback_right_inverse_at (Syn.shift T) (Syn.shift U) (Syn.shift N)
    (Syn.shift K) (Syn.shift l) (var 0) hs.wk Prf.hyp0
  exact (dot_body_at _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) entryEq).eqTrans
    ((qmul_recode_right _ _).eqTrans (dot_body_at _ _ _ _).eqSymm))

/-- The twice transformed table and the original have identical right-null tests. -/
theorem right_inverse_null_iff (A T U M N K l : PTm n)
    (h : Γ ⊢[PRAAx] identityCells (rightMap T U N K N) N) :
    Γ ⊢[PRAAx] Fm.iff (nullRows (rightMap (rightMap A T M N K) U M K N) M N l)
      (nullRows A M N l) := by
  refine null_iff_of_row_dots _ _ _ _ _ (.allI (.impI ?_))
  simp only [Syn.shift, subst_rightMap]
  let A' := Syn.shift A
  let T' := Syn.shift T
  let U' := Syn.shift U
  let M' := Syn.shift M
  let N' := Syn.shift N
  let K' := Syn.shift K
  let l' := Syn.shift l
  let i : PTm (n + 1) := var 0
  let Δ := lt i M' :: Γ.map Fm.shift
  have hs : Γ.map Fm.shift ⊢[PRAAx] identityCells (rightMap T' U' N' K' N') N' := by
    simpa only [Fm.shift, Syn.shift, subst_identityCells, subst_rightMap, T', U', N', K'] using h.shift
  have hi : Δ ⊢[PRAAx] lt i M' := Prf.hyp0
  exact (right_map_dot (rightMap A' T' M' N' K') U' M' K' N' l' i hi).eqTrans
    ((right_map_dot A' T' M' N' K' (pullback U' K' N' l') i hi).eqTrans
      (dot_of_inverse_pullback A' T' U' N' K' l' i hs.wk))

/-- An actual right coordinate map with a certified right inverse preserves computed rank. -/
theorem rank_right_map_eq_of_right_inverse (A T U M N K : PTm n)
    (hA : Γ ⊢[PRAAx] shape A M N)
    (h : Γ ⊢[PRAAx] identityCells (rightMap T U N K N) N) :
    Γ ⊢[PRAAx] rank (rightMap A T M N K) M K ≐ rank A M N := by
  let B := rightMap A T M N K
  let C := rightMap B U M K N
  have kernels : Γ ⊢[PRAAx] sameKernel C A M M N := by
    refine .allI ?_
    simp only [C, B, Syn.shift, subst_rightMap]
    have hs : Γ.map Fm.shift ⊢[PRAAx] identityCells
        (rightMap (Syn.shift T) (Syn.shift U) (Syn.shift N) (Syn.shift K) (Syn.shift N)) (Syn.shift N) := by
      simpa only [Fm.shift, Syn.shift, subst_identityCells, subst_rightMap] using h.shift
    exact right_inverse_null_iff (Syn.shift A) (Syn.shift T) (Syn.shift U) (Syn.shift M)
      (Syn.shift N) (Syn.shift K) (var 0) hs
  have restored := rank_eq_of_same_kernel C A M M N (right_map_shape B U M K N) hA kernels
  have backwards := rank_right_map_le (Γ := Γ) B U M K N (right_map_shape A T M N K)
  exact le_antisymm (rank_right_map_le A T M N K hA) (le_congr restored (.eqRefl _) backwards)

end LeanProofs.IPRA.Analysis.GaussianRationalRightInverseRank
