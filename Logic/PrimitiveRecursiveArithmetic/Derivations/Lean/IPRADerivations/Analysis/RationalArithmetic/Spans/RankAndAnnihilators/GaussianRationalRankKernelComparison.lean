import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalPivotRowBasis
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalSpanRankBound

/-!
# Compare computed ranks by their right kernels

The reduced pivot table replaces the presentation on the right of a kernel
inclusion by one with exactly its computed rank as the row count.
-/

namespace LeanProofs.IPRA.Analysis.GaussianRationalRankKernelComparison

open_ipra exports
open GaussianRationalHorner (qzero)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRowElimination (shape subst_shape rowDot nullRows)
open GaussianRationalSpanRankBound (nullInclusion rank_le_of_null_inclusion)
open GaussianRationalPivotRowBasis (pivotRows subst_pivotRows pivot_rows_null_iff)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The two tables with the same column count annihilate the same codes. -/
def sameKernel (A B M R N : PTm n) : Fm PTm n :=
  .all (Fm.iff (nullRows (Syn.shift A) (Syn.shift M) (Syn.shift N) (var 0))
    (nullRows (Syn.shift B) (Syn.shift R) (Syn.shift N) (var 0)))

/-- Inclusion of right kernels reverses the inequality of the computed ranks. -/
theorem rank_le_rank_of_null_inclusion (A B M R N : PTm n)
    (hA : Γ ⊢[PRAAx] shape A M N) (hB : Γ ⊢[PRAAx] shape B R N)
    (h : Γ ⊢[PRAAx] nullInclusion A B M R N) :
    Γ ⊢[PRAAx] le (rank A M N) (rank B R N) := by
  refine rank_le_of_null_inclusion A (pivotRows B R N) M (rank B R N) N hA (.allI (.impI ?_))
  simp only [Syn.shift, subst_pivotRows, subst_rank]
  have hs : Γ.map Fm.shift ⊢[PRAAx] shape (Syn.shift B) (Syn.shift R) (Syn.shift N) := by
    simpa only [Fm.shift, Syn.shift, subst_shape] using hB.shift
  have reduced := (pivot_rows_null_iff (Syn.shift B) (Syn.shift R) (Syn.shift N) (var 0) hs.wk).iffMp
    Prf.hyp0
  exact .impE h.allOpen.wk reduced

/-- Equal right kernels imply equal computed Gaussian ranks. -/
theorem rank_eq_of_same_kernel (A B M R N : PTm n)
    (hA : Γ ⊢[PRAAx] shape A M N) (hB : Γ ⊢[PRAAx] shape B R N)
    (h : Γ ⊢[PRAAx] sameKernel A B M R N) :
    Γ ⊢[PRAAx] rank A M N ≐ rank B R N :=
  le_antisymm
    (rank_le_rank_of_null_inclusion A B M R N hA hB (.allI (.impI (h.allOpen.wk.iffMpr Prf.hyp0))))
    (rank_le_rank_of_null_inclusion B A R M N hB hA (.allI (.impI (h.allOpen.wk.iffMp Prf.hyp0))))

/-- Every bounded row has the same dot product with the supplied vector. -/
def rowDotsAgree (A B M N l : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶
    rowDot (Syn.shift A) (Syn.shift N) (Syn.shift l) (var 0) ≐
      rowDot (Syn.shift B) (Syn.shift N) (Syn.shift l) (var 0))

/-- Rowwise dot equality transports the finite right-null test in both directions. -/
theorem null_iff_of_row_dots (A B M N l : PTm n) (h : Γ ⊢[PRAAx] rowDotsAgree A B M N l) :
    Γ ⊢[PRAAx] Fm.iff (nullRows A M N l) (nullRows B M N l) := by
  refine .andI (.impI (.allI (.impI ?_))) (.impI (.allI (.impI ?_)))
  · have a : nullRows A M N l :: Γ ⊢[PRAAx] nullRows A M N l := Prf.hyp0
    exact (Prf.impE h.wk.allOpen.wk Prf.hyp0).eqSymm.eqTrans (Prf.impE a.allOpen.wk Prf.hyp0)
  · have b : nullRows B M N l :: Γ ⊢[PRAAx] nullRows B M N l := Prf.hyp0
    exact (Prf.impE h.wk.allOpen.wk Prf.hyp0).eqTrans (Prf.impE b.allOpen.wk Prf.hyp0)

end LeanProofs.IPRA.Analysis.GaussianRationalRankKernelComparison
