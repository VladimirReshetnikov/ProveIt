import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalRealPivotRows
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalGaussianNormSumZero
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugationFiniteOperations
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRowIndependence
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapRank

/-!
# The pullback along a real basis has trivial intersection with its right kernel

The real basis rewrites the conjugate of each pullback entry as the same
row combination evaluated on conjugated coefficients. A right null vector
then gives a sum of Hermitian squares equal to zero.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRealGridPullback

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalConjugation (point subst_point point_congr point_mul)
open GaussianRationalConjugationFiniteOperations (point_sum point_body_at)
open GaussianRationalHorner (canonical canonical_congr)
open GaussianRationalNormSquareTransport (value)
open GaussianRationalRightMapRank (pullback subst_pullback pullback_at)
open GaussianRationalRowElimination (rowDot row_dot_canonical nullRows dot_body_at subst_dotData)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalRowSpan (rowCombination subst_rowCombination combination_lookup combinationAt column_body_at
  subst_columnData vectorDot vector_dot_term combination_zero)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalMonicReduction (subst_singleton)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open TerminalRealPivotRows (realMatrix subst_realMatrix real_matrix_at)
open TerminalGaussianNormSumZero (squaredNormSum squared_norm_body_at entry_zero_of_squared_norm_sum_zero)

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def conjBody : PTm 2 := point (entry (var 1) (var 0))
private def conjVector (v k : PTm n) : PTm n := sequence conjBody k v
ipra_subst conjVector [subst_sequence]

private theorem conj_vector_at (v k i : PTm n) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] entry (conjVector v k) i ≐ point (entry v i) := by
  simpa only [conjVector, conjBody, inst2, subst_point, subst_entry, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one] using sequence_decode conjBody (x := v) hi

private theorem conjugate_dot (W k V l j : PTm n) (real : Γ ⊢[PRAAx] realMatrix W k V)
    (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] point (rowDot (transpose W k V) k l j) ≐ combinationAt W k (conjVector l k) j := by
  unfold rowDot combinationAt
  refine (point_sum _ _ _).eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_)))
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh k) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (sh k) := Prf.hyp0
  have hj' : Δ ⊢[PRAAx] lt (sh j) (sh V) := (Order.shift_lt hj).wk
  have real' : Δ ⊢[PRAAx] realMatrix (sh W) (sh k) (sh V) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_realMatrix] using real.shift.wk
  have input := dot_body_at (Γ := Δ) (transpose (sh W) (sh k) (sh V)) (sh l) (sh j) i
  have matrix := transpose_lookup (sh W) (sh k) (sh V) (sh j) i hj' hi
  have fixed := real_matrix_at (sh W) (sh k) (sh V) i (sh j) real' hi hj'
  have col := column_body_at (Γ := Δ) (sh W) (conjVector (sh l) (sh k)) (sh j) i
  have coef := conj_vector_at (sh l) (sh k) i hi
  have out := (point_congr input).eqTrans ((point_mul _ _).eqTrans
    ((qmul_congr ((point_congr matrix).eqTrans fixed) (.eqRefl _)).eqTrans
      ((qmul_commutative _ _).eqTrans ((qmul_congr coef.eqSymm (.eqRefl _)).eqTrans col.eqSymm))))
  simpa only [Δ, i, sh, Syn.shift, subst_transpose, subst_conjVector, subst_dotData, subst_columnData,
    point_body_at] using out

private theorem conjugate_pullback_at (W k V l j : PTm n) (real : Γ ⊢[PRAAx] realMatrix W k V)
    (hj : Γ ⊢[PRAAx] lt j V) :
    let U := pullback (transpose W k V) V k l
    Γ ⊢[PRAAx] entry (rowCombination W k V (conjVector l k)) j ≐ point (entry U j) := by
  intro U
  exact (combination_lookup W k V (conjVector l k) j hj).eqTrans
    ((conjugate_dot W k V l j real hj).eqSymm.eqTrans (point_congr (pullback_at _ _ _ _ _ hj)).eqSymm)

private theorem norm_sum_eq_dot (W k V l : PTm n) (real : Γ ⊢[PRAAx] realMatrix W k V) :
    let U := pullback (transpose W k V) V k l
    let C := conjVector l k
    Γ ⊢[PRAAx] squaredNormSum U V ≐ vectorDot V (rowCombination W k V C) U := by
  intro U C
  unfold squaredNormSum vectorDot rowDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let W' := Syn.shift W
  let k' := Syn.shift k
  let V' := Syn.shift V
  let l' := Syn.shift l
  let U' := pullback (transpose W' k' V') V' k' l'
  let j : PTm (n+1) := var 0
  let Δ := lt j V' :: Γ.map Fm.shift
  have real' : Δ ⊢[PRAAx] realMatrix W' k' V' := by
    simpa only [Δ, W', k', V', Fm.shift, Syn.shift, subst_realMatrix] using real.shift.wk
  have right := vector_dot_term (Γ := Δ) (rowCombination W' k' V' (conjVector l' k')) U' j
  have e := conjugate_pullback_at W' k' V' l' j real' (Prf.hyp0 : Δ ⊢[PRAAx] lt j V')
  have out : Δ ⊢[PRAAx] value (entry U' j) ≐ _ :=
    (qmul_commutative _ _).eqTrans ((qmul_congr e.eqSymm (.eqRefl _)).eqTrans right.eqSymm)
  simpa only [Δ, W', k', V', l', U', U, C, j, Syn.shift, subst_pullback, subst_transpose, subst_conjVector,
    subst_rowCombination, subst_dotData, subst_singleton, PTm.subst_zero, squared_norm_body_at] using out

/-- A real table's pullback can lie in its right kernel only if all pulled-back coefficients vanish. -/
theorem null_pullback_entry_zero (W k V l j : PTm n) (real : Γ ⊢[PRAAx] realMatrix W k V)
    (nul : Γ ⊢[PRAAx] nullRows W k V (pullback (transpose W k V) V k l)) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] entry (pullback (transpose W k V) V k l) j ≐ GaussianRationalHorner.qzero := by
  let T := transpose W k V
  let U := pullback T V k l
  have normZero := (norm_sum_eq_dot W k V l real).eqTrans (combination_zero W k V (conjVector l k) U nul)
  have len : Γ ⊢[PRAAx] length U ≐ V := sequence_length _ _ _
  have canon : Γ ⊢[PRAAx] canonical (entry U j) :=
    canonical_congr (pullback_at T V k l j hj) (row_dot_canonical T k l j)
  exact entry_zero_of_squared_norm_sum_zero U V j (le_congr (.eqRefl _) len.eqSymm (le_refl _)) hj canon normZero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRealGridPullback
