import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalPivotRowBasis
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation

/-!
# Realness along the actual Gaussian elimination

A table fixed by scalar conjugation remains real along the bounded stages of
Gaussian elimination. In particular its computed table of pivot rows is real.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRealPivotRows

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point subst_point point_congr point_mul point_sub point_one point_canonical)
open GaussianRationalEliminationLoop (matrix subst_matrix history matrix_zero matrix_succ matrix_shape)
open GaussianRationalHorner (qmul canonical_congr)
open GaussianRationalPivotSearch
  (next flag flag_cases selected selected_input next_failure next_success)
open GaussianRationalRankNullityCriterion (rank subst_rank finalMatrix finalHistory)
open GaussianRationalPivotRowBasis (pivotRows subst_pivotRows row_index_bound pivot_rows_lookup)
open GaussianRationalReciprocal (qone reciprocal_canonical)
open GaussianRationalRowElimination
  (shape eliminate output_lookup pivot inverse normalizedPivot pivot_inverse other_row same_row)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalMetric (qsub)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianReciprocalHorner (qmul_one_right qmul_associative)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def realRow (A N i : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ point (cell (Syn.shift A) (Syn.shift i) (var 0)) ≐
    cell (Syn.shift A) (Syn.shift i) (var 0))

ipra_subst realRow [subst_point, subst_cell, Syn.subst_shift, Syn.shift_subst]

/-- Every live cell in a rectangular table is fixed by Gaussian conjugation. -/
def realMatrix (A R N : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift R) ⟶ realRow (Syn.shift A) (Syn.shift N) (var 0))

ipra_subst realMatrix [subst_realRow, Syn.subst_shift, Syn.shift_subst]

/-- Read the realness assertion at a selected live cell. -/
theorem real_matrix_at (A R N i j : PTm n) (h : Γ ⊢[PRAAx] realMatrix A R N)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] point (cell A i j) ≐ cell A i j := by
  have row : Γ ⊢[PRAAx] lt i R ⟶ realRow A N i := by
    simpa only [realMatrix, Fm.subst_imp, subst_lt, subst_realRow, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using h.allE i
  have coord : Γ ⊢[PRAAx] lt j N ⟶ point (cell A i j) ≐ cell A i j := by
    simpa only [realRow, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_point, subst_cell,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using (Prf.impE row hi).allE j
  exact .impE coord hj

private theorem real_matrix_congr {A B R N : PTm n} (e : Γ ⊢[PRAAx] A ≐ B)
    (real : Γ ⊢[PRAAx] realMatrix A R N) : Γ ⊢[PRAAx] realMatrix B R N := by
  let P : Fm PTm (n+1) := realMatrix (var 0) (Syn.shift R) (Syn.shift N)
  ipra_simpa_inst [P, subst_realMatrix] using Prf.eqSubst1 P e (by
    ipra_simpa_inst [P, subst_realMatrix] using real)

private theorem inverse_real (A i p : PTm n) (fix : Γ ⊢[PRAAx] point (cell A i p) ≐ cell A i p)
    (nonzero : Γ ⊢[PRAAx] neg (pivot A i p ≐ GaussianRationalHorner.qzero)) :
    Γ ⊢[PRAAx] point (inverse A i p) ≐ inverse A i p := by
  let a := pivot A i p
  let b := inverse A i p
  have recoded := recode_eq (cell A i p) (canonical_congr fix.eqSymm (point_canonical _))
  have ac : Γ ⊢[PRAAx] point a ≐ a := (point_congr recoded).eqTrans (fix.eqTrans recoded.eqSymm)
  have ab : Γ ⊢[PRAAx] qmul a b ≐ qone := pivot_inverse A i p nonzero
  have ba := (qmul_commutative b a).eqTrans ab
  have ab' := (qmul_congr ac.eqSymm (.eqRefl (point b))).eqTrans
    ((point_mul a b).eqSymm.eqTrans ((point_congr ab).eqTrans point_one))
  have cancel : Γ ⊢[PRAAx] qmul b (qmul a (point b)) ≐ point b :=
    (qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr ba (.eqRefl _)).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_one_right _ (point_canonical b))))
  exact cancel.eqSymm.eqTrans ((qmul_congr (.eqRefl _) ab').eqTrans (qmul_one_right _ (reciprocal_canonical a)))

private theorem elimination_cell_real (A R N i p a j : PTm n)
    (real : Γ ⊢[PRAAx] realMatrix A R N) (hi : Γ ⊢[PRAAx] lt i R) (hp : Γ ⊢[PRAAx] lt p N)
    (ha : Γ ⊢[PRAAx] lt a R) (hj : Γ ⊢[PRAAx] lt j N)
    (nz : Γ ⊢[PRAAx] neg (pivot A i p ≐ GaussianRationalHorner.qzero)) :
    Γ ⊢[PRAAx] point (cell (eliminate A R N i p) a j) ≐ cell (eliminate A R N i p) a j := by
  have iv := inverse_real A i p (real_matrix_at A R N i p real hi hp) nz
  have cut := real_matrix_at A R N i j real hi hj
  have normalized : Γ ⊢[PRAAx] point (normalizedPivot A i p j) ≐ normalizedPivot A i p j :=
    (point_mul _ _).eqTrans (qmul_congr iv cut)
  have before := output_lookup A R N i p a j ha hj
  refine .orE (eq_or_ne a i) ?_ ?_
  · have same : (a ≐ i) :: Γ ⊢[PRAAx] GaussianRationalRowElimination.entryValue A i p a j ≐ normalizedPivot A i p j :=
      sel_one (eqb_of_eq Prf.hyp0)
    have after := before.wk.eqTrans same
    exact (point_congr after).eqTrans (normalized.wk.eqTrans after.eqSymm)
  · let Δ := neg (a ≐ i) :: Γ
    have diff := other_row (Γ := Δ) A i p a j Prf.hyp0
    have after := before.wk.eqTrans diff
    have mul := (point_mul (Γ := Δ) (cell A a p) (normalizedPivot A i p j)).eqTrans
      (qmul_congr (real_matrix_at A R N a p real ha hp).wk normalized.wk)
    have sub := (point_sub (Γ := Δ) _ _).eqTrans (qsub_congr (real_matrix_at A R N a j real ha hj).wk mul)
    exact (point_congr after).eqTrans (sub.eqTrans after.eqSymm)

private theorem eliminate_real (A R N i p : PTm n) (real : Γ ⊢[PRAAx] realMatrix A R N)
    (hi : Γ ⊢[PRAAx] lt i R) (hp : Γ ⊢[PRAAx] lt p N)
    (nz : Γ ⊢[PRAAx] neg (pivot A i p ≐ GaussianRationalHorner.qzero)) :
    Γ ⊢[PRAAx] realMatrix (eliminate A R N i p) R N := by
  unfold realMatrix realRow
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let a : PTm (n+1+1) := var (Fin.succ 0)
  let j : PTm (n+1+1) := var 0
  let Δ := lt j (sh N) :: (lt (var 0) (Syn.shift R) :: Γ.map Fm.shift).map Fm.shift
  have ha : Δ ⊢[PRAAx] lt a (sh R) :=
    (Order.shift_lt (Prf.hyp0 : (lt (var 0) (Syn.shift R) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (Syn.shift R))).wk
  have hj : Δ ⊢[PRAAx] lt j (sh N) := Prf.hyp0
  have real' : Δ ⊢[PRAAx] realMatrix (sh A) (sh R) (sh N) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_realMatrix] using real.shift.wk.shift.wk
  have nz' : Δ ⊢[PRAAx] neg (pivot (sh A) (sh i) (sh p) ≐ GaussianRationalHorner.qzero) := by
    simpa only [Δ, sh, Fm.shift, neg, Fm.subst_imp, Fm.subst_eq, Fm.subst_bot, Syn.shift, GaussianRationalRowElimination.subst_pivot,
      GaussianRationalHorner.subst_qzero] using nz.shift.wk.shift.wk
  have h := elimination_cell_real (Γ := Δ) (sh A) (sh R) (sh N) (sh i) (sh p) a j real'
    (Order.shift_lt (Order.shift_lt hi).wk).wk (Order.shift_lt (Order.shift_lt hp).wk).wk ha hj nz'
  simpa only [Δ, sh, a, j, Syn.shift, Syn.subst_var, subst_point, subst_cell,
    GaussianRationalRowElimination.subst_eliminate] using h

private theorem next_real (A R N H c p : PTm n) (real : Γ ⊢[PRAAx] realMatrix A R N)
    (hA : Γ ⊢[PRAAx] shape A R N) (hp : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] realMatrix (next A R N H c p) R N := by
  refine .orE (flag_cases A R H c p) ?_ ?_
  · exact real_matrix_congr (next_failure A R N H c p Prf.hyp0).eqSymm real.wk
  · have input := selected_input A R N H c p hA.wk hp.wk Prf.hyp0
    exact real_matrix_congr (next_success A R N H c p Prf.hyp0).eqSymm
      (eliminate_real A R N (selected A R H c p) p real.wk input.andE₂.andE₁ hp.wk input.andE₂.andE₂.andE₂)

private def realSyntax (A R N : PTm n) : BFm n := .all R
  (.all (Syn.shift N) (.eq (point (cell (Syn.shift (Syn.shift A)) (var 1) (var 0)))
    (cell (Syn.shift (Syn.shift A)) (var 1) (var 0))))

private theorem real_formula (A R N : PTm n) : formula (realSyntax A R N) = realMatrix A R N := rfl

private theorem matrix_real (A R N c : PTm n) (real : Γ ⊢[PRAAx] realMatrix A R N)
    (hA : Γ ⊢[PRAAx] shape A R N) (hc : Γ ⊢[PRAAx] le c N) :
    Γ ⊢[PRAAx] realMatrix (matrix A R N c) R N := by
  let S : BFm (n+1) := .imp (.le (var 0) (Syn.shift N))
    (realSyntax (matrix (Syn.shift A) (Syn.shift R) (Syn.shift N) (var 0)) (Syn.shift R) (Syn.shift N))
  have all : Γ ⊢[PRAAx] .all (formula S) := by
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S, BFm.le, formula, real_formula, Fm.subst_imp, Fm.subst_eq, PTm.subst_monus, PTm.subst_zero, subst_realMatrix, subst_matrix,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact .impI (real_matrix_congr (matrix_zero A R N).eqSymm.wk real.wk)
    · simp only [S, BFm.le, formula, real_formula, Fm.subst_imp, Fm.subst_eq, PTm.subst_monus, PTm.subst_zero, subst_realMatrix, subst_matrix,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let A' := Syn.shift A
      let R' := Syn.shift R
      let N' := Syn.shift N
      let c' : PTm (n+1) := var 0
      have hA' : Γ.map Fm.shift ⊢[PRAAx] shape A' R' N' := by
        simpa only [A', R', N', Fm.shift, Syn.shift, GaussianRationalRowElimination.subst_shape] using hA.shift
      let Δ := lt c' N' :: (le c' N' ⟶ realMatrix (matrix A' R' N' c') R' N') :: Γ.map Fm.shift
      have ltC : Δ ⊢[PRAAx] lt c' N' := Prf.hyp0
      have prior : Δ ⊢[PRAAx] realMatrix (matrix A' R' N' c') R' N' :=
        Prf.impE Prf.hyp1 (le_of_lt ltC)
      exact real_matrix_congr (matrix_succ A' R' N' c').eqSymm
        (next_real (matrix A' R' N' c') R' N' (history A' R' N' c') c' c'
          prior (matrix_shape A' R' N' c' hA'.wk.wk) ltC)
  have fact : Γ ⊢[PRAAx] le c N ⟶ realMatrix (matrix A R N c) R N := by
    simpa only [S, BFm.le, formula, real_formula, le, Fm.subst_imp, Fm.subst_eq, PTm.subst_monus, PTm.subst_zero, subst_realMatrix, subst_matrix,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE c
  exact .impE fact hc

/-- Every entry of the exact final elimination matrix is real. -/
theorem final_matrix_real (A R N : PTm n) (real : Γ ⊢[PRAAx] realMatrix A R N)
    (hA : Γ ⊢[PRAAx] shape A R N) : Γ ⊢[PRAAx] realMatrix (finalMatrix A R N) R N :=
  matrix_real A R N N real hA (le_refl N)

/-- Retained rows of the exact elimination matrix inherit the original matrix's realness. -/
theorem pivot_rows_real (A R N : PTm n) (real : Γ ⊢[PRAAx] realMatrix A R N)
    (hA : Γ ⊢[PRAAx] shape A R N) : Γ ⊢[PRAAx] realMatrix (pivotRows A R N) (rank A R N) N := by
  unfold realMatrix realRow
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let i : PTm (n+1+1) := var (Fin.succ 0)
  let j : PTm (n+1+1) := var 0
  let Δ := lt j (sh N) :: (lt (var 0) (Syn.shift (rank A R N)) :: Γ.map Fm.shift).map Fm.shift
  have live : Δ ⊢[PRAAx] lt i (sh (rank A R N)) :=
    (Order.shift_lt (Prf.hyp0 : (lt (var 0) (Syn.shift (rank A R N)) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (Syn.shift (rank A R N)))).wk
  have hi : Δ ⊢[PRAAx] lt i (rank (sh A) (sh R) (sh N)) := by
    simpa only [sh, Syn.shift, subst_rank] using live
  have hj : Δ ⊢[PRAAx] lt j (sh N) := Prf.hyp0
  have hA' : Δ ⊢[PRAAx] shape (sh A) (sh R) (sh N) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, GaussianRationalRowElimination.subst_shape] using hA.shift.wk.shift.wk
  have real' : Δ ⊢[PRAAx] realMatrix (sh A) (sh R) (sh N) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_realMatrix] using real.shift.wk.shift.wk
  have read := entry_congr (pivot_rows_lookup (sh A) (sh R) (sh N) i hi) (.eqRefl j)
  have h := real_matrix_at _ (sh R) (sh N) _ j (final_matrix_real _ _ _ real' hA')
    (row_index_bound (sh A) (sh R) (sh N) i hi) hj
  have result := (point_congr read).eqTrans (h.eqTrans read.eqSymm)
  simpa only [Δ, sh, i, j, Syn.shift, Syn.subst_var, subst_point, subst_cell, subst_pivotRows, cell] using result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRealPivotRows
