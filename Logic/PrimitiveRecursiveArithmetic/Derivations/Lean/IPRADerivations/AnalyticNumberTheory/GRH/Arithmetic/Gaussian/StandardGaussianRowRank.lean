import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianFiniteFolds
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRowIndependence
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# A standard-model reading of full computed row rank

If the actual row rank is deficient, its original free-column program
gives a null vector with a selected entry equal to one. Reading the
transpose dots turns this vector into a nonzero complex dependence
among the original rows.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardGaussianRowRank

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRowIndependence (transpose transpose_shape transpose_dot)
open GaussianRationalRankNullityCriterion (rank rank_bound)
open GaussianRationalRowElimination (null_at)
open GaussianRationalRowSpan (combinationAt column_body_at)
open GaussianRationalAnnihilatorVector (input vector freeColumn free_correct original_null_rows selected_one)
open GaussianRationalHorner (qzero)
open GaussianRationalSyntheticDivision (qone)
open StandardArithmetic (holds_lt holds_le eval_eq_single)
open StandardGaussian (readGaussian readGaussian_congr)
open StandardGaussianFiniteFolds (read_sum eval_numeral read_eq_of_value_eq read_qzero)
open ComplexPhaseReading (read_qone read_qmul)

open scoped Fm BigOperators

set_option autoImplicit false

variable {k : ℕ}

/-- Read the actual finite row combination. -/
theorem read_combination (A R C j : PTm k) (e : Fin k → ℕ) :
    readGaussian (combinationAt A R C j) e =
      ∑ i : Fin (termValue R e), readGaussian (entry C (num i.val)) e *
        readGaussian (cell A (num i.val) j) e := by
  unfold combinationAt
  rw [read_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [readGaussian_congr e (column_body_at A C j (num i.val)), read_qmul]

private theorem read_entry_at_equal (v i j : PTm k) (e : Fin k → ℕ) (h : termValue i e = termValue j e) :
    readGaussian (entry v i) e = readGaussian (entry v j) e := by
  have obj : [i ≐ j] ⊢[PRAAx] entry v i ≐ entry v j := entry_congr (.eqRefl v) Prf.hyp0
  exact read_eq_of_value_eq e (eval_eq_single (A := i ≐ j) e h obj)

/-- Independent complex readings of the original rows force the actual
computed transpose rank to be full in the standard natural numbers. -/
theorem eval_transpose_rank_eq_of_independent (A R N : PTm k) (e : Fin k → ℕ)
    (indep : LinearIndependent ℂ (fun (i : Fin (termValue R e)) (j : Fin (termValue N e)) =>
      readGaussian (cell A (num i.val) (num j.val)) e)) :
    termValue (rank (transpose A R N) N R) e = termValue R e := by
  classical
  let T := transpose A R N
  have hb : termValue (rank T N R) e ≤ termValue R e :=
    (holds_le _ _ e).1 (naturalTerms_sound (rank_bound (Γ := []) T N R) e (by simp))
  by_contra hn
  have hd : termValue (rank T N R) e < termValue R e := lt_of_le_of_ne hb hn
  let B := input T N R
  have hB : naturalTerms.Holds B e :=
    ⟨naturalTerms_sound (transpose_shape (Γ := []) A R N) e (by simp), (holds_lt _ _ e).2 hd⟩
  let v := vector T N R
  let s := freeColumn T N R
  have free := naturalTerms_sound (free_correct T N R (Prf.hyp0 : [B] ⊢[PRAAx] B)) e (by simpa using hB)
  let atOne : Fin (termValue R e) := ⟨termValue s e, (holds_lt _ _ e).1 free.1⟩
  let c : Fin (termValue R e) → ℂ := fun i => readGaussian (entry v (num i.val)) e
  have one_read : c atOne = 1 := by
    have one_eval : termValue (entry v s) e = termValue (qone : PTm k) e :=
      eval_eq_single e hB (selected_one T N R Prf.hyp0)
    exact (read_entry_at_equal v (num atOne.val) s e (eval_numeral _ e)).trans
      ((read_eq_of_value_eq e one_eval).trans (read_qone e))
  have zero_read (j : Fin (termValue N e)) : readGaussian (combinationAt A R v (num j.val)) e = 0 := by
    let J := lt (num j.val : PTm k) N
    have hJ : naturalTerms.Holds J e := (holds_lt _ _ e).2 (by simpa only [eval_numeral] using j.isLt)
    have out : [B ⋏ J] ⊢[PRAAx] combinationAt A R v (num j.val) ≐ qzero :=
      (transpose_dot A R N v (num j.val) Prf.hyp0.andE₂).eqSymm.eqTrans
        (null_at T N R v (num j.val) (original_null_rows T N R Prf.hyp0.andE₁) Prf.hyp0.andE₂)
    have model := eval_eq_single (A := B ⋏ J) e ⟨hB,hJ⟩ out
    exact (read_eq_of_value_eq e model).trans (read_qzero e)
  let row := fun (i : Fin (termValue R e)) (j : Fin (termValue N e)) =>
    readGaussian (cell A (num i.val) (num j.val)) e
  have zeroSum : (∑ i, (0 : ℂ) • row i) = 0 := by simp
  have dependence : (∑ i, c i • row i) = ∑ i, (0 : ℂ) • row i := by
    rw [zeroSum]
    funext j
    simpa only [row, c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      (read_combination A R v (num j.val) e).symm.trans (zero_read j)
  exact one_ne_zero (one_read.symm.trans ((Fintype.linearIndependent_iffₛ.mp indep) c (fun _ => 0) dependence atOne))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardGaussianRowRank
