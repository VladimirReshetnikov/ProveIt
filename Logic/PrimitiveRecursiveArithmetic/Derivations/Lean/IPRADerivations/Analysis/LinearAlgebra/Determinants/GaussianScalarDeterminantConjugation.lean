import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminant
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugationFiniteOperations

/-!
# Conjugation of the scalar determinant

Bounded cell equations suffice to relate two tables. Each term in the
actual signed permutation sum conjugates with its sign fixed.
-/

namespace LeanProofs.IPRA.Analysis.GaussianScalarDeterminantConjugation

open_ipra exports
open GaussianScalarDeterminant (scalarDet scalarSum scalar_leibniz signedBody signedTerm signed_body_at
  rawProduct factorBody factorData factor_body_at subst_factorData)
open GaussianRationalConjugation (point subst_point point_congr point_mul point_one point_negative)
open GaussianRationalConjugationFiniteOperations (pointBody point_body_at point_sum point_product)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMetric (qnegative subst_qnegative)
open GaussianPolynomialDeterminantTerms (cell subst_cell signPoint sign_even sign_odd)
open GaussianPolynomialDeterminant (wordCode)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def conjugateRow (A B m r : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ cell (Syn.shift B) (Syn.shift r) (var 0) ≐
    point (cell (Syn.shift A) (Syn.shift r) (var 0)))

ipra_subst conjugateRow [subst_cell, subst_point, Syn.subst_shift, Syn.shift_subst]

/-- All cells used by the determinant agree after conjugation. -/
def conjugateCells (A B m : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ conjugateRow (Syn.shift A) (Syn.shift B) (Syn.shift m) (var 0))

ipra_subst conjugateCells [subst_conjugateRow, Syn.subst_shift, Syn.shift_subst]

theorem conjugate_cell_at (A B m r i : PTm n) (h : Γ ⊢[PRAAx] conjugateCells A B m)
    (hr : Γ ⊢[PRAAx] lt r m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell B r i ≐ point (cell A r i) := by
  have row : Γ ⊢[PRAAx] lt r m ⟶ conjugateRow A B m r := by
    simpa only [conjugateCells, Fm.subst_imp, subst_lt, subst_conjugateRow,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE r
  have entry : Γ ⊢[PRAAx] lt i m ⟶ cell B r i ≐ point (cell A r i) := by
    simpa only [conjugateRow, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_cell, subst_point,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using (Prf.impE row hr).allE i
  exact .impE entry hi

private theorem conjugate_sign (m w : PTm n) :
    Γ ⊢[PRAAx] point (signPoint m w) ≐ signPoint m w := by
  refine .orE (Foundations.RuntimePermutationWords.parity_cases m w) ?_ ?_
  · have h := sign_even m w (Γ := _ :: Γ) Prf.hyp0
    exact (point_congr h).eqTrans (point_one.eqTrans h.eqSymm)
  · have h := sign_odd m w (Γ := _ :: Γ) Prf.hyp0
    have negate : Γ ⊢[PRAAx]
        qnegative (point (GaussianRationalSyntheticDivision.qone : PTm n)) ≐ qnegative GaussianRationalSyntheticDivision.qone := by
      ipra_congr (qnegative (var 0) : PTm 1) with [point_one] using [subst_qnegative]
    exact (point_congr h).eqTrans
      ((point_negative _).eqTrans (negate.wk.eqTrans h.eqSymm))

private theorem conjugate_product (A B m w : PTm n) (h : Γ ⊢[PRAAx] conjugateCells A B m) :
    Γ ⊢[PRAAx] point (rawProduct A m w) ≐ rawProduct B m w := by
  refine (point_product factorBody m (factorData A m w)).eqTrans
    (product_congr_bounded _ _ _ _ _ (.allI (.impI ?_)))
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  have shifted : Δ ⊢[PRAAx] conjugateCells (Syn.shift A) (Syn.shift B) (Syn.shift m) := by
    simpa only [Fm.shift, Syn.shift, subst_conjugateCells] using h.shift.wk
  have e := (point_congr (factor_body_at (Γ := Δ) (Syn.shift A) (Syn.shift m) (Syn.shift w) (var 0))).eqTrans
    ((conjugate_cell_at _ _ _ _ _ shifted (Foundations.RuntimePermutationWords.digit_bound _ _ _ Prf.hyp0) Prf.hyp0).eqSymm.eqTrans
      (factor_body_at _ _ _ _).eqSymm)
  simpa only [Δ, Syn.shift, subst_factorData, point_body_at] using e

private theorem conjugate_signed_term (A B m j : PTm n) (h : Γ ⊢[PRAAx] conjugateCells A B m) :
    Γ ⊢[PRAAx] point (signedTerm A m j) ≐ signedTerm B m j :=
  (point_mul _ _).eqTrans (qmul_congr (conjugate_sign _ _) (conjugate_product _ _ _ _ h))

/-- Conjugating all the entries conjugates the output of the existing scalar determinant. -/
theorem determinant_conjugate (A B m : PTm n) (h : Γ ⊢[PRAAx] conjugateCells A B m) :
    Γ ⊢[PRAAx] point (scalarDet A m) ≐ scalarDet B m := by
  refine (point_congr (scalar_leibniz A m)).eqTrans ?_
  change Γ ⊢[PRAAx] point (LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum signedBody
    (Foundations.RuntimePermutationWords.count m) (pairT A m)) ≐ scalarDet B m
  refine (point_sum _ _ _).eqTrans (?_ : Γ ⊢[PRAAx] _ ≐ scalarSum B m) |>.eqTrans (scalar_leibniz B m).eqSymm
  refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift (Foundations.RuntimePermutationWords.count m)) :: Γ.map Fm.shift
  have shifted : Δ ⊢[PRAAx] conjugateCells (Syn.shift A) (Syn.shift B) (Syn.shift m) := by
    simpa only [Fm.shift, Syn.shift, subst_conjugateCells] using h.shift.wk
  have e := (point_congr (signed_body_at (Γ := Δ) (Syn.shift A) (Syn.shift m) (var 0))).eqTrans
    ((conjugate_signed_term _ _ _ _ shifted).eqTrans (signed_body_at _ _ _).eqSymm)
  simpa only [Δ, Syn.shift, subst_pairT, point_body_at] using e

end LeanProofs.IPRA.Analysis.GaussianScalarDeterminantConjugation
