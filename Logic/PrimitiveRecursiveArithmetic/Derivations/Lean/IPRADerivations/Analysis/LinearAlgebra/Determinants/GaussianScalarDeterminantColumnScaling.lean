import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminant
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalProductAlgebra

/-!
# Column weights in the actual scalar determinant

Certify the weighted cells of the supplied table and extract their common
product from the original signed permutation sum.
-/

namespace LeanProofs.IPRA.Analysis.GaussianScalarDeterminantColumnScaling

open_ipra exports
open GaussianScalarDeterminant (scalarDet scalarSum scalar_leibniz signedBody signedTerm signed_body_at
  rawProduct factorBody factorData factor_body_at subst_factorData)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum_multiply)
open GaussianPolynomialDeterminantTerms (cell subst_cell signPoint)
open GaussianRationalPowerAlgebra (qmul_commutative)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def weightedRow (f : PTm 2) (A B m x r : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ cell (Syn.shift B) (Syn.shift r) (var 0) ≐
    qmul (inst2 f (var 0) (Syn.shift x)) (cell (Syn.shift A) (Syn.shift r) (var 0)))

ipra_subst weightedRow [subst_cell, subst_qmul, subst_inst2, Syn.subst_shift, Syn.shift_subst]

/-- The table `B` scales each column of `A` by the supplied finite weight. -/
def weightedColumns (f : PTm 2) (A B m x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ weightedRow f (Syn.shift A) (Syn.shift B) (Syn.shift m) (Syn.shift x) (var 0))

ipra_subst weightedColumns [subst_weightedRow, Syn.subst_shift, Syn.shift_subst]

private theorem weighted_at (f : PTm 2) (A B m x r i : PTm n)
    (h : Γ ⊢[PRAAx] weightedColumns f A B m x)
    (hr : Γ ⊢[PRAAx] lt r m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell B r i ≐ qmul (inst2 f i x) (cell A r i) := by
  have row : Γ ⊢[PRAAx] lt r m ⟶ weightedRow f A B m x r := by
    simpa only [weightedColumns, Fm.subst_imp, subst_lt, subst_weightedRow,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE r
  have entry : Γ ⊢[PRAAx] lt i m ⟶ cell B r i ≐ qmul (inst2 f i x) (cell A r i) := by
    simpa only [weightedRow, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_cell, subst_qmul, subst_inst2,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using (Prf.impE row hr).allE i
  exact .impE entry hi

private def leftBody (f : PTm 2) : PTm 2 := inst2 f (var 0) (fstT (var 1))
private def rightBody (f : PTm 2) : PTm 2 := inst2 f (var 0) (sndT (var 1))

private theorem left_body_at (f : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (leftBody f) i (pairT x y) ≐ inst2 f i x := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT x y] (leftBody f) ≐ _
  simp only [leftBody, subst_inst2, subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 f (.eqRefl _) (fst_pair _ _)

private theorem right_body_at (f : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (rightBody f) i (pairT x y) ≐ inst2 f i y := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT x y] (rightBody f) ≐ _
  simp only [rightBody, subst_inst2, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 f (.eqRefl _) (snd_pair _ _)

private theorem weighted_product (f : PTm 2) (A B m x w : PTm n) (h : Γ ⊢[PRAAx] weightedColumns f A B m x) :
    Γ ⊢[PRAAx] rawProduct B m w ≐ qmul (qprod f m x) (rawProduct A m w) := by
  let data := pairT x (factorData A m w)
  let left := leftBody f
  let right := rightBody factorBody
  have split : Γ ⊢[PRAAx] rawProduct B m w ≐
      qprod (GaussianRationalProductAlgebra.multiplyBody left right) m data := by
    refine product_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    have hs : Δ ⊢[PRAAx] weightedColumns f (Syn.shift A) (Syn.shift B) (Syn.shift m) (Syn.shift x) := by
      simpa only [Fm.shift, Syn.shift, subst_weightedColumns] using h.shift.wk
    have read := factor_body_at (Γ := Δ) (Syn.shift B) (Syn.shift m) (Syn.shift w) (var 0)
    have scale := weighted_at f (Syn.shift A) (Syn.shift B) (Syn.shift m) (Syn.shift x)
      (Foundations.RuntimePermutationWords.digit (Syn.shift m) (Syn.shift w) (var 0)) (var 0) hs
      (Foundations.RuntimePermutationWords.digit_bound _ _ _ Prf.hyp0) Prf.hyp0
    have unscaled := factor_body_at (Γ := Δ) (Syn.shift A) (Syn.shift m) (Syn.shift w) (var 0)
    have l := left_body_at (Γ := Δ) f (var 0) (Syn.shift x) (factorData (Syn.shift A) (Syn.shift m) (Syn.shift w))
    have r := right_body_at (Γ := Δ) factorBody (var 0) (Syn.shift x) (factorData (Syn.shift A) (Syn.shift m) (Syn.shift w))
    simpa only [Δ, data, left, right, Syn.shift, subst_factorData, subst_pairT,
      GaussianRationalProductAlgebra.multiply_body_at] using
      read.eqTrans (scale.eqTrans ((qmul_congr l (r.eqTrans unscaled)).eqSymm))
  have l : Γ ⊢[PRAAx] qprod left m data ≐ qprod f m x := by
    refine product_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simpa only [data, left, Syn.shift, subst_factorData, subst_pairT] using
      (left_body_at (Γ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) f (var 0) (Syn.shift x) (factorData (Syn.shift A) (Syn.shift m) (Syn.shift w)))
  have r : Γ ⊢[PRAAx] qprod right m data ≐ rawProduct A m w := by
    refine product_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simpa only [data, right, Syn.shift, subst_factorData, subst_pairT] using
      (right_body_at (Γ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) factorBody (var 0) (Syn.shift x) (factorData (Syn.shift A) (Syn.shift m) (Syn.shift w)))
  exact split.eqTrans ((GaussianRationalProductAlgebra.product_multiply left right m data).eqTrans (qmul_congr l r))

private theorem weighted_term (f : PTm 2) (A B m x j : PTm n) (h : Γ ⊢[PRAAx] weightedColumns f A B m x) :
    Γ ⊢[PRAAx] signedTerm B m j ≐ qmul (qprod f m x) (signedTerm A m j) := by
  let s := signPoint m (GaussianPolynomialDeterminant.wordCode m j)
  let p := rawProduct A m (GaussianPolynomialDeterminant.wordCode m j)
  let c := qprod f m x
  exact (qmul_congr (.eqRefl s) (weighted_product f A B m x _ h)).eqTrans
    ((GaussianReciprocalHorner.qmul_associative s c p).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative s c) (.eqRefl p)).eqTrans
        (GaussianReciprocalHorner.qmul_associative c s p)))

/-- Scaling all columns multiplies the actual determinant by the product of their weights. -/
theorem determinant_scale_columns (f : PTm 2) (A B m x : PTm n) (h : Γ ⊢[PRAAx] weightedColumns f A B m x) :
    Γ ⊢[PRAAx] scalarDet B m ≐ qmul (qprod f m x) (scalarDet A m) := by
  refine (scalar_leibniz B m).eqTrans ?_
  let c := qprod f m x
  let k := Foundations.RuntimePermutationWords.count m
  let qsum := @LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum n
  have split : Γ ⊢[PRAAx] scalarSum B m ≐
      qsum (multiplyBody signedBody) k (pairT c (pairT A m)) := by
    refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift k) :: Γ.map Fm.shift
    have hs : Δ ⊢[PRAAx] weightedColumns f (Syn.shift A) (Syn.shift B) (Syn.shift m) (Syn.shift x) := by
      simpa only [Fm.shift, Syn.shift, subst_weightedColumns] using h.shift.wk
    have first := signed_body_at (Γ := Δ) (Syn.shift B) (Syn.shift m) (var 0)
    have scale := weighted_term f (Syn.shift A) (Syn.shift B) (Syn.shift m) (Syn.shift x) (var 0) hs
    have last := signed_body_at (Γ := Δ) (Syn.shift A) (Syn.shift m) (var 0)
    have read := multiply_body_at (Γ := Δ) signedBody (qprod f (Syn.shift m) (Syn.shift x)) (var 0) (pairT (Syn.shift A) (Syn.shift m))
    simpa only [Δ, k, c, Syn.shift, subst_pairT, subst_qprod] using
      first.eqTrans (scale.eqTrans ((qmul_congr (.eqRefl _) last.eqSymm).eqTrans read.eqSymm))
  exact split.eqTrans ((sum_multiply _ c k _).eqTrans (qmul_congr (.eqRefl _) (scalar_leibniz A m).eqSymm))

end LeanProofs.IPRA.Analysis.GaussianScalarDeterminantColumnScaling
