import IPRADerivations.AnalyticNumberTheory.GRH.TerminalRowGramChange
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarTriangularDeterminant

/-!
# The cleared first-pivot column map

The first column stays fixed. Every later column is scaled by the actual
first Gram diagonal, and its mixed Gram entry is subtracted along the first
column. The determinant multiplier is computed before any division.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramPivot

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalRowWeightedGram (weightedGram)
open TerminalRowGramChange (weighted_gram_change_determinant)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalHorner (qzero qmul)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr)
open GaussianRationalMetric (qnegative subst_qnegative)
open GaussianRationalConjugation (point point_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalMonicReconstruction (spike subst_spike spike_hit spike_miss different_of_gt)
open GaussianTranslatedNonconstant (recode subst_recode recode_congr)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarTriangularDeterminant (diagonalBody diagonal_body_at diagonalProduct belowZeros triangular_det)
open GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ product_index_congr
  product_split offset_at product_congr_bounded)
open GaussianRationalReciprocal (power subst_power power_zero power_succ power_canonical)
open GaussianReciprocalHorner (qmul_one_right)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def pivotEntry (G i j : PTm n) : PTm n :=
  RationalArithmetic.select (eqb i zero) (spike j (cell G zero zero) i)
    (RationalArithmetic.select (eqb j zero) (qnegative (cell G zero j)) qone)

ipra_subst pivotEntry [subst_cell, subst_spike, subst_qnegative]

private def pivotBody : PTm 3 := pivotEntry (var 2) (var 0) (var 1)

/-- The actual primitive-recursive column change, with entries read from the given Gram table. -/
def pivotChange (G N : PTm n) : PTm n := table pivotBody N N G

ipra_subst pivotChange [subst_table]

private theorem pivot_lookup (G N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (pivotChange G N) i j ≐ pivotEntry G i j := by
  simpa only [pivotChange, pivotBody, subst_pivotEntry, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using table_lookup pivotBody N N G i j hi hj

theorem pivot_first_cell (G N : PTm n) (hN : Γ ⊢[PRAAx] lt zero N) :
    Γ ⊢[PRAAx] cell (pivotChange G N) zero zero ≐ qone :=
  (pivot_lookup G N zero zero hN hN).eqTrans
    ((RationalArithmetic.select_one _ _ _ (eqb_of_eq (.eqRefl zero))).eqTrans
      (RationalArithmetic.select_one _ _ _ (eqb_of_eq (.eqRefl zero))))

/-- The positive columns use the original mixed Gram entry in their first row. -/
theorem pivot_first_row (G N j : PTm n) (h0 : Γ ⊢[PRAAx] lt zero j) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (pivotChange G N) zero j ≐ qnegative (cell G zero j) :=
  (pivot_lookup G N zero j (lt_of_le_of_lt (le_of_lt h0) hj) hj).eqTrans
    ((RationalArithmetic.select_one _ _ _ (eqb_of_eq (.eqRefl zero))).eqTrans
      (RationalArithmetic.select_zero _ _ _ (eqb_of_ne (different_of_gt h0))))

/-- Every positive row is supported on its own column, with the original pivot as its entry. -/
theorem pivot_positive_row (G N i j : PTm n) (h0 : Γ ⊢[PRAAx] lt zero i)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (pivotChange G N) i j ≐ spike j (cell G zero zero) i :=
  (pivot_lookup G N i j hi hj).eqTrans (RationalArithmetic.select_zero _ _ _ (eqb_of_ne (different_of_gt h0)))

private theorem pivot_below_zeros (G N : PTm n) : Γ ⊢[PRAAx] belowZeros (pivotChange G N) N := by
  refine .allI (.impI (.allI (.impI (.impI ?_))))
  let N' := Syn.shift (Syn.shift N)
  let G' := Syn.shift (Syn.shift G)
  let Δ := lt (var 0) (var 1) :: lt (var 0) N' :: List.map Fm.shift
    (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift)
  have hi : Δ ⊢[PRAAx] lt (var 1) N' :=
    ((Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift N) Prf.hyp0).wk).wk
  have hj : Δ ⊢[PRAAx] lt (var 0) N' := Prf.hyp0.wk
  have hji : Δ ⊢[PRAAx] lt (var 0) (var 1) := Prf.hyp0
  have h0 : Δ ⊢[PRAAx] lt zero (var 1) := lt_of_le_of_lt (zero_le _) hji
  have e := (pivot_positive_row G' N' (var 1) (var 0) h0 hi hj).eqTrans
    (spike_miss _ _ _ (different_of_gt hji))
  simpa only [Δ, N', G', Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one, subst_pivotChange] using
    (recode_congr e).eqTrans GaussianRationalMonicReconstruction.recode_zero

private def constantPowerLaw (q k : PTm n) : Fm PTm n := qprod (var 1) k q ≐ power q k
ipra_subst constantPowerLaw [subst_qprod, subst_power]

private theorem constant_product_power (q k : PTm n) : Γ ⊢[PRAAx] constantPowerLaw q k := by
  have all : Γ ⊢[PRAAx] .all (constantPowerLaw (Syn.shift q) (var 0)) := by
    ipra_qfind [subst_constantPowerLaw]
    · exact (product_zero (var 1) q).eqTrans (power_zero q).eqSymm
    · exact (product_succ (var 1) _ _).eqTrans
        ((qmul_congr Prf.hyp0 (.eqRefl _)).eqTrans (power_succ _ _).eqSymm)
  simpa only [subst_constantPowerLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE k

/-- At positive width the actual pivot matrix has determinant equal to the pivot to the tail width. -/
theorem pivot_change_determinant (G k : PTm n) :
    Γ ⊢[PRAAx] scalarDet (pivotChange G (succ k)) (succ k) ≐ power (cell G zero zero) k := by
  let N := succ k
  let T := pivotChange G N
  let d := cell G zero zero
  have first : Γ ⊢[PRAAx] qprod diagonalBody one T ≐ qone := by
    refine (product_succ diagonalBody zero T).eqTrans ?_
    rw [diagonal_body_at]
    exact (qmul_congr (product_zero diagonalBody T) (pivot_first_cell G N (Order.lt_succ_of_le (zero_le _)))).eqTrans
      (qmul_one_right _ qone_canonical)
  have tail : Γ ⊢[PRAAx] qprod (offB diagonalBody) k (pairT one T) ≐ power d k := by
    refine (product_congr_bounded _ _ k (pairT one T) d (.allI (.impI ?_))).eqTrans
      (constant_product_power d k)
    let j : PTm (n + 1) := var 0
    let k' := Syn.shift k
    let G' := Syn.shift G
    let T' := pivotChange G' (succ k')
    let t := one + j
    let Δ := lt j k' :: Γ.map Fm.shift
    have readIndex : Δ ⊢[PRAAx] t ≐ succ j := (add_comm one j).eqTrans (succ_eq_add_one j).eqSymm
    have h0 : Δ ⊢[PRAAx] lt zero t :=
      lt_congr (.eqRefl _) readIndex.eqSymm (Order.lt_succ_of_le (zero_le j))
    have ht : Δ ⊢[PRAAx] lt t (succ k') :=
      lt_congr readIndex.eqSymm (.eqRefl _) (Order.lt_succ_of_le (Prf.hyp0 : Δ ⊢[PRAAx] lt j k'))
    have h := offset_at (Γ := Δ) diagonalBody one j T'
    rw [diagonal_body_at] at h
    have result := h.eqTrans ((pivot_positive_row G' (succ k') t t h0 ht ht).eqTrans
      (spike_hit _ _ _ (.eqRefl _)))
    simpa only [N, T, d, Δ, t, j, k', G', T', Syn.shift, subst_pairT, subst_pivotChange,
      subst_cell, PTm.subst_succ, PTm.subst_zero, inst2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using result
  refine (triangular_det T N (.orI₁ (pivot_below_zeros G N))).eqTrans ?_
  unfold diagonalProduct
  have width : Γ ⊢[PRAAx] N ≐ one+k := (succ_eq_add_one k).eqTrans (add_comm k one)
  exact ((product_index_congr diagonalBody width (.eqRefl T)).eqTrans
    (product_split diagonalBody one k T)).eqTrans
    ((qmul_congr first tail).eqTrans
      ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans (qmul_one_right _ (power_canonical _ _))))

/-- The original weighted Gram determinant changes by the exact squared modulus of the cleared
first-pivot determinant. This records the full scale before the residual block is removed. -/
theorem original_pivot_gram_determinant (w : PTm 2) (A b k x : PTm n) :
    let N := succ k
    let G := weightedGram w A b N x
    let T := pivotChange G N
    let factor := power (cell G zero zero) k
    Γ ⊢[PRAAx] scalarDet (weightedGram w (rightMap A T b N N) b N x) N ≐
      qmul (qmul (point factor) factor) (scalarDet G N) := by
  intro N G T factor
  have h := pivot_change_determinant (Γ := Γ) G k
  exact (weighted_gram_change_determinant w A T b N x).eqTrans
    (qmul_congr (qmul_congr (point_congr h) h) (.eqRefl _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramPivot
