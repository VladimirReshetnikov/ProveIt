import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramPivotDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramDiagonal
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInvertibleNorm
import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianCoefficientNormOrder
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalScalarPowerGaussianEmbedding

/-!
# The weighted squared norm bound on the actual residual columns

The cleared projection subtracts an explicitly nonnegative rational cost.
Consequently every actual remaining squared norm is bounded by its original
squared norm times the square of the original pivot.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramPivotOrder

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalRowWeightedGram (weightedGram)
open TerminalRowGramPivotBlock (pivotedColumns pivot_gram_tail_diagonal tail_weighted_gram_at)
open TerminalRowGramPivotDeterminant (residualColumns)
open TerminalRowGramDiagonal (diagonalValue diagonal_value_nonnegative weighted_gram_diagonal_value)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive eq_le)
open RationalArithmetic (add multiply multiply_monotone)
open RationalGaussianEmbedding (embed embed_add embed_multiply embed_zero rational_equal_of_embed)
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative add_monotone)
open GaussianRationalMetric (qnormSq)
open GaussianRationalInvertibleNorm (norm_nonnegative)
open GaussianRationalL1 (nonnegative_of_lower)
open GaussianCoefficientNormOrder (zero_lower_of_nonnegative)
open GaussianRationalNormSquareTransport (actual_squared_norm)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right qadd_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalConjugation (point)
open GaussianRationalHorner (qmul)
open GaussianRationalLinearProduct (scalar_add_zero)
open GaussianPolynomialDeterminantTerms (cell)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem nonnegative_product (a b : PTm n) (ha : Γ ⊢[PRAAx] rationalLE (natCode zero) a)
    (hb : Γ ⊢[PRAAx] rationalLE (natCode zero) b) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (multiply a b) := by
  let z : PTm n := natCode zero
  have az : Γ ⊢[PRAAx] embed (multiply a z) ≐ embed z :=
    (embed_multiply a z).eqTrans ((qmul_congr (.eqRefl _) embed_zero).eqTrans
      ((qmul_zero_right _).eqTrans embed_zero.eqSymm))
  have zeroLower := eq_le (rational_equal_of_embed z (multiply a z) az.eqSymm)
  exact transitive zeroLower
    (multiply_monotone a z b (nonnegative_of_lower z a (natCode_nonnegative zero) ha) hb)

/-- The actual residual column has the exact nonnegative rational loss from the original norm. -/
theorem residual_diagonal_order (w : PTm 2) (A b k x j : PTm n) (hj : Γ ⊢[PRAAx] lt j k) :
    let d := diagonalValue w A b x zero
    Γ ⊢[PRAAx] rationalLE (diagonalValue w (residualColumns w A b k x) b x j)
      (multiply (multiply d d) (diagonalValue w A b x (succ j))) := by
  intro d
  let B := pivotedColumns w A b k x
  let R := residualColumns w A b k x
  let s := diagonalValue w R b x j
  let q := diagonalValue w A b x (succ j)
  let G := weightedGram w A b (succ k) x
  let a := cell G zero (succ j)
  let loss := multiply (qnormSq a) d
  let budget := multiply (multiply d d) q
  have hd := weighted_gram_diagonal_value (Γ := Γ) w A b (succ k) x zero (Order.lt_succ_of_le (zero_le k))
  have hq := weighted_gram_diagonal_value (Γ := Γ) w A b (succ k) x (succ j) (Order.lt_succ_of_le hj)
  have hs := (tail_weighted_gram_at (Γ := Γ) w B b k x j j hj hj).eqSymm.eqTrans
    (weighted_gram_diagonal_value w R b k x j hj)
  have norm := (qmul_commutative (Γ := Γ) (point a) a).eqTrans (actual_squared_norm a)
  have lossRead : Γ ⊢[PRAAx] embed loss ≐ qmul (qmul (point a) a) (cell G zero zero) :=
    (embed_multiply _ _).eqTrans (qmul_congr norm.eqSymm hd.eqSymm)
  have budgetRead : Γ ⊢[PRAAx] qmul (qmul (cell G zero zero) (cell G zero zero)) (cell G (succ j) (succ j))
      ≐ embed budget :=
    (qmul_congr ((qmul_congr hd hd).eqTrans (embed_multiply _ _).eqSymm) hq).eqTrans
      (embed_multiply _ _).eqSymm
  have e : Γ ⊢[PRAAx] embed (add s loss) ≐ embed budget :=
    (embed_add s loss).eqTrans ((qadd_congr hs.eqSymm lossRead).eqTrans
      ((pivot_gram_tail_diagonal w A b k x j hj).eqTrans budgetRead))
  have lossNonnegative := nonnegative_product (Γ := Γ) (qnormSq a) d
    (zero_lower_of_nonnegative _ (norm_nonnegative a)) (diagonal_value_nonnegative w A b x zero)
  have sCanonical : Γ ⊢[PRAAx] RationalNormalForm.wellFormed s :=
    RationalFiniteSum.sum_well_formed _ _ _
  have addLoss := add_monotone s s (natCode zero) loss (reflexive _) lossNonnegative
  exact transitive (rationalLE_congr (scalar_add_zero s sCanonical) (.eqRefl _) addLoss)
    (eq_le (rational_equal_of_embed _ _ e))

open TerminalRowWeightedGram (subst_weightedGram)
open TerminalRowGramPivotDeterminant (original_weighted_gram_residual_determinant)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianRationalReciprocal (power subst_power)
open RationalArgmin (rationalEq)
open GaussianRationalLinearProduct (rational_eq_of_code)

/-- The real component of the actual scalar determinant of the weighted Gram matrix. -/
def determinantValue (w : PTm 2) (A b N x : PTm n) : PTm n :=
  fstT (scalarDet (weightedGram w A b N x) N)

ipra_subst determinantValue [subst_fstT, subst_scalarDet, subst_weightedGram]

private theorem real_product_left (a b : PTm n) :
    Γ ⊢[PRAAx] fstT (qmul (embed a) b) ≐ multiply a (fstT b) :=
  (congrFst (qmul_commutative _ _)).eqTrans
    ((RationalGaussianRealPart.real_product b a).eqTrans (RationalAlgebra.multiply_commutative _ _))

/-- Read the exact fraction-free pivot recurrence in the rational real determinant codes. -/
theorem residual_determinant_rational_eq (w : PTm 2) (A b k x : PTm n) :
    let d := diagonalValue w A b x zero
    Γ ⊢[PRAAx] rationalEq
      (multiply (RationalScalarPowerGaussianEmbedding.power d (two*k))
        (determinantValue w A b (succ k) x))
      (multiply d (determinantValue w (residualColumns w A b k x) b k x)) := by
  intro d
  let G := weightedGram w A b (succ k) x
  let D := scalarDet G (succ k)
  let R := scalarDet (weightedGram w (residualColumns w A b k x) b k x) k
  let p := cell G zero zero
  let dPower := RationalScalarPowerGaussianEmbedding.power d (two*k)
  have realPivot : Γ ⊢[PRAAx] p ≐ embed d :=
    weighted_gram_diagonal_value w A b (succ k) x zero (Order.lt_succ_of_le (zero_le k))
  have exponent : Γ ⊢[PRAAx] k+k ≐ two*k := by ipra_ring
  have scaled : Γ ⊢[PRAAx] power p (k+k) ≐ power (embed d) (two*k) := by
    ipra_congr (power (var 0) (var 1) : PTm 2) with [realPivot, exponent] using [subst_power]
  have hPower : Γ ⊢[PRAAx] power p (k+k) ≐ embed dPower :=
    scaled.eqTrans (RationalScalarPowerGaussianEmbedding.power_embedding d (two*k)).eqSymm
  have h : Γ ⊢[PRAAx] qmul (embed dPower) D ≐ qmul (embed d) R :=
    (qmul_congr hPower.eqSymm (.eqRefl D)).eqTrans
      ((original_weighted_gram_residual_determinant w A b k x).eqTrans (qmul_congr realPivot (.eqRefl R)))
  exact rational_eq_of_code ((real_product_left dPower D).eqSymm.eqTrans
    ((congrFst h).eqTrans (real_product_left d R)))


end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramPivotOrder
