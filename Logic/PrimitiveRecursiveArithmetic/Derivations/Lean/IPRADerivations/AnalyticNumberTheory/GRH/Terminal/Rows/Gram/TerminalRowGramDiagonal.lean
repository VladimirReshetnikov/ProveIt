import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramProjection
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalNormSquareTransport
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianScalarOrderCut
import IPRADerivations.Analysis.Optimization.Convexity.Secants.RationalConvexSecants
import IPRADerivations.Analysis.Polynomials.RootFinding.Deflation.GaussianRationalDeflationError

/-!
# Nonnegative rational diagonals of the weighted Gram table

Each actual diagonal is the embedded finite sum of the original row weights
times the exact squared moduli of the original column entries.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramDiagonal

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalRowWeightedGram (weightedGram)
open TerminalRowGramProjection (gramWeight leftColumn rightColumn gram_weight_at left_column_at right_column_at
  dot_body_at original_weighted_gram_entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents subst_naturalPoint)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalHorner (qmul positive_product canonical_unique ofGaussian_canonical represents_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalMetric (qnormSq subst_qnormSq qnormSq_represents)
open GaussianRationalNormSquareTransport (actual_squared_norm)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_represents)
open RationalArithmetic (multiply subst_multiply)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalGaussianEmbedding (embed subst_embed embed_canonical embed_from_representation embed_multiply native)
open RationalGaussianRealPart (embedBody embed_sum)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalDeflationError (zeroBody zero_sum zero_term)
open RationalConvexSecants (multiply_natural_representation)
open GaussianScalarOrderCut (scalar_nonnegative)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem natural_point_embed (t : PTm n) :
    Γ ⊢[PRAAx] naturalPoint t ≐ embed (natCode t) := by
  open ComplexLogarithmRemainder (scale oneCode) in
  open GaussianRootAlgebra (equal_of_values re_scale im_scale re_one im_one) in
  apply canonical_unique _ _ (native (ZT.ofNat t)) one
    (ofGaussian_canonical _ _ (le_refl _)) (embed_canonical _) (le_refl _) _
    (embed_from_representation _ _ _ (natCode_represents t))
  apply represents_congr (.eqRefl _) _ (.eqRefl _) (natural_point_represents t)
  apply equal_of_values <;>
    simp [re_scale, im_scale, re_one, im_one, native, ComplexLogarithmRemainder.eval_re_code,
      ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat]

theorem weighted_square_term (t z : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul (naturalPoint t) (point z)) z ≐ embed (multiply (natCode t) (qnormSq z)) :=
  (qmul_associative _ _ _).eqTrans
    ((qmul_congr (natural_point_embed t)
      ((qmul_commutative _ _).eqTrans (actual_squared_norm z))).eqTrans (embed_multiply _ _).eqSymm)

theorem weighted_square_nonnegative (t z : PTm n) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (multiply (natCode t) (qnormSq z)) := by
  have e := raw_den_positive (Γ := Γ) z
  have q := qnormSq_represents z (rawGaussian z) (rawDen z) e (raw_represents z)
  exact scalar_nonnegative _ _ _ (positive_product _ _ e e)
    (multiply_natural_representation t (qnormSq z) _ _ q)

def normBody (w : PTm 2) : PTm 2 := multiply (natCode (gramWeight w)) (qnormSq leftColumn)

/-- The actual nonnegative rational squared norm of one original weighted column. -/
def diagonalValue (w : PTm 2) (A b x i : PTm n) : PTm n :=
  RationalFiniteSum.sum (normBody w) b (pairT A (pairT x (pairT i i)))

ipra_subst diagonalValue [RationalFiniteSum.subst_sum, subst_pairT]

theorem norm_body_at (w : PTm 2) (A x i r : PTm n) :
    Γ ⊢[PRAAx] inst2 (normBody w) r (pairT A (pairT x (pairT i i))) ≐
      multiply (natCode (inst2 w r x)) (qnormSq (cell A r i)) := by
  let z := pairT A (pairT x (pairT i i))
  have hw := gram_weight_at (Γ := Γ) w A x i i r
  have hf := left_column_at (Γ := Γ) A x i i r
  have e : Γ ⊢[PRAAx] multiply (natCode (inst2 (gramWeight w) r z)) (qnormSq (inst2 leftColumn r z)) ≐
      multiply (natCode (inst2 w r x)) (qnormSq (cell A r i)) := by
    ipra_congr (multiply (natCode (var 0)) (qnormSq (var 1)) : PTm 2) with [hw, hf]
      using [subst_multiply, subst_natCode, subst_qnormSq]
  simpa only [z, normBody, inst2, subst_multiply, subst_natCode, subst_qnormSq] using e

/-- Each diagonal entry is the real embedding of the computed rational column norm. -/
theorem weighted_gram_diagonal_value (w : PTm 2) (A b N x i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] cell (weightedGram w A b N x) i i ≐ embed (diagonalValue w A b x i) := by
  let z := pairT A (pairT x (pairT i i))
  refine (original_weighted_gram_entry w A b N x hi hi).eqTrans ?_
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ b z z (.allI (.impI ?_))).eqTrans
    (embed_sum (normBody w) b z).eqSymm
  let r : PTm (n + 1) := var 0
  let Δ := lt r (Syn.shift b) :: Γ.map Fm.shift
  let A' := Syn.shift A
  let x' := Syn.shift x
  let i' := Syn.shift i
  let z' := pairT A' (pairT x' (pairT i' i'))
  have hw := gram_weight_at (Γ := Δ) w A' x' i' i' r
  have hf := left_column_at (Γ := Δ) A' x' i' i' r
  have hg := right_column_at (Γ := Δ) A' x' i' i' r
  have natural : Δ ⊢[PRAAx] naturalPoint (inst2 (gramWeight w) r z') ≐ naturalPoint (inst2 w r x') := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [hw] using [subst_naturalPoint]
  have h := (qmul_congr (qmul_congr natural (point_congr hf)) hg).eqTrans
    ((weighted_square_term (inst2 w r x') (cell A' r i')).eqTrans
      (RationalGaussianRealPart.embed_congr (norm_body_at w A' x' i' r)).eqSymm)
  simp only [z, Syn.shift, subst_pairT, dot_body_at]
  simpa only [Δ, r, A', x', i', z', Syn.shift, embedBody, inst2, subst_embed] using h

/-- The rational squared norm is nonnegative uniformly in the original columns and row count. -/
theorem diagonal_value_nonnegative (w : PTm 2) (A b x i : PTm n) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (diagonalValue w A b x i) := by
  let z := pairT A (pairT x (pairT i i))
  refine rationalLE_congr (zero_sum b zero) (.eqRefl _)
    (RationalFiniteSum.sum_monotone zeroBody (normBody w) b zero z (.allI (.impI ?_)))
  let r : PTm (n + 1) := var 0
  let Δ := lt r (Syn.shift b) :: Γ.map Fm.shift
  let A' := Syn.shift A
  let x' := Syn.shift x
  let i' := Syn.shift i
  have h := rationalLE_congr (Γ := Δ) (.eqRefl _) (norm_body_at w A' x' i' r).eqSymm
    (weighted_square_nonnegative (inst2 w r x') (cell A' r i'))
  have hz : inst2 zeroBody (var 0 : PTm (n + 1)) zero = natCode zero := zero_term _ _
  simpa only [Δ, r, A', x', i', z, Syn.shift, subst_pairT, PTm.subst_zero, RationalFiniteSum.term, hz] using h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramDiagonal
