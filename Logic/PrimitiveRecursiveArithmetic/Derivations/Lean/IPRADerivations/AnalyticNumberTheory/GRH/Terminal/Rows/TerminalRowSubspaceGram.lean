import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramDenominatorBound
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowSubspaceSupport

/-!
# The ambient support bound for the original restricted Gram table

The ambient codimension cuts bound the Gram determinant of the original
restricted rows with their original natural weights. The loss in this
finite rational comparison consists of the factorial and the squared
minor denominator bound.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSubspaceGram

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant
  (scalarDet scalarCellsEqual scalarRowEqual scalar_det_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (rank)
open LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence (transpose)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap right_map_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalRowFrame (frame)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open LeanProofs.IPRA.Analysis.GaussianRationalValueEquality (recode_equal_iff)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode_congr)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalLE rationalLE_congr)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization (normalize)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)
open TerminalRowCoordinateSupport (ambientData ambientWeightB ambient_weight_at ambientOmegaProduct)
open TerminalRowSpanWeight (validityData)
open TerminalRowSubspaceSupport (ambient_product_le_subspace_support)
open TerminalRowWeightedGram (weightedGram subst_weightedGram weightedAdjoint subst_weightedAdjoint weighted_adjoint_at)
open TerminalRowGramDenominatorBound (minorDenominatorBound factorial_fraction_le_weighted_gram
    minorCommonDenominator factorial_fraction_le_weighted_gram_of_common_denominator)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem ambient_gram_cell (w : PTm 2) (A C b V N x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (weightedGram (ambientWeightB w) A b N (validityData A b N (ambientData C V x))) i j ≐
      cell (weightedGram w A b N x) i j := by
  let X := validityData A b N (ambientData C V x)
  let A₁ := weightedAdjoint (ambientWeightB w) A b N X
  let A₂ := weightedAdjoint w A b N x
  refine (right_map_cell A₁ A N b N i j hi hj).eqTrans
    ((?_ : Γ ⊢[PRAAx] _ ≐ _).eqTrans (right_map_cell A₂ A N b N i j hi hj).eqSymm)
  refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift b) :: Γ.map Fm.shift
  let A' := Syn.shift A
  let b' := Syn.shift b
  let N' := Syn.shift N
  let i' := Syn.shift i
  let j' := Syn.shift j
  let x' := Syn.shift x
  let X' := validityData A' b' N' (ambientData (Syn.shift C) (Syn.shift V) x')
  let A₁' := weightedAdjoint (ambientWeightB w) A' b' N' X'
  let A₂' := weightedAdjoint w A' b' N' x'
  have hi' : Δ ⊢[PRAAx] lt i' N' := (Order.shift_lt hi).wk
  have hr : Δ ⊢[PRAAx] lt (var 0) b' := Prf.hyp0
  have weight : Δ ⊢[PRAAx] naturalPoint (inst2 (ambientWeightB w) (var 0) X') ≐
      naturalPoint (inst2 w (var 0) x') := by
    ipra_congr (naturalPoint (var 0) : PTm 1)
      with [ambient_weight_at w A' (Syn.shift C) b' (Syn.shift V) N' x' (var 0)] using [subst_naturalPoint]
  have same := (weighted_adjoint_at (ambientWeightB w) A' b' N' X' hi' hr).eqTrans
    ((qmul_congr weight (.eqRefl _)).eqTrans (weighted_adjoint_at w A' b' N' x' hi' hr).eqSymm)
  have e := (scalar_body_at A₁' A' i' j' (var 0)).eqTrans
    ((qmul_congr same (.eqRefl _)).eqTrans (scalar_body_at A₂' A' i' j' (var 0)).eqSymm)
  simpa only [Δ, A', b', N', i', j', x', X', X, A₁', A₂', A₁, A₂, Syn.shift, subst_scalarData,
    subst_weightedAdjoint, validityData, ambientData, subst_pairT] using e

/-- The weight receiver for the ambient cuts reads precisely the original weights in the Gram determinant. -/
theorem ambient_gram_det_eq (w : PTm 2) (A C b V N x : PTm n) :
    Γ ⊢[PRAAx] scalarDet (weightedGram (ambientWeightB w) A b N (validityData A b N (ambientData C V x))) N ≐
      scalarDet (weightedGram w A b N x) N := by
  refine scalar_det_congr _ _ N (?_ : Γ ⊢[PRAAx] scalarCellsEqual _ _ N)
  refine .allI (.impI (.allI (.impI ?_)))
  let N' := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N' :: List.map Fm.shift (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift)
  have hi : Δ ⊢[PRAAx] lt (var 1) N' :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift N) Prf.hyp0).wk
  have hj : Δ ⊢[PRAAx] lt (var 0) N' := Prf.hyp0
  have same := ambient_gram_cell w (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift C))
    (Syn.shift (Syn.shift b)) (Syn.shift (Syn.shift V)) N' (Syn.shift (Syn.shift x)) (var 1) (var 0) hi hj
  simpa only [Δ, N', Syn.shift, subst_weightedGram, validityData, ambientData, subst_pairT,
    Syn.subst_var, Fin.succ_zero_eq_one] using (recode_equal_iff _ _).iffMp (recode_congr same)

/-- A full-rank numerical subspace inherits the original ambient product bound.
The Gram table uses the actual original restricted map and the original row
weights. This is a finite Gaussian-rational determinant estimate. -/
theorem ambient_product_fraction_le_subspace_gram (w : PTm 2) (B W b N V x D : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hW : Γ ⊢[PRAAx] shape W N V)
    (hRank : Γ ⊢[PRAAx] rank W N V ≐ N) (hb : Γ ⊢[PRAAx] le one b)
    (hD : Γ ⊢[PRAAx] le one D)
    (hBound : Γ ⊢[PRAAx] minorDenominatorBound (rightMap B (transpose W N V) b V N) b N D) :
    Γ ⊢[PRAAx] rationalLE
      (normalize (ZT.ofNat (ambientOmegaProduct w B b V N x)) (factorial N * (D*D)))
      (fstT (scalarDet (weightedGram w (rightMap B (transpose W N V) b V N) b N x) N)) := by
  let A := rightMap B (transpose W N V) b V N
  let C := rightMap B (transpose (frame W N V) V V) b V V
  let X := validityData A b N (ambientData C V x)
  exact rationalLE_congr (.eqRefl _) (congrFst (ambient_gram_det_eq w A C b V N x))
    (factorial_fraction_le_weighted_gram (ambientWeightB w) A b N X D _ hb hD hBound
      (ambient_product_le_subspace_support w B W b N V x hB hW hRank hb))

/-- At a common represented denominator of the restricted minors, the
finite ambient product bound charges the square of that denominator. -/
theorem ambient_product_fraction_le_subspace_gram_at_common_denominator
    (w : PTm 2) (B W b N V x D : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hW : Γ ⊢[PRAAx] shape W N V)
    (hRank : Γ ⊢[PRAAx] rank W N V ≐ N) (hb : Γ ⊢[PRAAx] le one b)
    (hD : Γ ⊢[PRAAx] le one D)
    (hBound : Γ ⊢[PRAAx] minorCommonDenominator (rightMap B (transpose W N V) b V N) b N D) :
    Γ ⊢[PRAAx] rationalLE
      (normalize (ZT.ofNat (ambientOmegaProduct w B b V N x)) (factorial N * (D*D)))
      (fstT (scalarDet (weightedGram w (rightMap B (transpose W N V) b V N) b N x) N)) := by
  let A := rightMap B (transpose W N V) b V N
  let C := rightMap B (transpose (frame W N V) V V) b V V
  let X := validityData A b N (ambientData C V x)
  exact rationalLE_congr (.eqRefl _) (congrFst (ambient_gram_det_eq w A C b V N x))
    (factorial_fraction_le_weighted_gram_of_common_denominator (ambientWeightB w) A b N X D _ hb hD hBound
      (ambient_product_le_subspace_support w B W b N V x hB hW hRank hb))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSubspaceGram
