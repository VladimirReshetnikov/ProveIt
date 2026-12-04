import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowCauchyBinet
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowWeightedFiber

/-!
# Weighted Cauchy–Binet for the actual terminal Gram table

Each increasing word contributes the squared modulus of the original
row determinant times the natural row weight product. All other words
contribute zero.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowWeightedCauchyBinet

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet subst_scalarDet)
open LeanProofs.IPRA.Analysis.GaussianScalarRectangularDeterminant (orderedData subst_orderedData determinant_ordered_sum)
open LeanProofs.IPRA.Analysis.GaussianRationalConjugation (point subst_point)
open LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero subst_qzero qmul subst_qmul represents represents_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums
  (scalarData subst_scalarData scalarFields subst_scalarFields scalar_fields_at)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_one select_zero)
open LeanProofs.IPRA.Analysis.GaussianRationalL1 (rawGaussian rawDen)
open LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder (normSq)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (native)
open LeanProofs.IPRA.Analysis.GaussianRootAlgebra (equal_refl)
open TerminalRowOrdering (rowProduct subst_rowProduct)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open TerminalRowIncreasing (increasingWordBit subst_increasingWordBit increasing_rows_bit_cases)
open TerminalRowMinor (rowMinor subst_rowMinor)
open TerminalRowSignedFiber (ordered_fiber_sum_eq)
open TerminalRowWeightedGram (weightedGram weightedAdjoint subst_weightedAdjoint weighted_gram_ordered_sum)
open TerminalRowWeightedFiber (weighted_fiber_sum_eq weighted_fiber_represents weighted_norm_represents)
open TerminalRowCauchyBinet (groupedSum groupedBody grouped_body_kept grouped_body_skipped rectangular_cauchy_binet)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def weightedTerm (w : PTm 2) (A b N x u : PTm n) : PTm n :=
  let P := digitRows b N u
  let D := scalarDet (rowMinor A P N) N
  select (increasingWordBit b N u) qzero
    (qmul (naturalPoint (rowProduct w P N x)) (qmul (point D) D))

ipra_subst weightedTerm [subst_digitRows, subst_scalarDet, subst_rowMinor, subst_select, subst_qzero,
  subst_increasingWordBit, subst_qmul, subst_naturalPoint, subst_rowProduct, subst_point]

/-- One nonnegative weighted squared minor at each increasing word. -/
def weightedBody (w : PTm 2) : PTm 2 :=
  weightedTerm w (scalarFields (var 1) 0) (scalarFields (var 1) 3)
    (scalarFields (var 1) 2) (scalarFields (var 1) 1) (var 0)

/-- The literal sum of the once-counted weighted squared minors. -/
def weightedMinorSquareSum (w : PTm 2) (A b N x : PTm n) : PTm n :=
  LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum (weightedBody w) (pw b N) (scalarData A x N b)

private theorem weighted_body_at (w : PTm 2) (A b N x u : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedBody w) u (scalarData A x N b) ≐ weightedTerm w A b N x u := by
  simp only [weightedBody, inst2, subst_weightedTerm, subst_scalarFields, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (weightedTerm w (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [scalar_fields_at A x N b 0, scalar_fields_at A x N b 3, scalar_fields_at A x N b 2,
      scalar_fields_at A x N b 1, .eqRefl u] using [subst_weightedTerm]

/-- A skipped word contributes zero to the actual weighted sum. -/
theorem weighted_body_skipped (w : PTm 2) (A b N x u : PTm n)
    (h : Γ ⊢[PRAAx] increasingWordBit b N u ≐ zero) :
    Γ ⊢[PRAAx] inst2 (weightedBody w) u (scalarData A x N b) ≐ qzero :=
  (weighted_body_at w A b N x u).eqTrans (select_zero _ _ _ h)

/-- An increasing word uses the squared modulus at any supplied minor denominator. -/
theorem weighted_body_represents_of (w : PTm 2) (A b N x u g E : PTm n)
    (h : Γ ⊢[PRAAx] increasingWordBit b N u ≐ one) (hE : Γ ⊢[PRAAx] le one E)
    (rep : Γ ⊢[PRAAx] represents (scalarDet (rowMinor A (digitRows b N u) N) N) g E) :
    Γ ⊢[PRAAx] represents (inst2 (weightedBody w) u (scalarData A x N b))
      (native (ZT.ofNat (rowProduct w (digitRows b N u) N x * normSq g))) (E*E) :=
  represents_congr ((weighted_body_at w A b N x u).eqTrans (select_one _ _ _ h)).eqSymm
    (equal_refl _) (.eqRefl _) (weighted_norm_represents _ _ g E hE rep)

/-- An increasing word contributes the nonnegative squared-minor fraction. -/
theorem weighted_body_represents (w : PTm 2) (A b N x u : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] increasingWordBit b N u ≐ one) :
    let d := scalarDet (rowMinor A (digitRows b N u) N) N
    Γ ⊢[PRAAx] represents (inst2 (weightedBody w) u (scalarData A x N b))
      (native (ZT.ofNat (rowProduct w (digitRows b N u) N x * normSq (rawGaussian d)))) (rawDen d * rawDen d) :=
  represents_congr ((weighted_fiber_sum_eq w A b N u x hb).eqTrans
      ((weighted_body_at w A b N x u).eqTrans (select_one _ _ _ h)).eqSymm)
    (equal_refl _) (.eqRefl _) (weighted_fiber_represents w A b N u x hb)

private theorem weighted_grouped_term (w : PTm 2) (A b N x u : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] inst2 groupedBody u (orderedData (weightedAdjoint w A b N x) A b N) ≐
      inst2 (weightedBody w) u (scalarData A x N b) := by
  let B := weightedAdjoint w A b N x
  refine .orE (increasing_rows_bit_cases (digitRows b N u) N) ?_ ?_
  · exact (grouped_body_skipped B A b N u Prf.hyp0).eqTrans
      (weighted_body_skipped w A b N x u Prf.hyp0).eqSymm
  · exact (grouped_body_kept B A b N u Prf.hyp0).eqTrans
      ((ordered_fiber_sum_eq B A b N u hb.wk).eqSymm.eqTrans
        ((weighted_fiber_sum_eq w A b N u x hb.wk).eqTrans
          ((weighted_body_at w A b N x u).eqTrans (select_one _ _ _ Prf.hyp0)).eqSymm))

/-- The actual weighted Gram determinant is the weighted Cauchy–Binet sum. -/
theorem weighted_gram_cauchy_binet (w : PTm 2) (A b N x : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] scalarDet (weightedGram w A b N x) N ≐ weightedMinorSquareSum w A b N x := by
  let B := weightedAdjoint w A b N x
  refine (weighted_gram_ordered_sum w A b N x).eqTrans ((determinant_ordered_sum B A b N).eqSymm.eqTrans
    ((rectangular_cauchy_binet B A b N hb).eqTrans (?_ : Γ ⊢[PRAAx] groupedSum B A b N ≐ _)))
  refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift (pw b N)) :: Γ.map Fm.shift
  simpa only [Δ, B, Syn.shift, subst_orderedData, subst_weightedAdjoint, subst_scalarData] using
    (weighted_grouped_term (Γ := Δ) w (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (var 0)
      (Order.shift_one_le hb).wk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowWeightedCauchyBinet
