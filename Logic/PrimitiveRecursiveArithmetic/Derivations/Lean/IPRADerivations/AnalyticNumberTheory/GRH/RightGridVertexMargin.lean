import IPRADerivations.AnalyticNumberTheory.GRH.RightGridAcceptance
import IPRADerivations.AnalyticNumberTheory.GRH.GaussianSampleMarginComparison
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianGeneralCoefficientNames

/-!
# The vertex guard from a cleared reference margin and Taylor error

The binary sampling schedule pays its error in the object theory.
A cleared lower margin for a reference sample transfers to the original
scheduled Horner value by the squared reverse triangle estimate.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RightGridVertexMargin

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq scale)
open GaussianRootAlgebra (sub)
open GaussianRationalHorner (represents positive_product evaluate)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (qnormSq squaredTolerance distanceBounded squared_tolerance_represents
  qnormSq_represents comparison_to_cleared comparison_of_cleared bounded_difference_iff)
open GaussianRationalProductWitness (normNumerator normDenominator)
open GaussianSampleMarginComparison (norm_lower_iff)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalIntegerNormalization (normalize subst_normalize)
open PrincipalRightGridFormula (samplingPrecisionT)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact sampling exponent pays the factor of four in the
reciprocal error budget. -/
theorem sampling_precision_payment (D : PTm n) :
    Γ ⊢[PRAAx] le ((two * two) * D) (pw two (samplingPrecisionT D)) := by
  have h : Γ ⊢[PRAAx] le D (pw two (QuarticTaylorBudgets.strictBinaryLength D)) :=
    le_trans (le_trans (Common.le_add_monus D one) (add_le_add_right _ le_one_two))
      (GaussianRootSchedule.binary_length_correct _).andE₁
  have hp :=
    (pw_add (Γ := Γ) two two (QuarticTaylorBudgets.strictBinaryLength D)).eqTrans
      (congrMul (Common.pw_two two) (.eqRefl _))
  exact le_congr (.eqRefl _) hp.eqSymm (mul_le_mul_left (two * two) h)

/-- The squared lower bound for a reference value persists with half
the radius when the sample differs from it by at most (1/D). -/
theorem lower_of_distance (r t D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (href : Γ ⊢[PRAAx] rationalLE (squaredTolerance two D) (qnormSq r))
    (herr : Γ ⊢[PRAAx] distanceBounded r t one D) :
    Γ ⊢[PRAAx] rationalLE (squaredTolerance one D) (qnormSq t) := by
  let E := rawDen r * rawDen t
  let R := scale (rawDen t) (rawGaussian r)
  let T := scale (rawDen r) (rawGaussian t)
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ (raw_den_positive r) (raw_den_positive t)
  have hr : Γ ⊢[PRAAx] represents r R E :=
    GaussianRationalHorner.represents_rescale r (rawGaussian r) (rawDen r) (rawDen t) (raw_represents r)
  have ht : Γ ⊢[PRAAx] represents t T E :=
    GaussianRationalSyntheticDivision.rescale_to t (rawGaussian t) (rawDen t) (rawDen r) E
      (raw_represents t) (mul_comm _ _)
  have hr' : Γ ⊢[PRAAx] le (two * two * (E * E)) (D * D * normSq R) :=
    le_congr (mul_comm _ _) (mul_comm _ _) (comparison_to_cleared _ _ _ _ _ _
      (squared_tolerance_represents two D hD) (qnormSq_represents r R E hE hr) href)
  have ht' : Γ ⊢[PRAAx] le (D * D * normSq (sub R T)) (E * E) :=
    le_congr (.eqRefl _) (by ipra_ring) ((bounded_difference_iff r t R T E one D hE hD hr ht).iffMp herr)
  apply comparison_of_cleared _ _ _ _ _ _
    (positive_product _ _ hD hD) (positive_product _ _ hE hE)
    (squared_tolerance_represents one D hD) (qnormSq_represents t T E hE ht)
  exact le_congr (by ipra_ring) (mul_comm _ _)
    (GaussianGeneralCoefficientNames.native_apart_tail R T E D hr' ht')

/-- The selected rational squared margin (U/V) pays the reference
threshold (4/D^2) under the indicated cleared budget. -/
theorem reference_margin_of_budget (r U V D : PTm n) (hU : Γ ⊢[PRAAx] le one U)
    (hmargin : Γ ⊢[PRAAx] le (U * normDenominator r) (V * normNumerator r))
    (hbudget : Γ ⊢[PRAAx] le ((two * two) * V) ((D * D) * U)) :
    Γ ⊢[PRAAx] le ((two * two) * normDenominator r) ((D * D) * normNumerator r) := by
  have h := le_trans
    (mul_le_mul_left (two * two) hmargin)
    (le_congr (mul_assoc _ _ _) (.eqRefl _) (mul_le_mul_right (normNumerator r) hbudget))
  exact RationalValueBounds.positive_cancel hU (le_congr (by ipra_ring) (by ipra_ring) h)

/-- The cleared reference bound and the actual Taylor error certify a
sample at the precise threshold used by the right-grid verifier. -/
theorem vertex_guard_of_margin_error (r t D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (href : Γ ⊢[PRAAx] le ((two * two) * normDenominator r) ((D * D) * normNumerator r))
    (herr : Γ ⊢[PRAAx] distanceBounded r t one (pw two (samplingPrecisionT D))) :
    Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat one) (D * D)) (qnormSq t) := by
  have reference := (norm_lower_iff r (two * two) (D * D) (positive_product _ _ hD hD)).iffMpr href
  have payment : Γ ⊢[PRAAx] le D (pw two (samplingPrecisionT D)) :=
    le_trans (le_congr (one_mul D) (.eqRefl _)
      (mul_le_mul_right D (positive_product _ _ le_one_two le_one_two))) (sampling_precision_payment D)
  have threshold : Γ ⊢[PRAAx] squaredTolerance one D ≐ normalize (ZT.ofNat one) (D * D) := by
    unfold squaredTolerance
    ipra_congr (normalize (ZT.ofNat (var 0)) (var 1) : PTm 2) with [one_mul one, .eqRefl (D * D)]
      using [subst_normalize, ZT.subst, ZT.ofNat]
  exact rationalLE_congr threshold (.eqRefl _) (lower_of_distance r t D hD reference
    (GaussianCoefficientNameBounds.bounded_radius_mono_den hD payment herr))

/-- Pay the literal principal vertex at its scheduled Taylor precision. -/
theorem principal_vertex_of_margin_error (r q J D S H i j : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (href : Γ ⊢[PRAAx] le ((two * two) * normDenominator r) ((D * D) * normNumerator r))
    (herr : Γ ⊢[PRAAx] distanceBounded r
      (evaluate (ConciseIPRA.PTm.app PrincipalTaylorScheduledTable.scheduledTableF
        ![q, J, samplingPrecisionT D]) (centeredVertex J S H i j))
      one (pw two (samplingPrecisionT D))) :
    Γ ⊢[PRAAx] PrincipalRightRationalGrid.vertexGuard q J (samplingPrecisionT D) D S H i j := by
  let t := evaluate (ConciseIPRA.PTm.app PrincipalTaylorScheduledTable.scheduledTableF
    ![q, J, samplingPrecisionT D]) (centeredVertex J S H i j)
  simpa only [PrincipalRightRationalGrid.vertexGuard, squaredTolerance, QuadraticRightBoxGrid.normSquare,
    qnormSq, t] using vertex_guard_of_margin_error r t D hD href herr

/-- Pay the literal nonprincipal vertex at its scheduled Taylor precision. -/
theorem nonprincipal_vertex_of_margin_error (r C q h J D S H i j : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (href : Γ ⊢[PRAAx] le ((two * two) * normDenominator r) ((D * D) * normNumerator r))
    (herr : Γ ⊢[PRAAx] distanceBounded r
      (evaluate (NonprincipalExponentTaylorTable.scheduledTable C q h J (samplingPrecisionT D))
        (centeredVertex J S H i j)) one (pw two (samplingPrecisionT D))) :
    Γ ⊢[PRAAx] NonprincipalExponentRightBox.vertexGuard C q h J (samplingPrecisionT D) D S H i j := by
  let t := evaluate (NonprincipalExponentTaylorTable.scheduledTable C q h J (samplingPrecisionT D))
    (centeredVertex J S H i j)
  simpa only [NonprincipalExponentRightBox.vertexGuard, squaredTolerance, QuadraticRightBoxGrid.normSquare,
    qnormSq, t] using vertex_guard_of_margin_error r t D hD href herr

/-- Lift report parameters to the context of an open pair of mesh indices. -/
abbrev liftGrid (a : PTm n) : PTm (n + 2) := Syn.shift (Syn.shift a)

/-- The original verifier's column bound, row bound and active-column test. -/
abbrev activeVertexContext (q L H D : PTm n) (Γ : List (Fm PTm n)) : List (Fm PTm (n + 2)) :=
  let S := PrincipalRightGridFormula.denominatorT q L H D
  le (liftGrid (PrincipalRightGridFormula.firstT q L H D)) (var 1) ::
    lt (var 0) (liftGrid (succ (two * H * S))) ::
      lt (var 1) (liftGrid (succ (num 4 * S))) :: (Γ.map Fm.shift).map Fm.shift

private theorem lift_sampling_precision (D : PTm n) :
    liftGrid (samplingPrecisionT D) = samplingPrecisionT (liftGrid D) := by
  simp [liftGrid, samplingPrecisionT, Syn.shift, QuarticTaylorBudgets.subst_strictBinaryLength]

/-- Uniform per-cell margins and Taylor errors imply acceptance of the
original executable principal scan. -/
theorem principal_accepts_of_margin_errors (q J L H D : PTm n) (r : PTm (n + 2))
    (hD : Γ ⊢[PRAAx] le one D)
    (href : activeVertexContext q L H D Γ ⊢[PRAAx]
      le ((two * two) * normDenominator r) ((liftGrid D * liftGrid D) * normNumerator r))
    (herr : activeVertexContext q L H D Γ ⊢[PRAAx] distanceBounded r
      (evaluate (ConciseIPRA.PTm.app PrincipalTaylorScheduledTable.scheduledTableF
        ![liftGrid q, liftGrid J, samplingPrecisionT (liftGrid D)])
        (centeredVertex (liftGrid J) (liftGrid (PrincipalRightGridFormula.denominatorT q L H D))
          (liftGrid H) (var 1) (var 0))) one (pw two (samplingPrecisionT (liftGrid D)))) :
    Γ ⊢[PRAAx] RightGridAcceptance.principalBit q J L H D ≐ one := by
  have hD' : activeVertexContext q L H D Γ ⊢[PRAAx] le one (liftGrid D) :=
    (Order.shift_one_le (Order.shift_one_le hD)).wk.wk.wk
  let S := liftGrid (PrincipalRightGridFormula.denominatorT q L H D)
  refine (RightGridAcceptance.principal_verify q J L H D).iffMpr
    (.allI (.allI (.impI (.impI (.impI ?_)))))
  change activeVertexContext q L H D Γ ⊢[PRAAx]
    PrincipalRightRationalGrid.vertexGuard (liftGrid q) (liftGrid J) (liftGrid (samplingPrecisionT D))
      (liftGrid D) S (liftGrid H) (var 1) (var 0)
  rw [lift_sampling_precision]
  exact principal_vertex_of_margin_error r (liftGrid q) (liftGrid J) (liftGrid D) S
    (liftGrid H) (var 1) (var 0) hD' href herr

/-- Uniform per-cell margins and Taylor errors imply acceptance of the
original executable nonprincipal scan. -/
theorem nonprincipal_accepts_of_margin_errors (C q h J L H D : PTm n) (r : PTm (n + 2))
    (hD : Γ ⊢[PRAAx] le one D)
    (href : activeVertexContext q L H D Γ ⊢[PRAAx]
      le ((two * two) * normDenominator r) ((liftGrid D * liftGrid D) * normNumerator r))
    (herr : activeVertexContext q L H D Γ ⊢[PRAAx] distanceBounded r
      (evaluate (NonprincipalExponentTaylorTable.scheduledTable (liftGrid C) (liftGrid q) (liftGrid h)
        (liftGrid J) (samplingPrecisionT (liftGrid D)))
        (centeredVertex (liftGrid J) (liftGrid (PrincipalRightGridFormula.denominatorT q L H D))
          (liftGrid H) (var 1) (var 0))) one (pw two (samplingPrecisionT (liftGrid D)))) :
    Γ ⊢[PRAAx] RightGridAcceptance.nonprincipalBit C q h J L H D ≐ one := by
  have hD' : activeVertexContext q L H D Γ ⊢[PRAAx] le one (liftGrid D) :=
    (Order.shift_one_le (Order.shift_one_le hD)).wk.wk.wk
  let S := liftGrid (PrincipalRightGridFormula.denominatorT q L H D)
  refine (RightGridAcceptance.nonprincipal_verify C q h J L H D).iffMpr
    (.allI (.allI (.impI (.impI (.impI ?_)))))
  change activeVertexContext q L H D Γ ⊢[PRAAx]
    NonprincipalExponentRightBox.vertexGuard (liftGrid C) (liftGrid q) (liftGrid h) (liftGrid J)
      (liftGrid (samplingPrecisionT D)) (liftGrid D) S (liftGrid H) (var 1) (var 0)
  rw [lift_sampling_precision]
  exact nonprincipal_vertex_of_margin_error r (liftGrid C) (liftGrid q) (liftGrid h) (liftGrid J)
    (liftGrid D) S (liftGrid H) (var 1) (var 0) hD' href herr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RightGridVertexMargin
