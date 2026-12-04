import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelGridMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightOrdinateDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorUniformDerivativeBound
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalContractiveDifference

/-! A uniform derivative estimate for the actual scheduled Taylor buffer on the retained right mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorRightDividedDifference

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ChangedLevelGridMesh (centered_vertex_scale subst_centeredVertex)
open GaussianEuclideanResidualRadius (coefficientBounds)
open GaussianRationalContractiveDifference (dividedValue value_increment divided_derivative_bound)
open GaussianRationalHorner (canonical evaluate ofGaussian_represents positive_product qmul)
open GaussianRationalHornerDerivativeDilation (derivative_unscaled)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalMetric (bounded bounded_of_same_denominator distanceBounded qsub)
open GaussianRationalPolynomialDilation (dilated dilation_evaluation)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qmul_congr qone qsub_congr)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRationalTravelScaling (inverse inverse_radius inverse_unit radius ratio)
open GaussianReciprocalHorner (qmul_associative)
open GeneratedExponentTables (count)
open NonprincipalExponentTaylorSplit (source_length)
open QuadraticRightBoxGrid (centeredVertex)
open QuadraticTaylorSplit (horizon)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RetainedRightOrdinateDifference (centered_vertex_succ inverseOrdinateStep ordinate_step_inverse
  ordinateStep right_vertex_admitted)
open RetainedTaylorDegreeBudget (innerNumerator outerNumerator magnitude radius_numerators)
open RetainedTaylorDegreeRefinement (normalized_query)
open RetainedTaylorHornerRefinement (tableAt)
open RetainedTaylorOuterBudget (corrected_outer_cap_le_magnitude cycle_floor_le_coefficient_precision)
open RetainedTaylorUniformDerivativeBound (base_le_outer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem step_bound (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (ordinateStep S) one S := by
  have norm : Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq (ComplexPhase.numerator one zero : PTm n) ≐ one := by
    apply deriveNat
    rw [ComplexPhase.numerator,ComplexLogarithmRemainder.normSq_code (Γ := Γ)]
    simp [ZT.toZ,ZT.ofNat]
  exact bounded_of_same_denominator hS (ofGaussian_represents _ _ hS)
    (le_congr norm.eqSymm (by ipra_ring) (le_refl one))

private theorem quotient_unscale (u h ir d : PTm n) (unitRule : Γ ⊢[PRAAx] qmul u h ≐ qone) :
    Γ ⊢[PRAAx] qmul u (qmul (qmul ir h) d) ≐ qmul ir d := by
  have reorder : Γ ⊢[PRAAx] qmul (qmul ir h) d ≐ qmul h (qmul ir d) :=
    (qmul_congr (qmul_commutative ir h) (.eqRefl _)).eqTrans (qmul_associative h ir d)
  exact (qmul_congr (.eqRefl _) reorder).eqTrans
    (qmul_roundtrip u h (qmul ir d) unitRule (GaussianRationalHorner.qmul_canonical _ _))

/-- A divided difference in any admitted direction approximates the
scheduled derivative at the starting point. The step denominator can
be chosen independently of the query representation. -/
theorem scheduled_derivative_error_at_step (q o J k z w t u D : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hD : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] canonical z ⋏ bounded z (innerNumerator J) (num 128))
    (hw : Γ ⊢[PRAAx] canonical w ⋏ bounded w (innerNumerator J) (num 128))
    (hstep : Γ ⊢[PRAAx] qsub w z ≐ t) (ht : Γ ⊢[PRAAx] bounded t one D)
    (hinv : Γ ⊢[PRAAx] qmul u t ≐ qone) :
    let C := tableAt q o J k (coefficientPrecisionFor q J k)
    let R := outerNumerator J
    Γ ⊢[PRAAx] distanceBounded (qmul u (qsub (evaluate C w) (evaluate C z)))
      (GaussianRationalHornerDerivative.evaluate C z) (magnitude q J*R*R*R) D := by
  intro C R
  let B : PTm n := num 128
  let N := horizon q J k
  let ir := inverse R B
  let E := dilated C N (radius R B)
  let a := ratio R B z
  let b := ratio R B w
  have hR := (radius_numerators (Γ := Γ) J).andE₁
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_succ (num 127)
  have invCap := inverse_unit R B hB (base_le_outer J)
  have orig : Γ ⊢[PRAAx] length C ≐ succ N := by
    let row := LeanProofs.IPRA.Foundations.MasterCertificate.entry (GeneratedExponentTables.block q) o
    exact source_length (sndT row) q (fstT row) J k
  have hC : Γ ⊢[PRAAx] coefficientBounds E (magnitude q J) :=
    RetainedTaylorOuterBound.bounded_table q o J k (coefficientPrecisionFor q J k) hq ho
      (cycle_floor_le_coefficient_precision q J k) (corrected_outer_cap_le_magnitude q J)
  have eqNorm : Γ ⊢[PRAAx] qsub b a ≐ qmul ir t :=
    (multiplication_difference ir w z).eqTrans (qmul_congr (.eqRefl _) hstep)
  have dNorm : Γ ⊢[PRAAx] distanceBounded b a one D :=
    bound_congr eqNorm.eqSymm (by ipra_ring) (by ipra_ring)
      (bounded_product ir t one one one D (le_refl one) hD invCap ht)
  have slope := divided_derivative_bound E a b (innerNumerator J) (magnitude q J) one D hC
    (normalized_query J z hz.andE₂) (normalized_query J w hw.andE₂) hD dNorm
  have invPair := (qmul_commutative (radius R B) ir).eqTrans (inverse_radius R B hR hB)
  have evaluate_at_vertex (v : PTm n) (can : Γ ⊢[PRAAx] canonical v) :
      Γ ⊢[PRAAx] evaluate E (ratio R B v) ≐ evaluate C v :=
    (dilation_evaluation C N (radius R B) (ratio R B v) orig).eqTrans
      (evaluate_congr (.eqRefl _) (qmul_roundtrip (radius R B) ir v invPair can))
  let divided := dividedValue E a b
  let P := GaussianRationalHornerDerivative.evaluate E a
  have diff : Γ ⊢[PRAAx] qsub (evaluate C w) (evaluate C z) ≐ qmul (qmul ir t) divided :=
    (qsub_congr (evaluate_at_vertex w hw.andE₁).eqSymm
      (evaluate_at_vertex z hz.andE₁).eqSymm).eqTrans
      ((value_increment E a b).eqTrans (qmul_congr eqNorm (.eqRefl _)))
  have quotient : Γ ⊢[PRAAx] qmul u (qsub (evaluate C w) (evaluate C z)) ≐ qmul ir divided :=
    (qmul_congr (.eqRefl _) diff).eqTrans (quotient_unscale u t ir divided hinv)
  have derivative : Γ ⊢[PRAAx] qmul ir P ≐ GaussianRationalHornerDerivative.evaluate C z :=
    derivative_unscaled C N R B z orig hR hB
  have error := bounded_product ir (qsub divided P) one one
    (magnitude q J*R*R*one*R) D (le_refl one) hD invCap slope
  exact bound_congr ((qsub_congr quotient derivative.eqSymm).eqTrans (multiplication_difference ir divided P)).eqSymm
    (by ipra_ring) (by ipra_ring) error

/-- On every pair of adjacent original right-edge vertices, the actual
scheduled Horner quotient differs from its derivative by at most the
fixed outer-coefficient and disk-gap allowance divided by the mesh. -/
theorem scheduled_right_derivative_error (q o J k S H j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] lt j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let C := tableAt q o J k (coefficientPrecisionFor q J k)
    let z := centeredVertex J S H (two*S) j
    let w := centeredVertex J S H (two*S) (succ j)
    let R := outerNumerator J
    Γ ⊢[PRAAx] distanceBounded (qmul (inverseOrdinateStep S) (qsub (evaluate C w) (evaluate C z)))
      (GaussianRationalHornerDerivative.evaluate C z) (magnitude q J*R*R*R) S := by
  intro C z w R
  let t := ordinateStep S
  have can := GaussianRationalHorner.ofGaussian_canonical (ComplexPhase.numerator one zero) S hS
  have eqStep : Γ ⊢[PRAAx] qsub w z ≐ t :=
    (qsub_congr (centered_vertex_succ J S H (two*S) j hS).eqSymm (.eqRefl _)).eqTrans
      (qadd_sub_cancel z t can)
  exact scheduled_derivative_error_at_step q o J k z w t (inverseOrdinateStep S) S hq ho hS
    (right_vertex_admitted J S H j hS (le_of_lt hj) hH)
    (right_vertex_admitted J S H (succ j) hS hj hH)
    eqStep (step_bound S hS) (ordinate_step_inverse S hS)

/-- Refining the original mesh decreases the actual forward quotient
error at the identical original derivative query. -/
theorem scheduled_refined_right_derivative_error (q o J k S H j m : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hm : Γ ⊢[PRAAx] le one m)
    (hj : Γ ⊢[PRAAx] lt j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let C := tableAt q o J k (coefficientPrecisionFor q J k)
    let z := centeredVertex J S H (two*S) j
    let T := S*m
    let z' := centeredVertex J T H (two*T) (j*m)
    let w' := centeredVertex J T H (two*T) (succ (j*m))
    let R := outerNumerator J
    Γ ⊢[PRAAx] distanceBounded
      (qmul (inverseOrdinateStep T) (qsub (evaluate C w') (evaluate C z')))
      (GaussianRationalHornerDerivative.evaluate C z) (magnitude q J*R*R*R) T := by
  intro C z T z' w' R
  have hT : Γ ⊢[PRAAx] le one T := positive_product S m hS hm
  have hj' : Γ ⊢[PRAAx] lt (j*m) (two*(T*H)) :=
    lt_congr (.eqRefl _) (by dsimp only [T]; ipra_ring) (Order.mul_lt_mul_right hm hj)
  have column : Γ ⊢[PRAAx] centeredVertex J T H ((two*S)*m) (j*m) ≐ z' := by
    ipra_congr (centeredVertex (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl J,.eqRefl T,.eqRefl H,(by dsimp only [T]; ipra_ring),.eqRefl (j*m)]
      using [subst_centeredVertex]
  have same : Γ ⊢[PRAAx] z ≐ z' :=
    (centered_vertex_scale J S H (two*S) j m hS hm).eqTrans column
  have derivative : Γ ⊢[PRAAx] GaussianRationalHornerDerivative.evaluate C z' ≐
      GaussianRationalHornerDerivative.evaluate C z := by
    ipra_congr (GaussianRationalHornerDerivative.evaluate (var 0) (var 1) : PTm 2)
      with [.eqRefl C,same.eqSymm] using [GaussianRationalHornerDerivative.subst_evaluate]
  exact distance_congr (.eqRefl _) derivative (.eqRefl _) (.eqRefl _)
    (scheduled_right_derivative_error q o J k T H (j*m) hq ho hT hj' hH)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorRightDividedDifference
