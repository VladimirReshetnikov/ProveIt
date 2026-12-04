import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorDegreeBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianTaylorSplitValueError
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCoefficientCutoff

/-! The actual principal split clock pays its returned polynomial
error on the original integer-radius scorer disk. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorSplitValueError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianPositiveRealArithmetic (numerator natural_representation)
open GaussianRationalDistanceOrder (distance_radius_mono distance_congr norm_from_distance_same)
open GaussianRationalHorner (evaluate qmul_canonical positive_product)
open GaussianRationalL1 (qL1)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianTaylorSplitValueError (buffer_error errorNumerator errorDenominator error_denominator_positive)
open PrincipalTaylorCoefficientCutoff (term_bounded)
open PrincipalTaylorCoefficientProgram (headApprox cutoff scheduledCoefficient body data body_at)
open PrincipalTaylorScheduledTable (scheduled_canonical scheduled_lookup)
open PrincipalTaylorSplit (source source_length status)
open QuadraticTaylorSplit (horizon magnitude diskCost splitStage)
open QuarticTaylorBudgets (anchor_positive coefficientPrecisionFor termCountFor termCountFor_positive strictBinaryLength)
open QuarticTaylorCoefficientProgram (anchor)
open RationalArgmin (rationalLE)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem anchor_three (J : PTm n) : Γ ⊢[PRAAx] le (num 3) (anchor J) := by
  have base : Γ ⊢[PRAAx] le one (J+num 12) :=
    le_trans (Common.one_le_succ (num 11)) (le_add_left _ _)
  have cap : Γ ⊢[PRAAx] le (num 3) (pw two (num 10)) :=
    le_congr (.eqRefl _) (pw_numeral 2 10).eqSymm (le_of_eq_add (d := num 1021) (by ipra_ring))
  exact le_trans cap (le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left (pw two (num 10)) (pw_one_le base two)))

private theorem head_bound (q J s j : PTm n) : Γ ⊢[PRAAx] bounded (headApprox q J s j) two one := by
  let A := anchor J
  let N := cutoff J s
  let p := QuarticTaylorCoefficientProgram.logStage N j (PrincipalTaylorCoefficientProgram.headStage J s)
  let w := PrincipalTaylorCoefficientProgram.summand p q A j one
  let C (L : PTm n) := PrincipalTaylorCoefficientProgram.coefficient L p q A j
  have hN : Γ ⊢[PRAAx] le one N :=
    positive_product _ _ (le_trans (anchor_positive J) (le_add_right _ _)) (unit_positive (succ s))
  have hA : Γ ⊢[PRAAx] le (num 3) A := anchor_three J
  have dist : Γ ⊢[PRAAx] distanceBounded (C N) (C one) one one :=
    PrincipalTaylorCoefficientCutoff.cutoff_distance p q A j one N hA (le_refl one) hN
  have term := term_bounded p q A j one hA (le_refl one)
  have hcan : Γ ⊢[PRAAx] GaussianRationalHorner.canonical w := qmul_canonical _ _
  have read : Γ ⊢[PRAAx] C one ≐ w :=
    GaussianRationalFiniteSum.sum_singleton body (data p q A j) (body_at zero p q A j) hcan
  have first : Γ ⊢[PRAAx] bounded (C one) one one :=
    bound_congr read.eqSymm (.eqRefl _) (one_mul one) term
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (norm_from_distance_same (le_refl one) dist first)

/-- Every coefficient in the literal scheduled principal buffer fits
the original disk magnitude budget. -/
theorem coefficient_bound (q J s j : PTm n) :
    Γ ⊢[PRAAx] bounded (scheduledCoefficient q J s j) (magnitude q J) one := by
  let A := anchor J
  let B := monus one (eqb j zero)
  let R := succ A
  have left := bounded_product_one (Γ := Γ) (radius_bounded (monus A one) one (le_refl one)) (head_bound q J s j)
  have right := bounded_product_one (Γ := Γ) (radius_bounded B one (le_refl one)) (head_bound q J s (monus j one))
  have both := bounded_sum_same _ _ _ _ _ (le_refl one) left right
  have sum : Γ ⊢[PRAAx] le (monus A one*two+B*two) (two*R) := by
    have first := Common.monus_le_self (Γ := Γ) A one
    have next := Common.monus_le_self (Γ := Γ) one (eqb j zero)
    have le := add_le_add₂ (mul_le_mul_right two first) (mul_le_mul_right two next)
    exact le_congr (.eqRefl _) (by unfold R; ipra_ring) le
  have hR : Γ ⊢[PRAAx] le one R := Common.one_le_succ _
  have hq' : Γ ⊢[PRAAx] le one (succ q) := Common.one_le_succ _
  have h₂ : Γ ⊢[PRAAx] le two (pw two (num 11)) :=
    le_congr (.eqRefl _) (pw_numeral 2 11).eqSymm (le_of_eq_add (d := num 2046) (by ipra_ring))
  have step : Γ ⊢[PRAAx] le two (pw two (num 11)*succ q) :=
    le_trans h₂ (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (pw two (num 11)) hq'))
  have square : Γ ⊢[PRAAx] le R (pw R two) :=
    le_congr (Common.mul_one_right R) (Common.pw_two R).eqSymm (mul_le_mul_left R hR)
  exact bounded_radius_mono_one (le_trans sum (le_mul_mono step square)) both

private theorem leading_bound (q J k : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status (source q J k) (horizon q J k) ≐ one) :
    Γ ⊢[PRAAx] rationalLE (qL1 (GaussianTaylorSplitCore.lead (source q J k) (horizon q J k)))
      (fraction (two*magnitude q J) one) := by
  let S := source q J k
  let B := horizon q J k
  let i := GaussianRationalPolynomialDegree.first S B
  let N := termCountFor q J k
  have hN := Common.pos_of_one_le (termCountFor_positive (Γ := Γ) q J k)
  have hi := GaussianRationalPolynomialDegree.found_of_flag_one S B hs
  have hiN : Γ ⊢[PRAAx] lt i N := lt_congr (.eqRefl _) hN.eqSymm hi
  have hic := lt_congr (.eqRefl _) (source_length q J k).eqSymm hi
  have hcanon := GaussianRationalSyntheticDivision.canonical_coefficient_at S i (scheduled_canonical q J k) hic
  have he := (GaussianRationalPolynomialDegree.trimmed_head S B hs).eqTrans
    ((GaussianTranslatedNonconstant.recode_eq _ hcanon).eqTrans (scheduled_lookup q J k i hiN))
  have h := bound_congr he.eqSymm (.eqRefl _) (.eqRefl _)
    (coefficient_bound q J (coefficientPrecisionFor q J k) (monus N (succ i)))
  exact GaussianRationalL1Algebra.qL1_of_bounded _ _ _ (le_refl one) h

theorem split_budget_at (q J k r p : PTm n)
    (hs : Γ ⊢[PRAAx] status q J k ≐ one) (hr : Γ ⊢[PRAAx] le one r)
    (hgain : let N := termCountFor q J (succ k)
      Γ ⊢[PRAAx] le (unit p*pw r N) (pw (succ (anchor J)) N)) :
    let S := source q J (succ k)
    let B := horizon q J (succ k)
    Γ ⊢[PRAAx] le (errorNumerator S B r*unit (succ k+p))
      (one*errorDenominator S B (splitStage q J k)) := by
  let S := source q J (succ k)
  let B := horizon q J (succ k)
  let R := succ (anchor J)
  let t := splitStage q J k
  let d := GaussianTaylorSplitCore.degree S B
  let N := termCountFor q J (succ k)
  let c := qL1 (GaussianTaylorSplitCore.lead S B)
  let A := two*magnitude q J
  let G := diskCost q J k
  let u := strictBinaryLength G
  have htag : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S B ≐ one :=
    (GaussianTaylorSplitCore.returned_status S B t).eqSymm.eqTrans hs
  have hlead : Γ ⊢[PRAAx] rationalLE c (fraction A one) := leading_bound q J (succ k) htag
  have hL := GaussianRationalMetric.comparison_to_cleared _ _ _ _ _ _
    (natural_representation c (GaussianRationalL1.qL1_nonnegative (GaussianTaylorSplitCore.lead S B)))
    (fraction_represents A one (le_refl one)) hlead
  have hC : Γ ⊢[PRAAx] le (numerator c) (A*denominatorOf c) :=
    le_congr (one_mul _) (.eqRefl _) hL
  have hD : Γ ⊢[PRAAx] le (succ d) N :=
    le_congr (.eqRefl _) (Common.pos_of_one_le (termCountFor_positive q J (succ k))).eqSymm
      (Common.succ_le_succ (GaussianRationalPolynomialDegree.degree_le S B))
  have base : Γ ⊢[PRAAx] le ((unit p*pw r (succ d))*numerator c) (G*denominatorOf c) := by
    have pR := le_trans (mul_le_mul_left (unit p) (pw_le_pw_exp hr hD)) hgain
    have x := le_mul_mono pR hC
    have cap : Γ ⊢[PRAAx] le (A*pw R N) G :=
      mul_le_mul_right _ (mul_le_mul_left two (le_succ_self (magnitude q J)))
    exact le_trans (le_congr (.eqRefl _) (by ipra_ring) x) (mul_le_mul_right _ cap)
  have hbin : Γ ⊢[PRAAx] le G (unit u) :=
    le_trans (le_trans (Common.le_add_monus G one) (add_le_add_right _ Common.one_le_two))
      (GaussianRootSchedule.binary_length_correct _).andE₁
  have hmul := mul_le_mul_right (unit (succ k))
    (le_trans base (mul_le_mul_right (denominatorOf c) hbin))
  have reorder : Γ ⊢[PRAAx] (unit u*denominatorOf c)*unit (succ k) ≐
      one*(denominatorOf c*(pw two (succ k)*pw two u)) := by
    change Γ ⊢[PRAAx] (pw two u*denominatorOf c)*pw two (succ k) ≐ _
    ipra_ring
  have eq : Γ ⊢[PRAAx] (unit u*denominatorOf c)*unit (succ k) ≐ one*errorDenominator S B t :=
    reorder.eqTrans (congrMul (.eqRefl _) (congrMul (.eqRefl _) (pw_add two (succ k) u).eqSymm))
  have changeRadius : Γ ⊢[PRAAx] ((unit p*pw r (succ d))*numerator c)*unit (succ k) ≐
      errorNumerator S B r*unit (succ k+p) := by
    refine (show Γ ⊢[PRAAx] _ ≐ (pw r (succ d)*numerator c)*(unit (succ k)*unit p) from by ipra_ring).eqTrans ?_
    exact congrMul (.eqRefl _) (pw_add two (succ k) p).eqSymm
  exact le_congr changeRadius eq hmul

theorem split_budget (q J k : PTm n) (hs : Γ ⊢[PRAAx] status q J k ≐ one) :
    let S := source q J (succ k)
    let B := horizon q J (succ k)
    Γ ⊢[PRAAx] le (errorNumerator S B (succ (anchor J))*unit (succ k))
      (one*errorDenominator S B (splitStage q J k)) := by
  let N := termCountFor q J (succ k)
  let r := succ (anchor J)
  have gain : Γ ⊢[PRAAx] le (unit zero*pw r N) (pw r N) :=
    le_congr ((congrMul (pw_zero two) (.eqRefl _)).eqTrans (one_mul _)).eqSymm (.eqRefl _) (le_refl _)
  exact le_congr (congrMul (.eqRefl _) (congrAp2 powF (add_zero _) (.eqRefl _))) (.eqRefl _)
    (split_budget_at q J k r zero hs (Common.one_le_succ _) gain)

/-- A successful original principal split compares to its own literal
source at the accuracy paid by its existing stage. -/
theorem scheduled_error (q J k z : PTm n) (hs : Γ ⊢[PRAAx] status q J k ≐ one)
    (hz : Γ ⊢[PRAAx] bounded z (succ (anchor J)) one) :
    let S := source q J (succ k)
    let B := horizon q J (succ k)
    Γ ⊢[PRAAx] distanceBounded (evaluate S z)
      (evaluate (GaussianTaylorSplitCore.returnedPolynomial S B (splitStage q J k)) z)
      one (unit (succ k)) := by
  let S := source q J (succ k)
  let B := horizon q J (succ k)
  let t := splitStage q J k
  have htag : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S B ≐ one :=
    (GaussianTaylorSplitCore.returned_status S B t).eqSymm.eqTrans hs
  exact distance_radius_mono _ _ _ _ _ _ (error_denominator_positive S B t) (unit_positive (succ k))
    (split_budget q J k hs)
    (buffer_error S B t z _ (source_length q J (succ k)) htag (Common.one_le_succ _) hz)

/-- The original term count buys a second copy of the split
precision at the actual counted chart, whose norm is at most the anchor. -/
theorem scheduled_inner_error (q J k z : PTm n) (hs : Γ ⊢[PRAAx] status q J k ≐ one)
    (hz : Γ ⊢[PRAAx] bounded z (anchor J) one) :
    let S := source q J (succ k)
    let B := horizon q J (succ k)
    Γ ⊢[PRAAx] distanceBounded (evaluate S z)
      (evaluate (GaussianTaylorSplitCore.returnedPolynomial S B (splitStage q J k)) z)
      one (unit (two*succ k)) := by
  let A := anchor J
  let V := RetainedTaylorDegreeBudget.blockSize J
  let M := magnitude q J
  let K := succ k
  let T := K+strictBinaryLength (two*M*V)
  let S := source q J K
  let B := horizon q J K
  let t := splitStage q J k
  have hA := anchor_positive (Γ := Γ) J
  have hV : Γ ⊢[PRAAx] le (succ A) V := by
    unfold V RetainedTaylorDegreeBudget.blockSize
    refine le_congr (.eqRefl _) (congrMul (pw_numeral 2 7) (.eqRefl _)).eqSymm ?_
    ipra_le sl hA+126*sl (zero_le A)
  have raw := RetainedTaylorDegreeBudget.block_power A V T hV
  have small := GaussianExponentialReference.unit_monotone (Γ := Γ) (le_add_right K (strictBinaryLength (two*M*V)))
  have gain : Γ ⊢[PRAAx] le (unit K*pw A (termCountFor q J K)) (pw (succ A) (termCountFor q J K)) :=
    le_trans (mul_le_mul_right (pw A (V*T)) small) raw
  have hs' : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S B ≐ one :=
    (GaussianTaylorSplitCore.returned_status S B t).eqSymm.eqTrans hs
  have scale := split_budget_at q J k A K hs hA gain
  have dist := distance_radius_mono _ _ _ _ _ _ (error_denominator_positive S B t)
    (unit_positive (K+K)) scale (buffer_error S B t z A (source_length q J K) hs' hA hz)
  exact distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] K+K ≐ two*K) (.eqRefl _)) dist

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorSplitValueError
