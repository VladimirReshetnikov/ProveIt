import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskLogDeficit
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalLogDerivativeReproduction

/-! The center and unweighted boundary mean of the actual logarithm deficit
on the same orbit used for its derivative estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskLogMean

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianUniformFiniteSumBound (summandsBounded)
open GaussianBalancedRadiusSyntax (coefficient unit unit_positive subst_unit)
open GaussianInitialCoefficientBound (coefficient_bound initial_positive)
open GaussianRootSchedule (binary_length_correct binaryLength)
open GaussianRationalDyadicOrbit (rotation degree_sum)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open CountedDiskRationalOrbitRows (orbit_row_sum)
open CountedDiskPoissonGeometricError (samples sampleCount momentError subst_samples subst_sampleCount subst_momentError)
open CountedDiskCircularPowerExpansion (weightedBody weightedData weighted_at subst_weightedData)
open CountedDiskBlaschkeCircularMean (circularMean)
open CountedDiskCircularMeanError (center_distance)
open RetainedHorizontalLogDerivativeMonomial (level precision sumBudget columnBudget)
open RetainedHorizontalLogDerivativePolynomial (coefficientCap subst_coefficientCap reserve)
open RetainedHorizontalLogDerivativeReproduction (kernelDegree kernelPrecision)
open RetainedHorizontalSelectedDiskLogDeficit (deficit degree charge deficit_length deficit_center charge_upper)
open RationalArgmin (rationalLE rationalLE_congr transitive reflexive)
open RationalArithmetic (add)
open GaussianEuclideanDistanceName (fraction)
open CountedDiskAffineNormMargin (fraction_order)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orbitMean (a T C : PTm n) : PTm n := circularMean C (samples a T) (sampleCount a)

/-- At a supplied finite rational orbit, pay the nonconstant moments
with the actual polynomial coefficient bound. -/
theorem center_error (a T C J : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ J)
    (hj : Γ ⊢[PRAAx] lt J (sampleCount a))
    (hf : Γ ⊢[PRAAx] le (num 4*unit a*unit a) (unit T)) :
    Γ ⊢[PRAAx] distanceBounded (evaluate C qzero) (orbitMean a T C)
      (J*(coefficientCap C J*momentError a)) (sampleCount a*unit T) := by
  let S := samples a T
  let N := sampleCount a
  let B := coefficientCap C J
  let V := unit T
  let W := weightedData C J S N
  have rows : Γ ⊢[PRAAx] summandsBounded (shiftBody weightedBody) J W (B*momentError a) V := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift J) :: Γ.map Fm.shift
    let A := Syn.shift a
    let P := Syn.shift T
    let R := Syn.shift C
    let B' := Syn.shift J
    let i : PTm (n+1) := var 0
    let j := succ i
    let Q := sampleCount A
    let D := coefficientCap R B'
    let Y := samples A P
    have hi : Δ ⊢[PRAAx] le j B' := Prf.hyp0
    have hJ : Δ ⊢[PRAAx] lt B' Q := by
      simpa only [Δ, B', Q, A, Fm.shift, Syn.shift, subst_lt, subst_sampleCount] using hj.shift.wk
    have hF : Δ ⊢[PRAAx] le (num 4*unit A*unit A) (unit P) := by
      simpa only [A, P, Fm.shift, Syn.shift, subst_le, PTm.subst_mul, subst_unit,
        PTm.subst_num, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using hf.shift.wk
    have q := degree_sum A P j (Common.one_le_succ i) (lt_of_le_of_lt hi hJ) hF
    have read := orbit_row_sum (Γ := Δ) (rotation A P) Q j
    have moment := bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) q
    have coefficientBound : Δ ⊢[PRAAx] bounded (coefficient R B' j) D one :=
      GaussianMonicResidualRadius.bounded_of_l1 _ _ (coefficient_bound R (succ B') (monus B' j)
        (Order.lt_succ_of_le (Common.monus_le_self _ _)))
    have result : Δ ⊢[PRAAx] bounded (inst2 (shiftBody weightedBody) i (weightedData R B' Y Q))
        (D*momentError A) (unit P) := by
      rw [inst2_shiftBody]
      exact bound_congr (weighted_at R B' Y Q j).eqSymm (.eqRefl _) (one_mul _)
        (bounded_product _ _ D one (momentError A) (unit P) (le_refl one) (unit_positive P) coefficientBound moment)
    simpa only [Δ, A, P, R, B', i, Q, D, Y, W, S, N, B, V, Syn.shift, subst_weightedData, subst_samples,
      subst_sampleCount, subst_coefficientCap, subst_momentError, subst_unit, PTm.subst_mul] using result
  exact center_distance C J S N (B*momentError a) V hC (unit_positive _) (unit_positive _) rows

/-- The same computed orbit used for derivative reproduction already
pays the error of its unweighted boundary mean. -/
theorem shared_orbit_center_error (C J D k : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ J) (hd : Γ ⊢[PRAAx] le J (succ D)) :
    let a := level D J
    let T := precision D J (coefficientCap C J) k
    Γ ⊢[PRAAx] distanceBounded (evaluate C qzero) (orbitMean a T C) one (unit k) := by
  let a := level D J
  let B := coefficientCap C J
  let K := RetainedHorizontalLogDerivativeMonomial.coefficientCap D
  let T := precision D J B k
  let N := sampleCount a
  let V := unit T
  let E := momentError a
  let A := num 4*unit a*unit a
  let C' := sumBudget a D B*unit k
  have hN : Γ ⊢[PRAAx] le one N := unit_positive _
  have hV : Γ ⊢[PRAAx] le one V := unit_positive _
  have enough := (binary_length_correct (Γ := Γ) (succ (J+succ (D+D)))).andE₁
  have hj : Γ ⊢[PRAAx] lt J N :=
    le_trans (Order.succ_le_succ (le_add_right J (succ (D+D))))
      (le_trans enough (pw_le_pw_exp Common.one_le_two (le_succ_self a)))
  have pay := (binary_length_correct (Γ := Γ) (A+C')).andE₁
  have hA : Γ ⊢[PRAAx] le A V := le_trans (le_add_right A C') pay
  have hC' : Γ ⊢[PRAAx] le C' (N*V) :=
    le_trans (le_trans (le_add_left C' A) pay)
      (le_congr (one_mul V) (.eqRefl _) (mul_le_mul_right V hN))
  have hK : Γ ⊢[PRAAx] le one K := initial_positive _ _
  have hBK : Γ ⊢[PRAAx] le B (two*(B*K)) :=
    le_trans (le_congr (Common.mul_one_right B) (.eqRefl _) (mul_le_mul_left B hK))
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (B*K) Common.one_le_two))
  have order : Γ ⊢[PRAAx] le (J*(B*E)) (sumBudget a D B) :=
    le_congr (.eqRefl _) (by dsimp only [sumBudget,columnBudget,K,E]; ipra_ring)
      (LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono
        (le_trans hd (Order.succ_le_succ (le_add_right D D))) (mul_le_mul_right E hBK))
  exact distance_radius_mono _ _ _ _ _ _
    (GaussianRationalHorner.positive_product _ _ hN hV) (unit_positive k)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans (mul_le_mul_right (unit k) order) hC'))
    (center_error a T C J hC hj hA)

/-- Preserve the exact rational center cap and the paid mean error on
the same counted orbit. -/
theorem shared_orbit_charge_bound_of_center_at_precision (C d B D k : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hd : Γ ⊢[PRAAx] le d (succ D))
    (cap : Γ ⊢[PRAAx] rationalLE (fstT (evaluate C qzero)) B) :
    let a := level D d
    let T := precision D d (coefficientCap C d) k
    Γ ⊢[PRAAx] rationalLE (fstT (orbitMean a T C)) (add B (fraction one (unit k))) := by
  let a := level D d
  let T := precision D d (coefficientCap C d) k
  let x := orbitMean a T C
  let c := evaluate C qzero
  let U := unit k
  have hU : Γ ⊢[PRAAx] le one U := unit_positive k
  have err := shared_orbit_center_error C d D k hC hd
  have scalar := GaussianNamedPositiveExponentialOrder.scalar_coordinate_distance x c one U hU
    (distance_symmetric c x one U hU err)
  have upper := RationalConvexEndpointBudget.order_of_upper _ _ _ _ hU
    (RationalValueBounds.upper_of_radius _ _ _ _ scalar)
  exact transitive upper (GaussianRationalSyntheticBounds.add_monotone _ _ _ _ cap (RationalArgmin.reflexive _))

/-- The matching mean of a finite polynomial costs at most
one beyond the cap at its center. This is the scalar real coordinate of the
unweighted mean on the exact derivative orbit. -/
theorem shared_orbit_charge_bound_of_center (C d B D k : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hd : Γ ⊢[PRAAx] le d (succ D))
    (cap : Γ ⊢[PRAAx] rationalLE (fstT (evaluate C qzero)) (fraction (succ B) one)) :
    let a := level D d
    let T := precision D d (coefficientCap C d) k
    Γ ⊢[PRAAx] rationalLE (fstT (orbitMean a T C)) (fraction (succ (succ B)) one) := by
  let U := unit k
  let b := fraction (succ B) one
  let y := fraction one U
  have hU : Γ ⊢[PRAAx] le one U := unit_positive k
  have upper := shared_orbit_charge_bound_of_center_at_precision C d b D k hC hd cap
  have errCap : Γ ⊢[PRAAx] rationalLE y (fraction one one) :=
    fraction_order _ _ _ _ hU (le_refl one) (le_congr (one_mul one).eqSymm (one_mul U).eqSymm hU)
  have sum := GaussianRationalSyntheticBounds.add_monotone _ _ _ _ (RationalArgmin.reflexive b) errCap
  have endValue : Γ ⊢[PRAAx] add b (fraction one one) ≐ fraction (succ (succ B)) one :=
    (CountedDiskDyadicLog.same_fraction_add (succ B) one one (le_refl one)).eqTrans
      (RationalNonnegativePowers.fraction_congr (succ_eq_add_one (succ B)).eqSymm (.eqRefl one))
  exact transitive upper (rationalLE_congr (.eqRefl _) endValue sum)

theorem center_charge_cap (J R B : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] rationalLE (fstT (evaluate (deficit J R B top) qzero)) (fraction (succ B) one) := by
  have read : Γ ⊢[PRAAx] fstT (evaluate (deficit J R B top) qzero) ≐
      RationalArithmetic.recode (charge J R B top) :=
    (congrFst (deficit_center J R B top)).eqTrans (fst_pair _ _)
  exact rationalLE_congr read.eqSymm (.eqRefl _)
    (transitive (RationalArgmin.eq_le (RationalArithmetic.recode_equal (charge J R B top)))
      (charge_upper J R B top))

theorem shared_orbit_charge_bound (J R B D k : PTm n) (top : Bool)
    (hd : Γ ⊢[PRAAx] le (degree J R B top) (succ D)) :
    let d := degree J R B top
    let C := deficit J R B top
    let a := level D d
    let T := precision D d (coefficientCap C d) k
    Γ ⊢[PRAAx] rationalLE (fstT (orbitMean a T C)) (fraction (succ (succ B)) one) := by
  exact shared_orbit_charge_bound_of_center _ _ B D k (deficit_length J R B top) hd
    (center_charge_cap J R B top)

private theorem paid_kernel_degree_fits (C d k : PTm n) :
    Γ ⊢[PRAAx] le d (succ (kernelDegree C d k)) := by
  let D := kernelDegree C d k
  let p := kernelPrecision C d k
  let B' := RetainedHorizontalLogDerivativeReproduction.boundaryCap C d
  have hP : Γ ⊢[PRAAx] le one (RetainedHorizontalLogDerivativeSeries.order p) :=
    GaussianRationalHorner.positive_product _ _ (Common.one_le_succ (num 13))
      (le_trans (Common.one_le_succ (num 11)) (le_add_left (num 12) p))
  have hd : Γ ⊢[PRAAx] le d (succ D) := le_congr (.eqRefl _) (Common.pos_of_one_le hP)
    (le_trans (le_add_left d (succ k+binaryLength B'))
      (le_trans (le_add_right p (num 12))
        (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (p+num 12) (Common.one_le_succ (num 13))))))
  exact hd

/-- The paid derivative orbit retains the rational center budget and
its actual dyadic approximation error. -/
theorem paid_orbit_charge_bound_of_center_at_precision (C d B k : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (cap : Γ ⊢[PRAAx] rationalLE (fstT (evaluate C qzero)) B) :
    let D := kernelDegree C d k
    let a := level D d
    let T := precision D d (coefficientCap C d) (reserve d (succ k))
    Γ ⊢[PRAAx] rationalLE (fstT (orbitMean a T C)) (add B (fraction one (unit (reserve d (succ k))))) := by
  let D := kernelDegree C d k
  have hd := paid_kernel_degree_fits (Γ := Γ) C d k
  exact shared_orbit_charge_bound_of_center_at_precision C d B D (reserve d (succ k)) hC hd cap

/-- At the very orbit used by the paid exact derivative kernel, the
real mean of the finite polynomial is bounded by (B+2). -/
theorem paid_orbit_charge_bound_of_center (C d B k : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (cap : Γ ⊢[PRAAx] rationalLE (fstT (evaluate C qzero)) (fraction (succ B) one)) :
    let D := kernelDegree C d k
    let a := level D d
    let T := precision D d (coefficientCap C d) (reserve d (succ k))
    Γ ⊢[PRAAx] rationalLE (fstT (orbitMean a T C)) (fraction (succ (succ B)) one) := by
  let D := kernelDegree C d k
  have hd := paid_kernel_degree_fits (Γ := Γ) C d k
  exact shared_orbit_charge_bound_of_center C d B D (reserve d (succ k)) hC hd cap

theorem paid_orbit_charge_bound (J R B k : PTm n) (top : Bool) :
    let d := degree J R B top
    let C := deficit J R B top
    let D := kernelDegree C d k
    let a := level D d
    let T := precision D d (coefficientCap C d) (reserve d (succ k))
    Γ ⊢[PRAAx] rationalLE (fstT (orbitMean a T C)) (fraction (succ (succ B)) one) := by
  exact paid_orbit_charge_bound_of_center _ _ B k (deficit_length J R B top)
    (center_charge_cap J R B top)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskLogMean
