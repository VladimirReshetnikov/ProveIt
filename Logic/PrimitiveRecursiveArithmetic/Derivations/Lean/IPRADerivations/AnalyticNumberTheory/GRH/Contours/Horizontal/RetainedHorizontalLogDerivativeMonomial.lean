import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalLogDerivativeColumns

/-! The original rational orbit reproduces a derivative monomial at a
common computed precision for any bounded range of boundary degrees. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativeMonomial

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalReciprocal (power bounded_power bounded_product bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalNaturalScale (naturalPoint natural_point_zero)
open GaussianRationalCoefficientRecursion (inversePoint)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (columnSumBody column_sum_at columnFirst)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianBalancedRadiusSyntax (unit unit_positive subst_unit)
open GaussianInitialCoefficientBound (initialBound coefficient_bound)
open GaussianRationalLowCoefficientConvolution (exponent_inside)
open GaussianRootSchedule (binaryLength binary_length_correct)
open CountedDiskPoissonGeometricError (samples sampleCount momentError subst_samples subst_sampleCount)
open RetainedHorizontalLogDerivativeGrid (data gridBody orbitBody orbit_by_degree)
open RetainedHorizontalLogDerivativeColumns (weightedCoefficient column_error)
open RetainedHorizontalLogDerivativeCoefficients (squareTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficientCap (d : PTm n) : PTm n := initialBound (squareTable d) (succ (d+d))
ipra_subst coefficientCap

def columnBudget (a d C : PTm n) : PTm n := two*((C*coefficientCap d)*momentError a)
ipra_subst columnBudget

def sumBudget (a d C : PTm n) : PTm n := succ (d+d)*columnBudget a d C

private theorem weighted_coefficient_bound (d z e : PTm n) (he : Γ ⊢[PRAAx] le e (d+d))
    (hz : Γ ⊢[PRAAx] bounded z one one) :
    Γ ⊢[PRAAx] bounded (weightedCoefficient d z e) (coefficientCap d) one := by
  let K := squareTable d
  let D := d+d
  let i := monus D e
  let B := coefficientCap d
  have hc : Γ ⊢[PRAAx] bounded (LeanProofs.IPRA.Foundations.MasterCertificate.entry K i) B one :=
    GaussianMonicResidualRadius.bounded_of_l1 _ _
      (coefficient_bound K (succ D) i (Order.lt_succ_of_le (Common.monus_le_self _ _)))
  have coeff := bound_congr (exponent_inside K D e he).eqSymm (.eqRefl _) (.eqRefl _) hc
  have p := bound_congr (.eqRefl _) (pw_base_one e) (pw_base_one e)
    (bounded_power z one one e (le_refl one) hz)
  exact bound_congr (.eqRefl _) (Common.mul_one_right B) (one_mul one)
    (bounded_product _ _ B one one one (le_refl one) (le_refl one) coeff p)

private theorem diagonal_value (d z c j N : PTm n) (hd : Γ ⊢[PRAAx] le j (succ d)) :
    Γ ⊢[PRAAx] sum RetainedHorizontalLogDerivativeDiagonal.body (succ (d+d))
      (RetainedHorizontalLogDerivativeDiagonal.data d z c j N) ≐
        RetainedHorizontalLogDerivativeDiagonal.target z c j N := by
  open RetainedHorizontalLogDerivativeDiagonal in
  refine .orE (lt_or_le zero j) ?_ ?_
  · exact diagonal_sum d z c j N Prf.hyp0 hd.wk
  · let Δ := le j zero :: Γ
    have eq : Δ ⊢[PRAAx] j ≐ zero := le_antisymm Prf.hyp0 (zero_le _)
    have sumRead : Δ ⊢[PRAAx] sum body (succ (d+d)) (RetainedHorizontalLogDerivativeDiagonal.data d z c j N) ≐
        sum body (succ (d+d)) (RetainedHorizontalLogDerivativeDiagonal.data d z c zero N) := by
      ipra_congr (sum body (var 0) (RetainedHorizontalLogDerivativeDiagonal.data
        (var 1) (var 2) (var 3) (var 4) (var 5)) : PTm 6)
        with [.eqRefl _, .eqRefl d, .eqRefl z, .eqRefl c, eq, .eqRefl N]
    have targetRead : Δ ⊢[PRAAx] target z c j N ≐ target z c zero N := by
      ipra_congr (target (var 0) (var 1) (var 2) (var 3) : PTm 4) with [.eqRefl z, .eqRefl c, eq, .eqRefl N]
    have targetZero : Δ ⊢[PRAAx] target z c zero N ≐ qzero :=
      (qmul_congr ((qmul_congr (.eqRefl _) ((qmul_congr natural_point_zero (.eqRefl _)).eqTrans
        (qmul_zero_left _))).eqTrans (qmul_zero_right _)) (.eqRefl _)).eqTrans (qmul_zero_left _)
    exact sumRead.eqTrans ((constant_diagonal_zero d z c N).eqTrans (targetRead.eqTrans targetZero).eqSymm)

/-- Accumulate the two signed errors over the actual kernel degree
table and read the exact ordinary diagonal target. -/
theorem orbit_sum_error (a T d z c j C : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z one one) (hc : Γ ⊢[PRAAx] bounded c C one)
    (hd : Γ ⊢[PRAAx] le j (succ d))
    (hL : Γ ⊢[PRAAx] lt (j+succ (d+d)) (sampleCount a))
    (hf : Γ ⊢[PRAAx] le (num 4*unit a*unit a) (unit T)) :
    let N := sampleCount a
    Γ ⊢[PRAAx] distanceBounded (sum orbitBody N (data (samples a T) d z c j))
      (RetainedHorizontalLogDerivativeDiagonal.target z c j N) (sumBudget a d C) (unit T) := by
  let S := samples a T
  let N := sampleCount a
  let M := succ (d+d)
  let X := pairT N (data S d z c j)
  let Y := RetainedHorizontalLogDerivativeDiagonal.data d z c j N
  let A := columnBudget a d C
  have rows : Γ ⊢[PRAAx] termsDistance (columnSumBody gridBody) RetainedHorizontalLogDerivativeDiagonal.body
      M X Y A (unit T) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    let a' := Syn.shift a
    let T' := Syn.shift T
    let D := Syn.shift d
    let Z := Syn.shift z
    let v := Syn.shift c
    let J := Syn.shift j
    let B := Syn.shift C
    let e : PTm (n+1) := var 0
    have ei : Δ ⊢[PRAAx] lt e (succ (D+D)) := by
      simpa only [Δ, e, D, M, Syn.shift, PTm.subst_add, ConciseIPRA.PTm.subst_succ] using
        (Prf.hyp0 : Δ ⊢[PRAAx] lt e (Syn.shift M))
    have z' : Δ ⊢[PRAAx] bounded Z one one := by
      simpa only [Z, Fm.shift, Syn.shift, subst_bounded,
        ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using hz.shift.wk
    have c' : Δ ⊢[PRAAx] bounded v B one := by
      simpa only [v, B, Fm.shift, Syn.shift, subst_bounded,
        ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using hc.shift.wk
    have large : Δ ⊢[PRAAx] lt (J+succ (D+D)) (sampleCount a') := by
      simpa only [J, D, a', Fm.shift, Syn.shift, subst_lt, subst_sampleCount, PTm.subst_add,
        ConciseIPRA.PTm.subst_succ] using hL.shift.wk
    have room : Δ ⊢[PRAAx] lt (J+succ e) (sampleCount a') :=
      lt_of_le_of_lt (add_le_add_left J (Order.succ_le_succ (Order.le_of_lt_succ ei))) large
    have orbitPrecision : Δ ⊢[PRAAx] le (num 4*unit a'*unit a') (unit T') := by
      simpa only [a', T', Fm.shift, Syn.shift, subst_le, PTm.subst_add, PTm.subst_mul, subst_unit,
        PTm.subst_num, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using hf.shift.wk
    have norm := weighted_coefficient_bound D Z e (Order.le_of_lt_succ ei) z'
    have err := column_error a' T' D Z v J e (coefficientCap D) B norm c' room orbitPrecision
    have lhs := column_sum_at (Γ := Δ) gridBody e (sampleCount a') (data (samples a' T') D Z v J)
    have rhs := RetainedHorizontalLogDerivativeDiagonal.body_at (Γ := Δ) D Z v J (sampleCount a') e
    have paid : Δ ⊢[PRAAx] distanceBounded
        (inst2 (columnSumBody gridBody) e (pairT (sampleCount a') (data (samples a' T') D Z v J)))
        (inst2 RetainedHorizontalLogDerivativeDiagonal.body e
          (RetainedHorizontalLogDerivativeDiagonal.data D Z v J (sampleCount a')))
        (columnBudget a' D B) (unit T') :=
      GaussianRationalDistanceOrder.distance_congr lhs.eqSymm rhs.eqSymm (.eqRefl _) (.eqRefl _) err
    simpa only [Δ, a', T', D, Z, v, J, B, e, S, N, X, Y, A, Syn.shift, subst_pairT, subst_samples,
      subst_sampleCount, subst_columnBudget, subst_unit, RetainedHorizontalLogDerivativeGrid.subst_data,
      RetainedHorizontalLogDerivativeDiagonal.subst_data] using paid
  exact GaussianRationalDistanceOrder.distance_congr (orbit_by_degree a T d z c j).eqSymm
    (diagonal_value d z c j N hd) (.eqRefl _) (.eqRefl _)
    (sum_distance (columnSumBody gridBody) RetainedHorizontalLogDerivativeDiagonal.body
      M X Y A (unit T) (unit_positive T) rows)

def orbitMean (a T d z c j : PTm n) : PTm n :=
  let N := sampleCount a
  qmul (inversePoint N) (sum orbitBody N (data (samples a T) d z c j))

def derivativeMonomial (z c j : PTm n) : PTm n :=
  qmul c (qmul (naturalPoint j) (power z (pred j)))

theorem orbit_mean_error (a T d z c j C : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z one one) (hc : Γ ⊢[PRAAx] bounded c C one)
    (hd : Γ ⊢[PRAAx] le j (succ d))
    (hL : Γ ⊢[PRAAx] lt (j+succ (d+d)) (sampleCount a))
    (hf : Γ ⊢[PRAAx] le (num 4*unit a*unit a) (unit T)) :
    Γ ⊢[PRAAx] distanceBounded (orbitMean a T d z c j) (derivativeMonomial z c j)
      (sumBudget a d C) (sampleCount a*unit T) := by
  let N := sampleCount a
  have hN : Γ ⊢[PRAAx] le one N := unit_positive _
  exact GaussianRationalDistanceOrder.distance_congr (.eqRefl _)
    (RetainedHorizontalLogDerivativeDiagonal.normalized_target z c j N hN) (one_mul _) (.eqRefl _)
    (GaussianRationalRoundedPower.distance_mul_left hN (unit_positive T)
      (GaussianRationalDivisionByNatural.inverse_bound N hN) (orbit_sum_error a T d z c j C hz hc hd hL hf))

def level (d J : PTm n) : PTm n := binaryLength (succ (J+succ (d+d)))

def precision (d J C k : PTm n) : PTm n :=
  let a := level d J
  binaryLength (num 4*unit a*unit a+sumBudget a d C*unit k)

/-- The same computed orbit serves every boundary degree up to (J)
and every coefficient with norm at most (C). -/
theorem paid_orbit_mean (d J z c j C k : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z one one) (hc : Γ ⊢[PRAAx] bounded c C one)
    (hj : Γ ⊢[PRAAx] le j J) (hd : Γ ⊢[PRAAx] le j (succ d)) :
    Γ ⊢[PRAAx] distanceBounded (orbitMean (level d J) (precision d J C k) d z c j)
      (derivativeMonomial z c j) one (unit k) := by
  let a := level d J
  let T := precision d J C k
  let N := sampleCount a
  let A := num 4*unit a*unit a
  let B := sumBudget a d C*unit k
  have hN : Γ ⊢[PRAAx] le one N := unit_positive _
  have hU : Γ ⊢[PRAAx] le one (unit T) := unit_positive _
  have enough := (binary_length_correct (Γ := Γ) (succ (J+succ (d+d)))).andE₁
  have gap : Γ ⊢[PRAAx] lt (j+succ (d+d)) N :=
    le_trans (Order.succ_le_succ (add_le_add_right (succ (d+d)) hj))
      (le_trans enough (pw_le_pw_exp Common.one_le_two (le_succ_self a)))
  have pay := (binary_length_correct (Γ := Γ) (A+B)).andE₁
  have support : Γ ⊢[PRAAx] le A (unit T) := le_trans (le_add_right A B) pay
  have budget : Γ ⊢[PRAAx] le B (N*unit T) :=
    le_trans (le_trans (le_add_left B A) pay)
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit T) hN))
  exact GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _
    (GaussianRationalHorner.positive_product _ _ hN hU) (unit_positive k)
    (le_congr (.eqRefl _) (one_mul _).eqSymm budget)
    (orbit_mean_error a T d z c j C hz hc hd gap support)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativeMonomial
