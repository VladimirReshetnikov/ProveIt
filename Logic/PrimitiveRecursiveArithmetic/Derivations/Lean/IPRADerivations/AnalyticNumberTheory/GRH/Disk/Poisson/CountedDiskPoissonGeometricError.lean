import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonGeometricMean
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalSingleSlotSum
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalDivisionByNatural
import IPRADerivations.Analysis.Polynomials.Coefficients.Operations.GaussianRationalCoefficientRecursion
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule

/-! # Error of the finite geometric reproducing mean -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonGeometricError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qzero qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalReciprocal (power bound_congr bounded_power bounded_product_one_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianReconstructionRoots (distance_zero_iff)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product)
open GaussianRationalCoefficientRecursion (inversePoint scale_recovery)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalFubini (column columnSumBody columnFirst column_sum_at)
open GaussianRationalSingleSlotSum (slot slotBody slotSum slot_at slot_hit slot_miss sum_slot)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianBalancedRadiusSyntax (unit unit_positive subst_unit)
open GaussianRationalDyadicOrbit (rotation rotation_unit subst_rotation)
open CountedDiskRationalOrbitRows (orbitRows subst_orbitRows)
open CountedDiskMixedOrbitMoments (mixedSum dyadic_mixed_bounds orbit_mixed_diagonal)
open CountedDiskPoissonGeometricMean (geometricSum geometric_sum_by_degree gridBody gridData grid_column subst_gridData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sampleCount (a : PTm n) : PTm n := unit (succ a)
def samples (a T : PTm n) : PTm n := orbitRows (rotation a T) (sampleCount a)
def momentError (a : PTm n) : PTm n := num 8*unit a*unit a*unit a
def target (a w e : PTm n) : PTm n := qmul (power w e) (naturalPoint (sampleCount a))

ipra_subst sampleCount
ipra_subst samples
ipra_subst momentError
ipra_subst target

private theorem earlier_moment (a T e j : PTm n)
    (h : Γ ⊢[PRAAx] lt j e) (he : Γ ⊢[PRAAx] lt e (sampleCount a))
    (hf : Γ ⊢[PRAAx] le (num 4*unit a*unit a) (unit T)) :
    Γ ⊢[PRAAx] bounded (mixedSum (samples a T) (sampleCount a) e j) (momentError a) (unit T) := by
  let d := monus e j
  have split : Γ ⊢[PRAAx] e ≐ d+j := (eq_add_of_le (le_of_lt h)).eqTrans (add_comm j d)
  have paid := dyadic_mixed_bounds a T d j (Common.one_le_monus_of_lt j e h)
    (lt_of_le_of_lt (Common.monus_le_self e j) he) hf
  have read : Γ ⊢[PRAAx] mixedSum (samples a T) (sampleCount a) (d+j) j ≐
      mixedSum (samples a T) (sampleCount a) e j := by
    ipra_congr (mixedSum (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl _, .eqRefl _, split.eqSymm, .eqRefl _]
  exact bound_congr read (.eqRefl _) (.eqRefl _) paid.andE₁

private theorem later_moment (a T e j : PTm n)
    (h : Γ ⊢[PRAAx] lt e j) (hj : Γ ⊢[PRAAx] lt j (sampleCount a))
    (hf : Γ ⊢[PRAAx] le (num 4*unit a*unit a) (unit T)) :
    Γ ⊢[PRAAx] bounded (mixedSum (samples a T) (sampleCount a) e j) (momentError a) (unit T) := by
  let d := monus j e
  have split : Γ ⊢[PRAAx] j ≐ d+e := (eq_add_of_le (le_of_lt h)).eqTrans (add_comm e d)
  have paid := dyadic_mixed_bounds a T d e (Common.one_le_monus_of_lt e j h)
    (lt_of_le_of_lt (Common.monus_le_self j e) hj) hf
  have read : Γ ⊢[PRAAx] mixedSum (samples a T) (sampleCount a) e (d+e) ≐
      mixedSum (samples a T) (sampleCount a) e j := by
    ipra_congr (mixedSum (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl _, .eqRefl _, .eqRefl _, split.eqSymm]
  exact bound_congr read (.eqRefl _) (.eqRefl _) paid.andE₂

private theorem weighted_small (a T w e j : PTm n) (hw : Γ ⊢[PRAAx] bounded w one one)
    (h : Γ ⊢[PRAAx] bounded (mixedSum (samples a T) (sampleCount a) e j) (momentError a) (unit T)) :
    Γ ⊢[PRAAx] bounded (column gridBody j (sampleCount a) (gridData (samples a T) w e))
      (momentError a) (unit T) := by
  have p : Γ ⊢[PRAAx] bounded (power w j) one one :=
    bound_congr (.eqRefl _) (pw_base_one j) (pw_base_one j) (bounded_power w one one j (le_refl one) hw)
  exact bound_congr (grid_column (samples a T) w e j (sampleCount a)).eqSymm (one_mul _) (.eqRefl _)
    (bounded_product_one_left (unit_positive T) p h)

/-- Each column differs from its single matching-frequency contribution
by at most the same rational orbit moment error. -/
theorem column_error (a T w e j : PTm n) (hw : Γ ⊢[PRAAx] bounded w one one)
    (he : Γ ⊢[PRAAx] lt e (sampleCount a)) (hj : Γ ⊢[PRAAx] lt j (sampleCount a))
    (hf : Γ ⊢[PRAAx] le (num 4*unit a*unit a) (unit T)) :
    Γ ⊢[PRAAx] distanceBounded (column gridBody j (sampleCount a) (gridData (samples a T) w e))
      (slot j e (target a w e)) (momentError a) (unit T) := by
  let C := column gridBody j (sampleCount a) (gridData (samples a T) w e)
  let W := target a w e
  have omitSlot {Δ : List (Fm PTm n)} (hne : Δ ⊢[PRAAx] neg (j ≐ e))
      (small : Δ ⊢[PRAAx] bounded C (momentError a) (unit T)) :
      Δ ⊢[PRAAx] distanceBounded C (slot j e W) (momentError a) (unit T) :=
    distance_congr (.eqRefl _) (slot_miss j e W hne).eqSymm (.eqRefl _) (.eqRefl _)
      ((distance_zero_iff _ _ _ (unit_positive T)).iffMpr small)
  refine .orE (lt_or_le e j) ?_ ?_
  · have hne : (lt e j :: Γ) ⊢[PRAAx] neg (j ≐ e) :=
      .impI (lt_irrefl e _ (lt_congr (.eqRefl e) Prf.hyp0 Prf.hyp1))
    exact omitSlot hne (weighted_small a T w e j hw.wk (later_moment a T e j Prf.hyp0 hj.wk hf.wk))
  · refine .orE (lt_or_eq_of_le (Prf.hyp0 : (le j e :: Γ) ⊢[PRAAx] le j e)) ?_ ?_
    · have hne : (lt j e :: le j e :: Γ) ⊢[PRAAx] neg (j ≐ e) :=
        .impI (lt_irrefl e _ (lt_congr Prf.hyp0 (.eqRefl e) Prf.hyp1))
      exact omitSlot hne (weighted_small a T w e j hw.wk.wk (earlier_moment a T e j Prf.hyp0 he.wk.wk hf.wk.wk))
    · let Δ := (j ≐ e) :: le j e :: Γ
      have eq : Δ ⊢[PRAAx] j ≐ e := Prf.hyp0
      have read : Δ ⊢[PRAAx] qmul (power w j) (mixedSum (samples a T) (sampleCount a) e j) ≐
          qmul (power w e) (mixedSum (samples a T) (sampleCount a) e e) := by
        ipra_congr (qmul (power (var 0) (var 1)) (mixedSum (var 2) (var 3) (var 4) (var 1)) : PTm 5)
          with [.eqRefl _, eq, .eqRefl _, .eqRefl _, .eqRefl _]
      have hC : Δ ⊢[PRAAx] C ≐ W :=
        (grid_column (samples a T) w e j (sampleCount a)).eqTrans (read.eqTrans
          (qmul_congr (.eqRefl _) (orbit_mixed_diagonal (rotation a T) (sampleCount a) e (rotation_unit a T))))
      exact distance_congr hC.eqSymm (slot_hit j e W eq).eqSymm (.eqRefl _) (.eqRefl _)
        (distance_radius_mono_same (unit_positive T) (zero_le _) (distance_refl_zero W (unit T) (unit_positive T)))

/-- The geometric circle fold reproduces the target monomial with the
actual accumulated dyadic orbit error. The sample count is larger
than every degree in the truncation. -/
theorem geometric_sum_error (a T w e M : PTm n) (hw : Γ ⊢[PRAAx] bounded w one one)
    (he : Γ ⊢[PRAAx] lt e M) (hM : Γ ⊢[PRAAx] le M (sampleCount a))
    (hf : Γ ⊢[PRAAx] le (num 4*unit a*unit a) (unit T)) :
    Γ ⊢[PRAAx] distanceBounded (geometricSum (samples a T) w e (sampleCount a) M)
      (target a w e) (M*momentError a) (unit T) := by
  let S := samples a T
  let N := sampleCount a
  let x := pairT N (gridData S w e)
  let y := pairT e (target a w e)
  have rows : Γ ⊢[PRAAx] termsDistance (columnSumBody gridBody) slotBody M x y (momentError a) (unit T) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    let A := Syn.shift a
    let B := Syn.shift T
    let W := Syn.shift w
    let E := Syn.shift e
    have sw : Δ ⊢[PRAAx] bounded W one one := by
      simpa only [W, Fm.shift, Syn.shift, subst_bounded, ConciseIPRA.PTm.subst_zero,
        ConciseIPRA.PTm.subst_succ] using hw.shift.wk
    have sh : Δ ⊢[PRAAx] le (Syn.shift M) (sampleCount A) := by
      simpa only [A, Fm.shift, Syn.shift, subst_le, subst_sampleCount] using hM.shift.wk
    have es : Δ ⊢[PRAAx] lt E (Syn.shift M) := by
      simpa only [Fm.shift] using (Order.shift_lt he).wk
    have sf : Δ ⊢[PRAAx] le (num 4*unit A*unit A) (unit B) := by
      simpa only [A, B, Fm.shift, Syn.shift, subst_le, PTm.subst_mul, PTm.subst_num, subst_unit] using hf.shift.wk
    have row := column_error A B W E (var 0) sw (lt_of_lt_of_le es sh)
      (lt_of_lt_of_le Prf.hyp0 sh) sf
    have move := distance_congr
      (column_sum_at (Γ := Δ) gridBody (var 0) (sampleCount A) (gridData (samples A B) W E)).eqSymm
      (slot_at (Γ := Δ) E (var 0) (target A W E)).eqSymm (.eqRefl _) (.eqRefl _) row
    simpa only [Δ, x, y, S, N, A, B, W, E, Syn.shift, subst_pairT, subst_gridData, subst_samples,
      subst_sampleCount, subst_target, subst_momentError, subst_unit] using move
  exact distance_congr (geometric_sum_by_degree S w e N M).eqSymm
    (sum_slot e M (target a w e) (qmul_canonical _ _) he)
    (.eqRefl _) (.eqRefl _) (sum_distance _ _ M x y _ _ (unit_positive T) rows)

def geometricMean (a T w e M : PTm n) : PTm n :=
  qmul (inversePoint (sampleCount a)) (geometricSum (samples a T) w e (sampleCount a) M)

/-- Divide both the actual fold and its error by the literal sample count. -/
theorem geometric_mean_error (a T w e M : PTm n) (hw : Γ ⊢[PRAAx] bounded w one one)
    (he : Γ ⊢[PRAAx] lt e M) (hM : Γ ⊢[PRAAx] le M (sampleCount a))
    (hf : Γ ⊢[PRAAx] le (num 4*unit a*unit a) (unit T)) :
    Γ ⊢[PRAAx] distanceBounded (geometricMean a T w e M) (power w e)
      (M*momentError a) (sampleCount a*unit T) := by
  let N := sampleCount a
  let x := power w e
  let c := inversePoint N
  have hN : Γ ⊢[PRAAx] le one N := unit_positive _
  have targetValue : Γ ⊢[PRAAx] qmul c (target a w e) ≐ x :=
    (qmul_congr (.eqRefl c)
      ((qmul_commutative x (naturalPoint N)).eqTrans (natScale_as_product N x).eqSymm)).eqTrans
      (scale_recovery N x hN (GaussianRationalReciprocal.power_canonical w e))
  exact distance_congr (.eqRefl _) targetValue (one_mul _) (.eqRefl _)
    (distance_mul_left hN (unit_positive T) (GaussianRationalDivisionByNatural.inverse_bound N hN)
      (geometric_sum_error a T w e M hw he hM hf))

/-- Compute the orbit precision directly from the truncation order and the requested error. -/
def precision (a M k : PTm n) : PTm n :=
  binaryLength (num 4*unit a*unit a + (M*momentError a)*unit k)

theorem paid_geometric_mean (a w e M k : PTm n) (hw : Γ ⊢[PRAAx] bounded w one one)
    (he : Γ ⊢[PRAAx] lt e M) (hM : Γ ⊢[PRAAx] le M (sampleCount a)) :
    Γ ⊢[PRAAx] distanceBounded (geometricMean a (precision a M k) w e M) (power w e) one (unit k) := by
  let A := num 4*unit a*unit a
  let C := (M*momentError a)*unit k
  let T := precision a M k
  let N := sampleCount a
  have hN : Γ ⊢[PRAAx] le one N := unit_positive _
  have hT : Γ ⊢[PRAAx] le one (unit T) := unit_positive T
  have large : Γ ⊢[PRAAx] le (A+C) (unit T) := (binary_length_correct (A+C)).andE₁
  have hA : Γ ⊢[PRAAx] le A (unit T) := le_trans (le_add_right A C) large
  have hC : Γ ⊢[PRAAx] le C (N*unit T) :=
    le_trans (le_trans (le_add_left C A) large)
      (le_congr (one_mul (unit T)) (.eqRefl _) (mul_le_mul_right (unit T) hN))
  exact GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _
    (GaussianRationalHorner.positive_product _ _ hN hT) (unit_positive k)
    (le_congr (.eqRefl _) (one_mul _).eqSymm hC) (geometric_mean_error a T w e M hw he hM hA)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonGeometricError
