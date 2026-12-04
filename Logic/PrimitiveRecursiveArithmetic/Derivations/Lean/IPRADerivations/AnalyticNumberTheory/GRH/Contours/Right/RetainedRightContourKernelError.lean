import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourRootSum
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference
import IPRADerivations.Analysis.Names.Scaling.GaussianNamedNaturalScale
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement

/-!
# Quantitative phase precision of the actual sampled right-contour weights
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourKernelError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RetainedRightContourRootSum (kernel rowWeight rowCount contourStep weightRows weight_lookup
  kernelDenominator kernel_denominator_lower)
open GaussianRationalHorner (qmul ofGaussian_represents positive_product)
open GaussianRationalMetric (bounded distanceBounded subst_distanceBounded)
open GaussianRationalReciprocal (reciprocal bound_congr)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalNaturalScale (natScale naturalPoint natScale_as_product)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalSumSegments (segment segment_lookup subst_segment)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open QuarticTaylorBudgets (strictBinaryLength)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Sum of the two exact cubic multipliers of the phase samples. -/
def phaseBudget (y h : PTm n) : PTm n := pw (y+h) (num 3)+pw y (num 3)

/-- Positive denominator for the resulting right-row phase error. -/
def phaseDenominator (h S p : PTm n) : PTm n := S*(num 6*h*unit p)

ipra_subst phaseBudget
ipra_subst phaseDenominator

private theorem cubic_phase_later (p t N S H j : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hpt : Γ ⊢[PRAAx] le p t) :
    Γ ⊢[PRAAx] distanceBounded
      (natScale (pw N (num 3)) (ComplexPhase.sample t N (S*H) j S))
      (natScale (pw N (num 3)) (ComplexPhase.sample p N (S*H) j S)) (pw N (num 3)) (unit p) := by
  let a := pw N (num 3)
  let u := ComplexPhase.sample t N (S*H) j S
  let v := ComplexPhase.sample p N (S*H) j S
  exact distance_congr (natScale_as_product a u).eqSymm (natScale_as_product a v).eqSymm
    (Common.mul_one_right a) (.eqRefl _)
    (distance_mul_left_one (unit_positive p) (GaussianNamedNaturalScale.natural_point_bound a)
      (ComplexPhase.later_error p t N (S*H) j S hN hpt))

theorem kernel_later (p t y h S H j : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hpt : Γ ⊢[PRAAx] le p t) :
    Γ ⊢[PRAAx] distanceBounded (kernel t y h S H j) (kernel p y h S H j)
      (phaseBudget y h) (num 6*h*unit p) := by
  let D := kernelDenominator h S H j
  let U := phaseBudget y h
  let f := fun s N => natScale (pw N (num 3)) (ComplexPhase.sample s N (S*H) j S)
  let a := GaussianRationalMetric.qsub (f t (y+h)) (f t y)
  let b := GaussianRationalMetric.qsub (f p (y+h)) (f p y)
  have hY := le_trans hy (le_add_right y h)
  have diff : Γ ⊢[PRAAx] distanceBounded a b U (unit p) :=
    GaussianNamedDifference.difference_distance _ _ _ _ _ _ _ (unit_positive p)
      (cubic_phase_later p t (y+h) S H j hY hpt) (cubic_phase_later p t y S H j hy hpt)
  have h₆h : Γ ⊢[PRAAx] le one (num 6*h) := positive_product _ _ (Common.one_le_succ (num 5)) hh
  have recip : Γ ⊢[PRAAx] bounded (reciprocal D) one (num 6*h) :=
    GaussianRationalLowerBounds.inverse_bound _ _ _ h₆h (le_refl one) (kernel_denominator_lower h S H j hS)
  exact distance_congr (GaussianRationalPowerAlgebra.qmul_commutative (reciprocal D) a)
    (GaussianRationalPowerAlgebra.qmul_commutative (reciprocal D) b) (one_mul U) (.eqRefl _)
    (distance_mul_left h₆h (unit_positive p) recip diff)

theorem contour_step_bound (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (contourStep S) one S := by
  let I := ComplexPhase.numerator (one : PTm n) zero
  have e : Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq I ≐ one := by
    apply deriveNat
    dsimp only [I,ComplexPhase.numerator]
    rw [ComplexLogarithmRemainder.normSq_code,ZT.toZ_ofNat,ZT.toZ]
    ipra_simps
    ring
  exact GaussianRationalMetric.bounded_of_same_denominator hS (ofGaussian_represents I S hS)
    (le_congr e.eqSymm (one_mul one).eqSymm (le_refl one))

/-- At each literal row, additional phase precision changes the oriented
weight by at most (Y³+y³)/(6h S 2^p). -/
theorem weight_later (p t y h S H j : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hpt : Γ ⊢[PRAAx] le p t) :
    Γ ⊢[PRAAx] distanceBounded (rowWeight t y h S H j) (rowWeight p y h S H j)
      (phaseBudget y h) (phaseDenominator h S p) := by
  have hd : Γ ⊢[PRAAx] le one (num 6*h*unit p) :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 5)) hh) (unit_positive p)
  exact distance_congr (.eqRefl _) (.eqRefl _) (one_mul _) (.eqRefl _)
    (distance_mul_left hS hd (contour_step_bound S hS) (kernel_later p t y h S H j hy hh hS hpt))


private def tableBody : PTm 2 := entry (var 1) (var 0)

private theorem table_body_at (C i : PTm n) : inst2 tableBody i C = entry C i := by
  simp only [inst2,tableBody,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

/-- The exact sum of the oriented sampled weights of a contiguous window
of the original right mesh. -/
def windowWeight (p y h S H a M : PTm n) : PTm n :=
  GaussianRationalFiniteSum.sum tableBody M (segment (weightRows p y h S H) a M)

/-- Phase retiming changes a literal window sum by no more than the row
error multiplied by the exact count of sampled rows. -/
theorem window_later (p t y h S H a M : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hpt : Γ ⊢[PRAAx] le p t)
    (hbox : Γ ⊢[PRAAx] le (a+M) (rowCount S H)) :
    Γ ⊢[PRAAx] distanceBounded (windowWeight t y h S H a M) (windowWeight p y h S H a M)
      (M*phaseBudget y h) (phaseDenominator h S p) := by
  let W := fun u => segment (weightRows u y h S H) a M
  have hd : Γ ⊢[PRAAx] le one (phaseDenominator h S p) :=
    positive_product _ _ hS
      (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 5)) hh) (unit_positive p))
  refine sum_distance tableBody tableBody M (W t) (W p) (phaseBudget y h) (phaseDenominator h S p)
    hd (.allI (.impI ?_))
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let j := s a+i
  let Δ := lt i (s M) :: Γ.map Fm.shift
  have box : Δ ⊢[PRAAx] le (s a+s M) (rowCount (s S) (s H)) := by
    simpa only [Δ,Fm.shift,Syn.shift,s,subst_le,PTm.subst_add,RetainedRightContourRootSum.subst_rowCount]
      using hbox.shift.wk
  have hj : Δ ⊢[PRAAx] lt j (rowCount (s S) (s H)) :=
    le_trans (le_congr (add_succ (s a) i) (.eqRefl _)
      (add_le_add_left (s a) (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s M)))) box
  have e (u : PTm n) : Δ ⊢[PRAAx]
      entry (segment (weightRows (s u) (s y) (s h) (s S) (s H)) (s a) (s M)) i ≐
        rowWeight (s u) (s y) (s h) (s S) (s H) j :=
    (segment_lookup _ _ _ _ Prf.hyp0).eqTrans (weight_lookup _ _ _ _ _ _ hj)
  have d := weight_later (Γ := Δ) (s p) (s t) (s y) (s h) (s S) (s H) j
    (Order.shift_one_le hy).wk (Order.shift_one_le hh).wk (Order.shift_one_le hS).wk (Order.shift_le hpt).wk
  simpa only [termsDistance,table_body_at,W,s,Δ,i,Syn.shift,subst_segment,
    RetainedRightContourRootSum.subst_weightRows,subst_phaseBudget,subst_phaseDenominator] using
    (distance_congr (e t).eqSymm (e p).eqSymm (.eqRefl _) (.eqRefl _) d)

/-- Phase precision sufficient for a unit dyadic error on the entire
selected rational height window, with no dependence on the mesh count. -/
def phaseClock (v y h H : PTm n) : PTm n := v+strictBinaryLength (two*H*phaseBudget y h)

/-- Explicit reindexing of the original phase sampler pays one requested
dyadic unit across the actual window from −U/S to U/S. -/
theorem height_window_precision (v t y h S H U : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H))
    (ht : Γ ⊢[PRAAx] le (phaseClock v y h H) t) :
    let a := monus (S*H) U
    let M := two*U
    Γ ⊢[PRAAx] distanceBounded (windowWeight t y h S H a M)
      (windowWeight (phaseClock v y h H) y h S H a M) one (unit v) := by
  let a := monus (S*H) U
  let M := two*U
  let A := two*H*phaseBudget y h
  let l := strictBinaryLength A
  let p := phaseClock v y h H
  have hbox : Γ ⊢[PRAAx] le (a+M) (rowCount S H) := by
    apply le_of_eq_add (d := a)
    dsimp only [rowCount,M]
    ipra_lc 2*natEq (eq_add_of_le hU)
  have hbin : Γ ⊢[PRAAx] le A (unit l) :=
    le_trans (le_trans (Common.le_add_monus A one) (add_le_add_right _ Common.one_le_two))
      (GaussianRootSchedule.binary_length_correct _).andE₁
  have hp : Γ ⊢[PRAAx] le (A*unit v) (unit p) :=
    le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (pw_add two v l).eqSymm)
      (mul_le_mul_right (unit v) hbin)
  have h₆h : Γ ⊢[PRAAx] le one (num 6*h) := positive_product _ _ (Common.one_le_succ (num 5)) hh
  have hcount : Γ ⊢[PRAAx] le (M*phaseBudget y h) (S*A) :=
    le_congr (by dsimp only [M]; ipra_ring) (by dsimp only [A]; ipra_ring)
      (mul_le_mul_left (two*phaseBudget y h) hU)
  have hspan : Γ ⊢[PRAAx] le (M*phaseBudget y h*unit v) (S*unit p) :=
    le_trans (mul_le_mul_right (unit v) hcount)
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left S hp))
  have hlarge : Γ ⊢[PRAAx] le (S*unit p) (phaseDenominator h S p) :=
    le_congr (by ipra_ring) (.eqRefl _)
      (mul_le_mul_left S (mul_le_mul_right (unit p) h₆h))
  have hd := le_trans (positive_product _ _ hS (unit_positive p)) hlarge
  exact distance_radius_mono _ _ _ _ _ _ hd (unit_positive v)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans hspan hlarge))
    (window_later p t y h S H a M hy hh hS ht hbox)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourKernelError
