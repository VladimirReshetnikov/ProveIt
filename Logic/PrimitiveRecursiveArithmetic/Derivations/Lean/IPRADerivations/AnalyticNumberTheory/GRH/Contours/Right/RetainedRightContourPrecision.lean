import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourFoldPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedSelectedRectangleVerifier

/-! # Object precision transfer on the fixed selected right window -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourPrecision

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots status)
open GaussianRationalSumSegments (segment segment_lookup subst_segment)
open RetainedRightContourRootSum (queryRows weightRows rowCount rowWeight weight_lookup
  retained_right_height subst_weightRows subst_rowCount)
open RetainedRightContourKernelError (phaseBudget phaseDenominator subst_phaseBudget subst_phaseDenominator weight_later)
open RetainedRightContourIntegration (quotientSample)
open RetainedContourFoldPrecision (weightDistances factorBounds per_root_precision)
open RetainedSelectedRectangleVerifier (samplingPrecision sampling_precision_power)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem window_weight_rows_later (p t y h S H a M : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hpt : Γ ⊢[PRAAx] le p t)
    (hbox : Γ ⊢[PRAAx] le (a+M) (rowCount S H)) :
    Γ ⊢[PRAAx] weightDistances (segment (weightRows t y h S H) a M)
      (segment (weightRows p y h S H) a M) M (phaseBudget y h) (phaseDenominator h S p) := by
  refine .allI (.impI ?_)
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let j := s a+i
  let Δ := lt i (s M) :: Γ.map Fm.shift
  have box : Δ ⊢[PRAAx] le (s a+s M) (rowCount (s S) (s H)) := by
    simpa only [Δ,Fm.shift,Syn.shift,s,subst_le,PTm.subst_add,subst_rowCount] using hbox.shift.wk
  have hj : Δ ⊢[PRAAx] lt j (rowCount (s S) (s H)) :=
    le_trans (le_congr (add_succ (s a) i) (.eqRefl _)
      (add_le_add_left (s a) (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s M)))) box
  have e (u : PTm n) : Δ ⊢[PRAAx]
      entry (segment (weightRows (s u) (s y) (s h) (s S) (s H)) (s a) (s M)) i ≐
        rowWeight (s u) (s y) (s h) (s S) (s H) j :=
    (segment_lookup _ _ _ _ Prf.hyp0).eqTrans (weight_lookup _ _ _ _ _ _ hj)
  have d := weight_later (Γ := Δ) (s p) (s t) (s y) (s h) (s S) (s H) j
    (Order.shift_one_le hy).wk (Order.shift_one_le hh).wk (Order.shift_one_le hS).wk (Order.shift_le hpt).wk
  simpa only [s,Δ,i,Syn.shift,subst_segment,subst_weightRows,subst_phaseBudget,subst_phaseDenominator] using
    (distance_congr (e t).eqSymm (e p).eqSymm (.eqRefl _) (.eqRefl _) d)

/-- The count budget of the actual right window, including repetitions
in the returned root array. -/
def precisionNumerator (y h q ordinal J k U B : PTm n) : PTm n :=
  let T := entry (block q) ordinal
  length (roots (sndT T) q (fstT T) J k)*(two*U*(B*phaseBudget y h))

def windowQueries (J S H U : PTm n) : PTm n :=
  segment (queryRows J S H) (monus (S*H) U) (two*U)

private theorem phase_denominator_positive (p h S : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le one (phaseDenominator h S p) :=
  positive_product _ _ hS
    (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 5)) hh) (unit_positive p))

/-- Phase retiming of the accepted right quotient, with reciprocal
bounds at the actual selected query and root indices. -/
theorem right_later (p t y h q ordinal J k S H U B A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A)
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hpt : Γ ⊢[PRAAx] le p t)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (clearance : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] factorBounds (roots (sndT T) q (fstT T) J k) (windowQueries J S H U) (two*U) B A) :
    Γ ⊢[PRAAx] distanceBounded (quotientSample t y h q ordinal J k S H U)
      (quotientSample p y h q ordinal J k S H U) (precisionNumerator y h q ordinal J k U B)
      (A*phaseDenominator h S p) := by
  let a := monus (S*H) U
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let V := windowQueries J S H U
  let M := two*U
  let W := fun r => segment (weightRows r y h S H) a M
  have hbox : Γ ⊢[PRAAx] le (a+M) (rowCount S H) := by
    apply le_of_eq_add (d := a)
    dsimp only [M,rowCount]
    ipra_lc 2*natEq (eq_add_of_le hU)
  have fold := per_root_precision R V (W t) (W p) M B A (phaseBudget y h) (phaseDenominator h S p)
    hA (phase_denominator_positive p h S hh hS) (window_weight_rows_later p t y h S H a M hy hh hS hpt hbox)
    clearance
  have e (r : PTm n) := retained_right_height r y h q ordinal J k S H U hq ho hS hJ hk hU hs
  exact distance_congr (e t).eqSymm (e p).eqSymm (.eqRefl _) (.eqRefl _) fold

theorem right_later_paid_of_le (v p t y h q ordinal J k S H U B A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A)
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hpt : Γ ⊢[PRAAx] le p t)
    (hclock : Γ ⊢[PRAAx] le (samplingPrecision v (precisionNumerator y h q ordinal J k U B)) p)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (clearance : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] factorBounds (roots (sndT T) q (fstT T) J k) (windowQueries J S H U) (two*U) B A) :
    Γ ⊢[PRAAx] distanceBounded (quotientSample t y h q ordinal J k S H U)
      (quotientSample p y h q ordinal J k S H U) one (unit v) := by
  let C := precisionNumerator y h q ordinal J k U B
  let D := phaseDenominator h S p
  have hd := phase_denominator_positive p h S hh hS
  have pad {x y : PTm n} (hx : Γ ⊢[PRAAx] le one x) : Γ ⊢[PRAAx] le y (x*y) :=
    le_congr (one_mul _ ) (.eqRefl _) (mul_le_mul_right y hx)
  have large : Γ ⊢[PRAAx] le (unit p) (A*D) :=
    le_trans (pad (positive_product _ _ (Common.one_le_succ (num 5)) hh)) (le_trans (pad hS) (pad hA))
  have clock : Γ ⊢[PRAAx] le (unit (samplingPrecision v C)) (unit p) :=
    pw_le_pw_exp Common.one_le_two hclock
  have pay : Γ ⊢[PRAAx] le (C*unit v) (one*(A*D)) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans (sampling_precision_power v C) (le_trans clock large))
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hA hd) (unit_positive v) pay
    (right_later p t y h q ordinal J k S H U B A hq ho hy hh hS hA hJ hk hU hpt hs clearance)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourPrecision
