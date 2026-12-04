import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorKernelCoordinates

/-! Assign the actual crossed residue occurrences to the original signed
unit-height bins, with the crossed-root real cutoff kept explicit. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootBin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit lt_bit_cases lt_bit_one_iff)
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Probability.MedianWeighted (ad_mul)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalLowerBounds (lower)
open RetainedHorizontalContourGeometry (kernelDenominator kernel_denominator_bin_lower)
open RetainedInteriorRootSquare (strictInterior imagPositive imagNegative)
open RetainedInteriorKernelCoordinates (rootAbscissa coordinate_bounds)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def absoluteOrdinate (r : PTm n) : PTm n := ad (imagPositive r) (imagNegative r)

/-- The exact floor of the absolute physical height, computed from the
original normalized Gaussian rational occurrence. -/
def binIndex (r : PTm n) : PTm n := quo (absoluteOrdinate r) (rawDen r)

def negativeBin (r : PTm n) : PTm n := ltBit (imagPositive r) (imagNegative r)

/-- The original analytic cutoff `1/2+1/(16*L)` on the real coordinate
after translating off the centered Taylor anchor. -/
def realCut (J L r : PTm n) : Fm PTm n :=
  le ((num 16*L)*rootAbscissa J r) ((num 8*L+one)*rawDen r)

/-- The negative flag assigns an ordinate of zero to the upper bin. -/
theorem bin_sign (r : PTm n) : Γ ⊢[PRAAx]
    (negativeBin r ≐ one ⋏ lt (imagPositive r) (imagNegative r)) ⋎
      (negativeBin r ≐ zero ⋏ le (imagNegative r) (imagPositive r)) := by
  let a := imagPositive r
  let b := imagNegative r
  have reflect := lt_bit_one_iff (Γ := Γ) a b
  refine .orE (lt_or_le a b) (.orI₁ (.andI (reflect.wk.iffMpr Prf.hyp0) Prf.hyp0)) ?_
  let Δ := le b a :: Γ
  refine .orE (lt_bit_cases (Γ := Δ) a b) (.orI₂ (.andI Prf.hyp0 Prf.hyp1)) ?_
  exact le_lt_absurd _ Prf.hyp1 (reflect.wk.wk.iffMp Prf.hyp0)

private theorem ad_lt_of_order {a b c : PTm n} (hab : Γ ⊢[PRAAx] le a b)
    (hlt : Γ ⊢[PRAAx] lt b (c+a)) : Γ ⊢[PRAAx] lt (ad a b) c := by
  let m := monus b a
  have read : Γ ⊢[PRAAx] ad a b ≐ m :=
    (congrAdd hab (.eqRefl m)).eqTrans (zero_add m)
  have succRead : Γ ⊢[PRAAx] succ b ≐ succ m+a :=
    (congrSucc (eq_add_of_le hab)).eqTrans (by ipra_ring)
  have h : Γ ⊢[PRAAx] le (succ m+a) (c+a) := le_congr succRead (.eqRefl _) hlt
  exact lt_congr read.eqSymm (.eqRefl _) (le_of_add_le_add_right (c := a) h)

private theorem strict_ordinate (J S X U r : PTm n)
    (hi : Γ ⊢[PRAAx] strictInterior J S X U r) :
    Γ ⊢[PRAAx] lt (S*absoluteOrdinate r) (U*rawDen r) := by
  let a := S*imagPositive r
  let b := S*imagNegative r
  let c := U*rawDen r
  have read := ad_mul (Γ := Γ) S (imagPositive r) (imagNegative r)
  have cases : Γ ⊢[PRAAx] lt (ad a b) c := by
    refine .orE (le_total a b) (ad_lt_of_order Prf.hyp0 hi.andE₂.andE₂.andE₁.wk) ?_
    exact lt_congr (add_comm _ _) (.eqRefl _) (ad_lt_of_order Prf.hyp0 hi.andE₂.andE₂.andE₂.wk)
  exact lt_congr read (.eqRefl _) cases

/-- Strict crossing excludes the top endpoint even when its selected
height equals `J+1`. Every crossed occurrence has a live original bin. -/
theorem crossed_bin_bounds (J S X U r : PTm n)
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (hi : Γ ⊢[PRAAx] strictInterior J S X U r) :
    let j := binIndex r
    let d := rawDen r
    let v := absoluteOrdinate r
    Γ ⊢[PRAAx] le j J ⋏ le (d*j) v ⋏ lt v (d*succ j) := by
  intro j d v
  have hd := raw_den_positive (Γ := Γ) r
  have eq := Common.pos_of_one_le hd
  have lo : Γ ⊢[PRAAx] le (d*j) v := Division.mul_quo_le eq
  have hiBin : Γ ⊢[PRAAx] lt v (d*succ j) := Division.lt_mul_succ_quo eq
  have scaled : Γ ⊢[PRAAx] lt (S*v) (S*(d*succ J)) :=
    lt_of_lt_of_le (strict_ordinate J S X U r hi)
      (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right d hU))
  have cap : Γ ⊢[PRAAx] lt v (d*succ J) := Order.lt_of_mul_lt_mul_left scaled
  refine .andI ?_ (.andI lo hiBin)
  exact .orE (lt_or_le J j) (le_lt_absurd _ (le_trans (mul_le_mul_left d Prf.hyp0) lo.wk) cap.wk) Prf.hyp0

/-- At every crossed occurrence, the original kernel denominator retains
the quadratic ordinate bound from its assigned unit bin. The corresponding
cutoff gives the uniform real interval used by the smoothing estimate. -/
theorem crossed_bin_kernel_geometry (J S X U L h r : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (hL : Γ ⊢[PRAAx] le one L)
    (hi : Γ ⊢[PRAAx] strictInterior J S X U r) (cut : Γ ⊢[PRAAx] realCut J L r) :
    let j := binIndex r
    let d := rawDen r
    let x := rootAbscissa J r
    Γ ⊢[PRAAx] le j J ⋏ le d (num 4*x) ⋏ le (num 16*x) (num 9*d) ⋏
      lower (kernelDenominator h x d (imagPositive r) (imagNegative r)) (h*(j*j)) one := by
  intro j d x
  have hd := raw_den_positive (Γ := Γ) r
  have bins := crossed_bin_bounds J S X U r hU hi
  have hlo := (coordinate_bounds J S X U (succ J) r hS hX hU hi).andE₁
  have c : Γ ⊢[PRAAx] le ((num 8*L+one)*d) ((num 9*L)*d) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right d (add_le_add_left (num 8*L) hL))
  have scale : Γ ⊢[PRAAx] le (L*(num 16*x)) (L*(num 9*d)) :=
    le_congr (by ipra_ring) (by ipra_ring) (le_trans cut c)
  exact .andI bins.andE₁ (.andI hlo (.andI (mul_le_cancel_at (Common.pos_of_one_le hL) scale)
    (kernel_denominator_bin_lower h x d (imagPositive r) (imagNegative r) j hd bins.andE₂.andE₁)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootBin
