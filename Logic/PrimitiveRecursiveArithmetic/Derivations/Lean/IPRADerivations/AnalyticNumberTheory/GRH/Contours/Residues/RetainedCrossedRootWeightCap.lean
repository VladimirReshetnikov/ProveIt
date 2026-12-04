import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootFirstPower
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootLargeBin

/-! The literal crossed residue samples pay the three original bin weights at one denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootWeightCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalL1 (rawDen raw_den_positive)
open RetainedCrossedRootBin (binIndex absoluteOrdinate realCut crossed_bin_kernel_geometry crossed_bin_bounds)
open RetainedCrossedRootFirstPower (kernel_first_power_bound)
open RetainedCrossedRootLargeBin (root_kernel_at_original_upper_weight_sharp)
open RetainedHorizontalContourGeometry (point point_im_lower_of_le)
open RetainedInteriorRootSquare (strictInterior imagPositive imagNegative)
open RetainedInteriorKernelCoordinates (rootAbscissa root_kernel_at coordinate_bounds)
open RetainedLeftBinWeights (weightNumerator weightDenominator weight_denominator_positive weight_numerator_at_zero weight_numerator_below subst_weightDenominator)
open RetainedRealKernelPrecision (point_real_lower)
open RetainedRectangleResidueSampling (rootKernel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lowDenominator (p h : PTm n) : PTm n := num 15*unit p*unit p*h

def weightedScaleAt (K p h B : PTm n) : PTm n := (K*B*(unit p+two))*lowDenominator p h

def weightedScale (p h B : PTm n) : PTm n := weightedScaleAt (num 9) p h B

def roundingNumerator (p y h B : PTm n) : PTm n := num 128*pw (y+h) (num 3)*(unit p+two)+num 144*B*h*y*unit p

def commonDenominator (p h J : PTm n) : PTm n := (num 8*unit p)*weightDenominator J*lowDenominator p h

def commonRounding (p y h J B : PTm n) : PTm n := roundingNumerator p y h B*((num 8*unit p)*weightDenominator J)

ipra_subst lowDenominator [subst_unit]
ipra_subst weightedScaleAt [subst_unit,two]
ipra_subst weightedScale [subst_weightedScaleAt]
ipra_subst roundingNumerator [subst_unit,two]
ipra_subst commonDenominator [subst_unit,subst_weightDenominator]
ipra_subst commonRounding [subst_unit,subst_weightDenominator]

private theorem low_denominator_positive (p h : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] le one (lowDenominator p h) :=
  positive_product _ _ (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 14)) (unit_positive p))
    (unit_positive p)) hh

theorem common_denominator_positive (p h J : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] le one (commonDenominator p h J) :=
  positive_product _ _ (positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 7)) (unit_positive p)) (weight_denominator_positive J))
    (low_denominator_positive p h hh)

private theorem transfer_first_power (K p y h J H j B Q A F : PTm n)
    (hK : Γ ⊢[PRAAx] le (num 8) K)
    (hh : Γ ⊢[PRAAx] le one h) (hA : Γ ⊢[PRAAx] le one A) (ratio : Γ ⊢[PRAAx] le F (num 4*A))
    (wt : Γ ⊢[PRAAx] A*weightNumerator J H j ≐ two*F*weightDenominator J)
    (bound : Γ ⊢[PRAAx] bounded Q
      ((two*B*(unit p+two)*F)*(num 60*unit p*h)+roundingNumerator p y h B*F) ((num 60*unit p*unit p*h)*A)) :
    Γ ⊢[PRAAx] bounded Q (weightedScaleAt K p h B*weightNumerator J H j+commonRounding p y h J B)
      (commonDenominator p h J) := by
  let U := unit p
  let E := roundingNumerator p y h B
  let D := weightDenominator J
  let N := weightNumerator J H j
  let L := lowDenominator p h
  let V := num 8*U*D
  let T := num 60*U*U*h*A
  let X := two*B*(U+two)*F*(num 60*U*h)
  let Y := K*B*(U+two)*L*N
  have ht : Γ ⊢[PRAAx] le one T := positive_product _ _
    (positive_product _ _ (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 59))
      (unit_positive p)) (unit_positive p)) hh) hA
  have main : Γ ⊢[PRAAx] le (X*(V*L)) (Y*T) := by
    let C := B*(U+two)*(num 60*U*U*h)*L
    have same : Γ ⊢[PRAAx] X*(V*L) ≐ (num 8*C)*(A*N) :=
      (by dsimp only [X,V,C]; ipra_ring : Γ ⊢[PRAAx] X*(V*L) ≐ (num 8*C)*(two*F*D)).eqTrans
        (congrMul (.eqRefl _) wt.eqSymm)
    have toTarget : Γ ⊢[PRAAx] K*(C*(A*N)) ≐ Y*T := by dsimp only [C,Y,T]; ipra_ring
    exact le_congr ((by ipra_ring : Γ ⊢[PRAAx] num 8*(C*(A*N)) ≐ (num 8*C)*(A*N)).eqTrans same.eqSymm)
      toTarget (mul_le_mul_right (C*(A*N)) hK)
  have error : Γ ⊢[PRAAx] le ((E*F)*(V*L)) ((E*V)*T) :=
    le_congr (by ipra_ring) (by dsimp only [L,lowDenominator,T]; ipra_ring) (mul_le_mul_left (E*(V*L)) ratio)
  refine bounded_radius_mono _ _ _ _ _ ht (common_denominator_positive p h J hh) ?_ bound
  change Γ ⊢[PRAAx] le ((X+E*F)*(V*L)) ((Y+E*V)*T)
  exact le_congr (by ipra_ring) (by ipra_ring) (add_le_add₂ main error)

/-- The three original bin branches now use one literal common denominator, retaining the explicit finite rounding. -/
theorem crossed_root_weight_cap_at_amplitude (K p y h J S X U L H B Bhi r : PTm n)
    (hK : Γ ⊢[PRAAx] le (num 8) K) (hPeak : Γ ⊢[PRAAx] le (num 27*Bhi) (num 4*K*B))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hL : Γ ⊢[PRAAx] le one L)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (hi : Γ ⊢[PRAAx] strictInterior J S X U r)
    (cut : Γ ⊢[PRAAx] realCut J L r)
    (hH : Γ ⊢[PRAAx] le one H) (Hbound : Γ ⊢[PRAAx] le H h) (scale : Γ ⊢[PRAAx] le y (h*H))
    (short : Γ ⊢[PRAAx] le (num 8*h) y)
    (hdy : Γ ⊢[PRAAx] le y (unit L)) (hdyadic : Γ ⊢[PRAAx] le (y+h) (unit (two*L)))
    (hsquare : Γ ⊢[PRAAx] le y (B*B)) (hHiSquare : Γ ⊢[PRAAx] le (y+h) (Bhi*Bhi)) :
    Γ ⊢[PRAAx] bounded (rootKernel p y h J r)
      (weightedScaleAt K p h B*weightNumerator J H (binIndex r)+commonRounding p y h J B)
      (commonDenominator p h J) := by
  let j := binIndex r
  let x := rootAbscissa J r
  let d := rawDen r
  let a := imagPositive r
  let b := imagNegative r
  let v := absoluteOrdinate r
  let F := lowDenominator p h
  let A := K*B*(unit p+two)
  let D := (num 8*unit p)*weightDenominator J
  let W := weightNumerator J H j
  let E := commonRounding p y h J B
  have hd := raw_den_positive (Γ := Γ) r
  have base := crossed_bin_bounds J S X U r hU hi
  have geom := crossed_bin_kernel_geometry J S X U L h r hS hX hU hL hi cut
  have ht := (coordinate_bounds J S X U (succ J) r hS hX hU hi).andE₂.andE₁
  have hsmall : Γ ⊢[PRAAx] le h y := le_trans
    (le_congr (one_mul h) (.eqRefl _) (mul_le_mul_right h (Common.one_le_succ (num 7)))) short
  refine .orE (lt_or_le j H) ?_ ?_
  · let Δ := lt j H :: Γ
    have low : Δ ⊢[PRAAx] lt j H := Prf.hyp0
    have phase : Δ ⊢[PRAAx] le (num 8*ad a b) (d*y) := by
      have span : Δ ⊢[PRAAx] le v (d*h) := le_trans (le_of_lt base.andE₂.andE₂.wk)
        (mul_le_mul_left d (le_trans low Hbound.wk))
      exact le_trans (mul_le_mul_left (num 8) span)
        (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left d short.wk))
    have pay {Ω : List (Fm PTm n)} (lift : ∀ {P : Fm PTm n}, (Δ ⊢[PRAAx] P) → (Ω ⊢[PRAAx] P))
        (A₀ F₀ : PTm n) (hA : Ω ⊢[PRAAx] le one A₀) (hF : Ω ⊢[PRAAx] le one F₀)
        (ratio : Ω ⊢[PRAAx] le F₀ (num 4*A₀)) (wt : Ω ⊢[PRAAx] A₀*W ≐ two*F₀*weightDenominator J)
        (lowerPoint : Ω ⊢[PRAAx] lower (point x d a b) A₀ F₀) :
        Ω ⊢[PRAAx] bounded (rootKernel p y h J r) (weightedScaleAt K p h B*W+E) (commonDenominator p h J) :=
      bound_congr (root_kernel_at p y h J r).eqSymm (.eqRefl _) (.eqRefl _)
        (transfer_first_power K p y h J H j B _ A₀ F₀ (lift hK.wk) (lift hh.wk) hA ratio wt
          (kernel_first_power_bound p x d a b y h L B A₀ F₀ (lift hd.wk) (lift hy.wk) (lift hh.wk) (lift hL.wk)
            hA hF (lift short.wk) (lift geom.andE₂.andE₁.wk) (lift geom.andE₂.andE₂.andE₁.wk)
            (lift ht.wk) (lift cut.wk) (lift hdy.wk) (lift hsquare.wk) (lift phase) lowerPoint))
    refine .orE (zero_or_succ (Γ := Δ) j) ?_ ?_
    · have rz := weight_numerator_at_zero J H j (Prf.hyp0 : ((j ≐ zero) :: Δ) ⊢[PRAAx] j ≐ zero)
      have wt : ((j ≐ zero) :: Δ) ⊢[PRAAx] one*W ≐ two*num 4*weightDenominator J :=
        (one_mul W).eqTrans (rz.eqTrans (by ipra_ring))
      have h4 : ((j ≐ zero) :: Δ) ⊢[PRAAx] le one (num 4 : PTm n) := Common.one_le_succ (num 3)
      exact pay (fun h => h.wk) one (num 4) (le_refl one) h4 (le_of_eq_add (d := zero) (by ipra_ring)) wt
        (point_real_lower x d a b one (num 4) hd.wk.wk h4 (le_congr (one_mul _).eqSymm (.eqRefl _) geom.andE₂.andE₁.wk.wk))
    · let Ω := (j ≐ succ (pred j)) :: Δ
      have eq : Ω ⊢[PRAAx] j ≐ succ (pred j) := Prf.hyp0
      have hpos : Ω ⊢[PRAAx] le one j := le_congr (.eqRefl _) eq.eqSymm (Common.one_le_succ (pred j))
      have wt : Ω ⊢[PRAAx] j*W ≐ two*one*weightDenominator J :=
        (weight_numerator_below J H j hpos low.wk base.andE₁.wk.wk).eqTrans (by ipra_ring)
      have ratio : Ω ⊢[PRAAx] le one (num 4*j) := positive_product _ _ (Common.one_le_succ (num 3)) hpos
      exact pay (fun h => h.wk) j one hpos (le_refl one) ratio wt
        (point_im_lower_of_le x d a b j one hd.wk.wk (le_refl one)
          (le_congr (mul_comm _ _) (one_mul _).eqSymm base.andE₂.andE₁.wk.wk))
  · let Δ := le H j :: Γ
    let D' := (num 32*unit p)*weightDenominator J
    let P := num 27*Bhi*(unit p+two)
    have high := root_kernel_at_original_upper_weight_sharp (Γ := Δ) p y h J S X U L H Bhi r hy.wk hh.wk
      hS.wk hX.wk hU.wk hL.wk hi.wk cut.wk hH.wk Prf.hyp0 hdyadic.wk hHiSquare.wk hsmall.wk scale.wk
    have hD' : Δ ⊢[PRAAx] le one D' := positive_product _ _
      (positive_product _ _ (Common.one_le_succ (num 31)) (unit_positive p)) (weight_denominator_positive J)
    have leading : Δ ⊢[PRAAx] le ((P*W)*(D*F)) (((A*F)*W)*D') :=
      le_congr (by dsimp only [P,D]; ipra_ring) (by dsimp only [A,D']; ipra_ring)
        (mul_le_mul_left ((unit p+two)*W*(num 8*unit p)*weightDenominator J*F) hPeak.wk)
    refine bounded_radius_mono _ _ D' _ _ hD' (common_denominator_positive p h J hh.wk) ?_ high
    change Δ ⊢[PRAAx] le ((P*W)*(D*F)) (((A*F)*W+E)*D')
    exact le_trans leading (mul_le_mul_right D' (le_add_right _ E))

theorem crossed_root_weight_cap_at_original_clock (p y h J S X U L H B r : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hL : Γ ⊢[PRAAx] le one L)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (hi : Γ ⊢[PRAAx] strictInterior J S X U r)
    (cut : Γ ⊢[PRAAx] realCut J L r)
    (hH : Γ ⊢[PRAAx] le one H) (Hbound : Γ ⊢[PRAAx] le H h) (scale : Γ ⊢[PRAAx] le y (h*H))
    (short : Γ ⊢[PRAAx] le (num 8*h) y)
    (hdy : Γ ⊢[PRAAx] le y (unit L)) (hdyadic : Γ ⊢[PRAAx] le (y+h) (unit (two*L)))
    (hsquare : Γ ⊢[PRAAx] le (y+h) (B*B)) :
    Γ ⊢[PRAAx] bounded (rootKernel p y h J r)
      (weightedScale p h B*weightNumerator J H (binIndex r)+commonRounding p y h J B)
      (commonDenominator p h J) :=
  crossed_root_weight_cap_at_amplitude (num 9) p y h J S X U L H B B r (le_succ_self (num 8))
    (le_of_eq_add (d := num 9*B) (by ipra_ring)) hy hh hL hS hX hU hi cut hH Hbound scale short hdy hdyadic
    (le_trans (le_add_right y h) hsquare) hsquare

theorem crossed_root_weight_cap (p y h J S X U L H B r : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hL : Γ ⊢[PRAAx] le one L)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (hi : Γ ⊢[PRAAx] strictInterior J S X U r)
    (cut : Γ ⊢[PRAAx] realCut J L r)
    (hH : Γ ⊢[PRAAx] le one H) (Hbound : Γ ⊢[PRAAx] le H h) (scale : Γ ⊢[PRAAx] le y (h*H))
    (short : Γ ⊢[PRAAx] le (num 8*h) y)
    (hdyadic : Γ ⊢[PRAAx] le (y+h) (unit L)) (hsquare : Γ ⊢[PRAAx] le (y+h) (B*B)) :
    Γ ⊢[PRAAx] bounded (rootKernel p y h J r)
      (weightedScale p h B*weightNumerator J H (binIndex r)+commonRounding p y h J B)
      (commonDenominator p h J) :=
  crossed_root_weight_cap_at_original_clock p y h J S X U L H B r hy hh hL hS hX hU hi cut hH Hbound scale short
    (le_trans (le_add_right y h) hdyadic)
    (le_trans hdyadic (pw_le_pw_exp (Common.one_le_succ one)
      (le_congr (.eqRefl _) (by ipra_ring) (le_add_right L L)))) hsquare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootWeightCap
