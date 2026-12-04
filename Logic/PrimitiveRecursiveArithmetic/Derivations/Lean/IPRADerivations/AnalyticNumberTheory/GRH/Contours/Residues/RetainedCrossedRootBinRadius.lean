import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootBin
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalWideChart
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinDiskCount

/-! An original crossed residue occurrence lies in the tight disk of its own signed unit bin. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootBinRadius

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs_sq)
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Probability.MedianWeighted (ad_le_of)
open ComplexLogarithmRemainder (code re im scale normSq normSq_eval eval_re_code eval_im_code)
open GaussianRootAlgebra (sub equal_refl re_sub im_sub re_scale im_scale)
open GaussianRationalHorner (canonical represents ofGaussian_represents represents_rescale represents_congr positive_product)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalMetric (qsub bounded bounded_of_cleared qsub_represents)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedHorizontalWideChart (binCenter)
open RetainedInteriorRootSquare (strictInterior imagPositive imagNegative)
open RetainedInteriorKernelCoordinates (rootAbscissa centered_root_coordinates coordinate_bounds)
open RetainedCrossedRootBin (binIndex crossed_bin_bounds absoluteOrdinate)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" a:max => Groth.ι (IPRA.Q.mk Γ a)

private theorem positive_difference (a b : PTm n) (h : Γ ⊢[PRAAx] le b a) :
    𝔞 (ad a b) = 𝔞 a-𝔞 b := by
  have m := natEq ((congrAdd (.eqRefl (monus a b)) h).eqTrans (add_zero _))
  have s := natEq (eq_add_of_le h)
  ipra_simps
  linear_combination m-s

private theorem negative_difference (a b : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    𝔞 (ad a b) = 𝔞 b-𝔞 a := by
  have m := natEq ((congrAdd h (.eqRefl (monus b a))).eqTrans (zero_add _))
  have s := natEq (eq_add_of_le h)
  ipra_simps
  linear_combination m-s

/-- A crossed root in its original absolute-height bin is within `117/64`
of the actual signed center, allowing the sharper native count. -/
theorem assigned_bin_radius (J S X U r : PTm n) (top : Bool)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (hi : Γ ⊢[PRAAx] strictInterior J S X U r)
    (hc : Γ ⊢[PRAAx] canonical r)
    (hsign : Γ ⊢[PRAAx] if top then le (imagNegative r) (imagPositive r) else le (imagPositive r) (imagNegative r)) :
    Γ ⊢[PRAAx] bounded (qsub (binCenter J (binIndex r) top) r) (num 117) (num 64) := by
  let j := binIndex r
  let x := rootAbscissa J r
  let d := rawDen r
  let a := imagPositive r
  let b := imagNegative r
  let v := absoluteOrdinate r
  let H := two*j+one
  let C := code (⟨num 4,two*anchor J⟩ : ZT n) (⟨if top then H else zero,if top then zero else H⟩ : ZT n)
  let R := code (⟨x,d*anchor J⟩ : ZT n) (⟨a,b⟩ : ZT n)
  let Q := sub (scale d C) (scale two R)
  let E := two*d
  let F : PTm n := num 64
  let G : PTm n := num 117
  let g := monus (two*d) x
  let u := two*g
  let P := d*H
  let B := two*v
  let t := ad P B
  have hd : Γ ⊢[PRAAx] le one d := raw_den_positive r
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ Common.one_le_two hd
  have hF : Γ ⊢[PRAAx] le one F := Common.one_le_succ (num 63)
  have bin := crossed_bin_bounds J S X U r hU hi
  have coords := coordinate_bounds J S X U (succ J) r hS hX hU hi
  have right : Γ ⊢[PRAAx] two*d ≐ x+g := eq_add_of_le coords.andE₂.andE₁
  have rb : Γ ⊢[PRAAx] le (two*u) (num 7*d) := by
    have rp : Γ ⊢[PRAAx] num 4*g+num 4*x ≐ num 7*d+d := by
      dsimp only [g] at right ⊢
      ipra_lc -4*natEq right
    have pu : Γ ⊢[PRAAx] le (num 4*g+d) (num 7*d+d) :=
      le_congr (.eqRefl _) rp (add_le_add_left (num 4*g) coords.andE₁)
    exact le_congr (by dsimp only [u]; ipra_ring) (.eqRefl _) (le_of_add_le_add_right (c := d) pu)
  have im₁ : Γ ⊢[PRAAx] le P (B+d) :=
    le_congr (by dsimp only [P,H]; ipra_ring) (.eqRefl _)
      (add_le_add_right d (mul_le_mul_left two bin.andE₂.andE₁))
  have im₂ : Γ ⊢[PRAAx] le B (P+d) :=
    le_congr (.eqRefl _) (by dsimp only [P,H]; ipra_ring) (mul_le_mul_left two (le_of_lt bin.andE₂.andE₂))
  have ib : Γ ⊢[PRAAx] le t d := ad_le_of im₁ im₂
  have sourceEq := centered_root_coordinates J S X U r hS hi hc
  have cp : Γ ⊢[PRAAx] represents (binCenter J j top) (scale d C) E :=
    represents_rescale _ _ two d (ofGaussian_represents C two Common.one_le_two)
  have rp : Γ ⊢[PRAAx] represents r (scale two R) E :=
    represents_congr (.eqRefl _) (equal_refl _) (mul_comm d two)
      (represents_rescale r R d two (represents_congr sourceEq (equal_refl _) (.eqRefl _) (ofGaussian_represents R d hd)))
  have rep : Γ ⊢[PRAAx] represents (qsub (binCenter J j top) r) Q E :=
    qsub_represents _ _ _ _ _ hE cp rp
  have rvalue : ZT.toZ Γ (re Q) = 𝔞 u := by
    dsimp only [Q,C,R,u]
    rw [re_sub,re_scale,re_scale,eval_re_code,eval_re_code]
    simp only [ZT.toZ]
    have reBalance := natEq right
    ipra_simps
    linear_combination 2*reBalance
  have ivalue : ZT.toZ Γ (im Q) = if top then 𝔞 P-𝔞 B else 𝔞 B-𝔞 P := by
    dsimp only [Q,C,R,P,B]
    rw [im_sub,im_scale,im_scale,eval_im_code,eval_im_code]
    cases top
    · have eq : 𝔞 v = 𝔞 b-𝔞 a := negative_difference a b hsign
      simp only [Bool.false_eq_true,if_false,ZT.toZ]
      ipra_simps
      linear_combination -2*eq
    · have eq : 𝔞 v = 𝔞 a-𝔞 b := positive_difference a b hsign
      simp only [if_true,ZT.toZ]
      ipra_simps
      linear_combination 2*eq
  have sq : Γ ⊢[PRAAx] normSq Q ≐ u*u+t*t := by
    apply deriveNat
    rw [normSq_eval,rvalue,ivalue]
    have imag := zabs_sq (Γ := Γ) (⟨P,B⟩ : ZT n)
    change 𝔞 (t*t) = (𝔞 P-𝔞 B)*(𝔞 P-𝔞 B) at imag
    simp only [LeanProofs.IPRA.Q.mk_mul,map_mul] at imag
    cases top <;> simp only [Bool.false_eq_true,if_false,if_true,LeanProofs.IPRA.Q.mk_add,LeanProofs.IPRA.Q.mk_mul,map_add,map_mul] <;>
      linear_combination -imag
  have reSquare := Common.mul_le_mul rb rb
  have imSquare := mul_le_mul_left (num 4) (Common.mul_le_mul ib ib)
  have leftEq : Γ ⊢[PRAAx] num 4*normSq Q ≐ (two*u)*(two*u)+num 4*(t*t) :=
    (congrMul (.eqRefl (num 4)) sq).eqTrans (by ipra_ring)
  have rightEq : Γ ⊢[PRAAx] (num 7*d)*(num 7*d)+num 4*(d*d) ≐ num 53*(d*d) := by ipra_ring
  have coarse : Γ ⊢[PRAAx] le (num 4*normSq Q) (num 53*(d*d)) :=
    le_congr leftEq.eqSymm rightEq (add_le_add₂ reSquare imSquare)
  have small : Γ ⊢[PRAAx] le (num 1024*(num 53*(d*d))) ((G*G)*(E*E)) :=
    le_of_eq_add (d := num 484*(d*d)) (by dsimp only [G,E]; ipra_ring)
  exact bounded_of_cleared _ Q E G F hE hF rep
    (le_trans (le_congr (by dsimp only [F]; ipra_ring) (.eqRefl _) (mul_le_mul_left (num 1024) coarse)) small)

/-- Relative to the original radius `63/32`, each assigned crossed root
has normalized radius `13/14`, the input for the tight count bound. -/
theorem assigned_normalized_bin_radius (J S X U r : PTm n) (top : Bool)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (hi : Γ ⊢[PRAAx] strictInterior J S X U r)
    (hc : Γ ⊢[PRAAx] canonical r)
    (hsign : Γ ⊢[PRAAx] if top then le (imagNegative r) (imagPositive r) else le (imagPositive r) (imagNegative r)) :
    Γ ⊢[PRAAx] bounded (RetainedLeftBinDiskCount.normalizedRoot (binCenter J (binIndex r) top) r) (num 13) (num 14) := by
  let c := binCenter J (binIndex r) top
  let D : PTm n := num 63*num 64
  have h63 : Γ ⊢[PRAAx] le one (num 63) := Common.one_le_succ (num 62)
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have real : Γ ⊢[PRAAx] bounded (qsub r c) (num 117) (num 64) :=
    GaussianRationalDistanceOrder.distance_symmetric c r (num 117) (num 64) h64
      (assigned_bin_radius J S X U r top hS hX hU hi hc hsign)
  have product := GaussianRationalReciprocal.bounded_product
    (GaussianRationalTravelScaling.inverse (num 63) (num 32)) (qsub r c)
    (num 32) (num 63) (num 117) (num 64) h63 h64
    (GaussianDominantPairAlgebra.radius_bounded _ _ h63) real
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ D _ _ (positive_product _ _ h63 h64)
    (Common.one_le_succ (num 13)) (le_congr (by dsimp only [D]; ipra_ring) (.eqRefl _) (le_refl _)) product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootBinRadius
