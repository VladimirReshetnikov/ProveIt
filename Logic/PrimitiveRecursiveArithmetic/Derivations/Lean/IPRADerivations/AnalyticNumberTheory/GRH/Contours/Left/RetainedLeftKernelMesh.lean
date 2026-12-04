import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftContourPowerMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedRealKernelPrecision

/-! # The original left smoothing-kernel difference on refinement cells -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftKernelMesh

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open LeanProofs.IPRA.Probability.Variance (ad)
open ComplexLogarithmRemainder (code eval_re_code eval_im_code re im)
open GaussianRootAlgebra (equal_of_values)
open GaussianRationalHorner (qmul positive_product ofGaussian_canonical
  ofGaussian_represents canonical_unique represents_congr)
open GaussianRationalMetric (bounded distanceBounded bounded_of_same_denominator)
open GaussianRationalDistanceOrder (distance_congr distance_radius_scale)
open GaussianRationalReciprocal (reciprocal bound_congr bounded_product_one)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianGammaFiniteApproximantName (logF)
open RetainedHorizontalContourGeometry (point centered kernelDenominator)
open RetainedHorizontalContourKernel (kernel)
open RetainedVerticalMeshCells (centered_distance)
open RetainedRealKernelPrecision (kernel_inverse_bound kernel_denominator_real_lower)
open RetainedLeftContourPowerMesh (kernelNumerator kernel_numerator_bound kernel_numerator_distance powerCost
  errorDenominator error_denominator_positive)
open RetainedRightContourKernelError (phaseBudget)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem point_centered (J x S a b : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] point x S a b ≐ centered J (x+S*anchor J) S a b := by
  let F := code (ZT.ofNat x) (⟨a,b⟩ : ZT n)
  let C := code (⟨x+S*anchor J,S*anchor J⟩ : ZT n) (⟨a,b⟩ : ZT n)
  have eq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal F C := by
    apply equal_of_values
    · dsimp only [F,C]
      rw [eval_re_code,eval_re_code]
      simp only [ZT.toZ,ZT.ofNat]
      ipra_simps
      ring
    · dsimp only [F,C]
      rw [eval_im_code,eval_im_code]
  exact canonical_unique _ _ C S (ofGaussian_canonical _ _ hS) (ofGaussian_canonical _ _ hS) hS
    (represents_congr (.eqRefl _) eq (.eqRefl _) (ofGaussian_represents F S hS)) (ofGaussian_represents C S hS)

theorem point_distance (x S U K j : PTm n) (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] distanceBounded (point (K*x) (K*S) j (K*U)) (point x S (quo j K) U) one S := by
  let J : PTm n := zero
  have f := point_centered J (K*x) (K*S) j (K*U) (positive_product _ _ hK hS)
  have eq : Γ ⊢[PRAAx] centered J (K*x+(K*S)*anchor J) (K*S) j (K*U) ≐
      centered J (K*(x+S*anchor J)) (K*S) j (K*U) := by
    ipra_congr (centered (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl J,(by ipra_ring),.eqRefl (K*S),.eqRefl j,.eqRefl (K*U)]
  exact distance_congr (f.eqTrans eq).eqSymm (point_centered J x S (quo j K) U hS).eqSymm
    (.eqRefl _) (.eqRefl _) (centered_distance J (x+S*anchor J) S U K j hS hK)

private theorem point_bound (x S a b F T : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le x (F*S))
    (ha : Γ ⊢[PRAAx] le (ad a b) (T*S)) :
    Γ ⊢[PRAAx] bounded (point x S a b) (F+T) one := by
  let z := code (ZT.ofNat x) (⟨a,b⟩ : ZT n)
  have hr : Γ ⊢[PRAAx] zabs (re z) ≐ x :=
    (zabs_congr (v := ZT.ofNat x) (by dsimp only [z]; rw [eval_re_code])).eqTrans (GaussianL1.abs_ofNat x)
  have hi : Γ ⊢[PRAAx] zabs (im z) ≐ ad a b :=
    zabs_congr (v := ⟨a,b⟩) (by dsimp only [z]; rw [eval_im_code])
  have hcap : Γ ⊢[PRAAx] le (GaussianL1.norm1 z) ((F+T)*S) :=
    le_congr (congrAdd hr hi).eqSymm (by ipra_ring) (add_le_add₂ hx ha)
  have atS := bounded_of_same_denominator hS (ofGaussian_represents z S hS)
    (le_trans (GaussianL1.normSq_le_norm1_square z) (Common.mul_le_mul hcap hcap))
  exact bounded_radius_mono (point x S a b) ((F+T)*S) S (F+T) one hS (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) (le_refl _)) atS

private theorem height_cap (j U S H : PTm n)
    (hj : Γ ⊢[PRAAx] le j (two*U)) (hu : Γ ⊢[PRAAx] le U (S*H)) :
    Γ ⊢[PRAAx] le (ad j U) ((num 3*H)*S) := by
  have l := le_trans (LeanProofs.IPRA.Probability.RepresentedExpectation.ad_le_add j U)
    (add_le_add_right U hj)
  have e : Γ ⊢[PRAAx] two*U+U ≐ num 3*U := by ipra_ring
  exact le_trans (le_congr (.eqRefl _) e l)
    (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (num 3) hu))

def denominatorCost (h H : PTm n) : PTm n :=
  h*((num 3+num 3*H)+(two+num 3*H))

theorem denominator_distance (h L S U K j H : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hL : Γ ⊢[PRAAx] le L (two*S)) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hj : Γ ⊢[PRAAx] lt j (K*(two*U))) :
    Γ ⊢[PRAAx] distanceBounded (kernelDenominator h (K*L) (K*S) j (K*U))
      (kernelDenominator h L S (quo j K) U) (denominatorCost h H) S := by
  let j₀ := quo j K
  let T := num 3*H
  let z := point L S j₀ U
  let w := point (L+S) S j₀ U
  let f := point (K*L) (K*S) j (K*U)
  let g := point ((K*L)+(K*S)) (K*S) j (K*U)
  let h₀ := point h one zero zero
  have fS : Γ ⊢[PRAAx] le one (K*S) := positive_product _ _ hK hS
  have fU : Γ ⊢[PRAAx] le (K*U) ((K*S)*H) := le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left K hU)
  have fj : Γ ⊢[PRAAx] le j (two*(K*U)) := le_congr (.eqRefl _) (by ipra_ring) (le_of_lt hj)
  have cj := le_of_lt (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hK) hj)
  have hx : Γ ⊢[PRAAx] le ((K*L)+(K*S)) (num 3*(K*S)) := by
    have q := add_le_add_right (K*S) (mul_le_mul_left K hL)
    exact le_congr (.eqRefl _) (by ipra_ring) q
  have ha := height_cap j (K*U) (K*S) H fj fU
  have hb := height_cap j₀ U S H cj hU
  have e : Γ ⊢[PRAAx] point (K*(L+S)) (K*S) j (K*U) ≐ g := by
    ipra_congr (point (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [mul_add _ _ _,.eqRefl _,.eqRefl j,.eqRefl _] using [g]
  have d₀ := point_distance L S U K j hS hK
  have d₁ := distance_congr e (.eqRefl w) (.eqRefl _) (.eqRefl _) (point_distance (L+S) S U K j hS hK)
  have both := GaussianNameArithmetic.product_distance f z g w one one S (num 3+T) (two+T) hS
    d₀ d₁ (point_bound _ _ _ _ (num 3) T fS hx ha) (point_bound L S j₀ U two T hS hL hb)
  have hb₀ : Γ ⊢[PRAAx] bounded h₀ h one := by
    have zIm : Γ ⊢[PRAAx] ad zero zero ≐ zero :=
      (congrAdd (zero_monus zero) (zero_monus zero)).eqTrans (zero_add zero)
    have zeroIm : Γ ⊢[PRAAx] le (ad zero zero) (zero*one) :=
      le_congr zIm.eqSymm (zero_mul _).eqSymm (le_refl zero)
    exact bound_congr (.eqRefl _) (add_zero _) (.eqRefl _)
      (point_bound h one zero zero h zero (le_refl _)
        (le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm (le_refl _)) zeroIm)
  exact distance_congr (GaussianReciprocalHorner.qmul_associative h₀ f g).eqSymm
    (GaussianReciprocalHorner.qmul_associative h₀ z w).eqSymm
    (by dsimp only [denominatorCost,T]; ipra_ring) (.eqRefl _)
    (distance_mul_left_one hS hb₀ both)

theorem inverse_distance (h L S U K j H : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hL : Γ ⊢[PRAAx] le L (two*S)) (hquarter : Γ ⊢[PRAAx] le S (num 4*L))
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hj : Γ ⊢[PRAAx] lt j (K*(two*U))) :
    Γ ⊢[PRAAx] distanceBounded (reciprocal (kernelDenominator h (K*L) (K*S) j (K*U)))
      (reciprocal (kernelDenominator h L S (quo j K) U)) (num 16*denominatorCost h H) S :=
  let hf := kernel_denominator_real_lower h (K*L) (K*S) j (K*U) hh (positive_product _ _ hK hS)
    (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left K hquarter))
  let hc := kernel_denominator_real_lower h L S (quo j K) U hh hS hquarter
  distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (GaussianNameReciprocal.inverse_distance _ _ (num 4) _ _ (Common.one_le_succ (num 3)) hS hf hc
      (denominator_distance h L S U K j H hS hK hL hU hj))

def kernelCost (p y h S H : PTm n) : PTm n :=
  num 4*(powerCost p (y+h) S+powerCost p y S) +
    (num 3*phaseBudget y h)*(num 16*denominatorCost h H*unit p*unit p)

/-- The actual left smoothing sample satisfies a rational fine/coarse
cell estimate, including the denominator and approximation errors. -/
theorem kernel_cell_distance (p y h L S U K j H : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hL : Γ ⊢[PRAAx] le L (two*S)) (hquarter : Γ ⊢[PRAAx] le S (num 4*L))
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hj : Γ ⊢[PRAAx] lt j (K*(two*U)))
    (hylog : Γ ⊢[PRAAx] le (GaussianNameBounds.U logF y) S)
    (hYlog : Γ ⊢[PRAAx] le (GaussianNameBounds.U logF (y+h)) S) :
    Γ ⊢[PRAAx] distanceBounded (kernel p y h (K*L) (K*S) j (K*U))
      (kernel p y h L S (quo j K) U) (kernelCost p y h S H) (errorDenominator p S) := by
  let a := kernelNumerator p y h (K*L) (K*S) j (K*U)
  let b := kernelNumerator p y h L S (quo j K) U
  let u := reciprocal (kernelDenominator h (K*L) (K*S) j (K*U))
  let v := reciprocal (kernelDenominator h L S (quo j K) U)
  let I := num 16*denominatorCost h H
  let D := errorDenominator p S
  have hD := error_denominator_positive p S hS
  have hd := inverse_distance h L S U K j H hh hS hK hL hquarter hU hj
  have iu : Γ ⊢[PRAAx] bounded u (num 4) one :=
    kernel_inverse_bound h (K*L) (K*S) j (K*U) hh (positive_product _ _ hK hS)
      (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left K hquarter))
  have iv : Γ ⊢[PRAAx] distanceBounded u v (I*unit p*unit p) D :=
    distance_radius_scale (positive_product _ _ hS (unit_positive p)) (unit_positive p)
      (distance_radius_scale hS (unit_positive p) hd)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [kernelCost,I]; ipra_ring) (.eqRefl _)
    (GaussianNameArithmetic.product_distance a b u v _ _ D (num 4) (num 3*phaseBudget y h) hD
      (kernel_numerator_distance p y h L S U K j H hy hS hK hj hU hylog hYlog) iv iu
      (kernel_numerator_bound p y h L S (quo j K) U hy hS))

theorem kernel_bound (p y h L S a b : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hquarter : Γ ⊢[PRAAx] le S (num 4*L)) :
    Γ ⊢[PRAAx] bounded (kernel p y h L S a b) (num 12*phaseBudget y h) one :=
  bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (bounded_product_one (kernel_numerator_bound p y h L S a b hy hS)
      (kernel_inverse_bound h L S a b hh hS hquarter))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftKernelMesh
