import IPRADerivations.AnalyticNumberTheory.GRH.CountedDiskPrincipalBoundaryCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHorizontalWideChart

/-! Exact raw coordinates on the original signed horizontal chart. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalChartCoordinates

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (add code eval_im_code eval_re_code im re scale)
open CountedDiskPrincipalBoundaryCoordinates (real_from_radius realNumerator)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalHorner (ofGaussian_canonical ofGaussian_represents
  qadd_canonical qadd_represents qmul qzero canonical_unique represents_congr represents_rescale)
open GaussianRationalL1 (rawDen rawGaussian raw_represents)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qadd_congr qmul_zero_right)
open GaussianReciprocalHorner (qadd_zero_right)
open GaussianRootAlgebra (equal_of_values equal_refl im_add im_scale re_add re_scale)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedHorizontalContourGeometry (centered)
open RetainedHorizontalCostDiskMask (center)
open RetainedHorizontalWideChart (atPoint diskRadius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem at_center (J : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] atPoint J qzero top ≐ center J top :=
  (qadd_congr (.eqRefl _) (qmul_zero_right _)).eqTrans
    (qadd_zero_right _ (ofGaussian_canonical _ _ Common.one_le_two))

/-- The coordinates of the chart query are exactly those obtained by
adding its radius-scaled offset to the signed physical center. The
original right-half-plane margin is 1/32, before applying any raw
Dirichlet estimates. -/
theorem chart_readback (J w : PTm n) (top : Bool) (hw : Γ ⊢[PRAAx] bounded w one one) :
    let U := qmul diskRadius w
    let E := rawDen U
    let G := rawGaussian U
    let a := realNumerator two U
    let Y := two*J+one
    let p := E*(if top then Y else zero)+two*(im G).pos
    let r := E*(if top then zero else Y)+two*(im G).neg
    Γ ⊢[PRAAx] le one E ⋏ le E (num 32*a) ⋏
      (atPoint J w top ≐ centered J (two*a) (two*E) p r) := by
  intro U E G a Y p r
  let C := code (⟨num 4,two*anchor J⟩ : ZT n)
    (⟨if top then Y else zero,if top then zero else Y⟩ : ZT n)
  let V := code (⟨two*a,(two*E)*anchor J⟩ : ZT n) (⟨p,r⟩ : ZT n)
  have d : Γ ⊢[PRAAx] le one (num 32 : PTm n) := Common.one_le_succ (num 31)
  have u : Γ ⊢[PRAAx] bounded U (num 63) (num 32) :=
    bound_congr (.eqRefl _) (Common.mul_one_right _) (Common.mul_one_right _)
      (bounded_product diskRadius w _ _ _ _ d (le_refl one) (radius_bounded _ _ d) hw)
  have numerator : Γ ⊢[PRAAx] num 63 ≐ monus (num 32*two) one :=
    ((congrMonus (by ipra_ring : Γ ⊢[PRAAx] num 32*two ≐ one+num 63) (.eqRefl one)).eqTrans
      (add_monus' (num 63) one)).eqSymm
  have read := real_from_radius two (num 32) U Common.one_le_two d
    (bound_congr (.eqRefl _) numerator (.eqRefl _) u)
  have hE := read.andE₁
  have hD := Common.one_le_mul two E Common.one_le_two hE
  have hC := represents_rescale (Γ := Γ) (center J top) C two E (ofGaussian_represents C two Common.one_le_two)
  have hU := represents_congr (Γ := Γ) (.eqRefl _) (equal_refl _) (mul_comm E two)
    (represents_rescale U G E two (raw_represents U))
  have hsum := qadd_represents (center J top) U (scale E C) (scale two G) (two*E) hD hC hU
  have he : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (add (scale E C) (scale two G)) V := by
    apply equal_of_values
    · rw [re_add,re_scale,re_scale]
      dsimp only [C,V]
      rw [eval_re_code,eval_re_code]
      simp only [ZT.toZ]
      have e := natEq read.andE₂.andE₂
      change Groth.ι (LeanProofs.IPRA.Q.mk Γ (two*E+(re G).pos)) =
        Groth.ι (LeanProofs.IPRA.Q.mk Γ ((re G).neg+a)) at e
      ipra_simps
      linear_combination 2*e
    · rw [im_add,im_scale,im_scale]
      dsimp only [C,V,p,r]
      rw [eval_im_code,eval_im_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
  exact .andI hE (.andI read.andE₂.andE₁
    (canonical_unique _ _ _ _ (qadd_canonical _ _) (ofGaussian_canonical _ _ hD) hD
      (represents_congr (.eqRefl _) he (.eqRefl _) hsum) (ofGaussian_represents V _ hD)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalChartCoordinates
