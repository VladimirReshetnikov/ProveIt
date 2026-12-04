import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalBoundaryCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalWideChart

/-! Exact raw coordinates on the original signed horizontal chart. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalChartCoordinates

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (add code eval_im_code eval_re_code im normSq normSq_code re scale)
open CountedDiskPrincipalBoundaryCoordinates (real_from_radius realNumerator)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radius_bounded radiusNumerator radiusPoint radius_represents)
open GaussianRationalHorner (ofGaussian_canonical ofGaussian_represents
  qadd qadd_canonical qadd_represents qmul qzero canonical_unique represents_congr represents_rescale)
open GaussianRationalL1 (rawDen rawGaussian raw_represents)
open GaussianRationalMetric (bounded bounded_of_cleared)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qadd_congr qmul_zero_right)
open GaussianReciprocalHorner (qadd_zero_right)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRootAlgebra (equal_of_values equal_refl im_add im_scale re_add re_scale)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedHorizontalContourGeometry (centered point)
open RetainedHorizontalCostDiskMask (center)
open RetainedHorizontalWideChart (atPoint binAtPoint binCenter diskRadius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem bin_at_center (J j : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] binAtPoint J j qzero top ≐ binCenter J j top :=
  (qadd_congr (.eqRefl _) (qmul_zero_right _)).eqTrans
    (qadd_zero_right _ (ofGaussian_canonical _ _ Common.one_le_two))

theorem at_center (J : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] atPoint J qzero top ≐ center J top :=
  bin_at_center J J top

/-- The coordinates of the chart query are exactly those obtained by
adding its radius-scaled offset to the signed physical center. The
original right-half-plane margin is 1/32, before applying any raw
Dirichlet estimates. -/
theorem bin_chart_readback (J j w : PTm n) (top : Bool) (hw : Γ ⊢[PRAAx] bounded w one one) :
    let U := qmul diskRadius w
    let E := rawDen U
    let G := rawGaussian U
    let a := realNumerator two U
    let Y := two*j+one
    let p := E*(if top then Y else zero)+two*(im G).pos
    let r := E*(if top then zero else Y)+two*(im G).neg
    Γ ⊢[PRAAx] le one E ⋏ le E (num 32*a) ⋏
      (binAtPoint J j w top ≐ centered J (two*a) (two*E) p r) := by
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
  have hC := represents_rescale (Γ := Γ) (binCenter J j top) C two E (ofGaussian_represents C two Common.one_le_two)
  have hU := represents_congr (Γ := Γ) (.eqRefl _) (equal_refl _) (mul_comm E two)
    (represents_rescale U G E two (raw_represents U))
  have hsum := qadd_represents (binCenter J j top) U (scale E C) (scale two G) (two*E) hD hC hU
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

theorem chart_readback (J w : PTm n) (top : Bool) (hw : Γ ⊢[PRAAx] bounded w one one) :
    let U := qmul diskRadius w
    let E := rawDen U
    let G := rawGaussian U
    let a := realNumerator two U
    let Y := two*J+one
    let p := E*(if top then Y else zero)+two*(im G).pos
    let r := E*(if top then zero else Y)+two*(im G).neg
    Γ ⊢[PRAAx] le one E ⋏ le E (num 32*a) ⋏
      (atPoint J w top ≐ centered J (two*a) (two*E) p r) :=
  bin_chart_readback J J w top hw

private def physicalCenter (J : PTm n) (top : Bool) : PTm n :=
  point (num 4) two (if top then two*J+one else zero) (if top then zero else two*J+one)

private theorem restore_center (J j : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] qadd (radiusPoint (anchor J) one) (binCenter J j top) ≐ physicalCenter j top := by
  let A := anchor J
  let p := if top then two*j+one else zero
  let r := if top then zero else two*j+one
  let U := code (⟨num 4,two*A⟩ : ZT n) (⟨p,r⟩ : ZT n)
  let V := code (ZT.ofNat (num 4)) (⟨p,r⟩ : ZT n)
  let W := scale two (radiusNumerator A)
  let c := radiusPoint A one
  have hr := represents_rescale (Γ := Γ) c (radiusNumerator A) one two (radius_represents A one (le_refl one))
  have h := qadd_represents c (binCenter J j top) W U two Common.one_le_two
    (represents_congr (.eqRefl _) (equal_refl _) (one_mul _) hr)
    (ofGaussian_represents U two Common.one_le_two)
  have he : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (add W U) V := by
    apply equal_of_values
    · rw [re_add]
      dsimp only [W,U,V,radiusNumerator]
      rw [re_scale,eval_re_code,eval_re_code,eval_re_code]
      simp only [ZT.toZ,ZT.ofNat]
      ipra_simps
      ring
    · rw [im_add]
      dsimp only [W,U,V,radiusNumerator]
      rw [im_scale,eval_im_code,eval_im_code,eval_im_code]
      simp only [ZT.toZ,ZT.ofNat]
      ipra_simps
      ring
  exact canonical_unique _ _ _ _ (qadd_canonical _ _) (ofGaussian_canonical _ _ Common.one_le_two)
    Common.one_le_two (represents_congr (.eqRefl _) he (.eqRefl _) h)
    (ofGaussian_represents V two Common.one_le_two)

private theorem physical_center_bound (J : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] bounded (physicalCenter J top) (J+num 3) one := by
  let Y := two*J+one
  let V := code (ZT.ofNat (num 4))
    (⟨if top then Y else zero,if top then zero else Y⟩ : ZT n)
  apply bounded_of_cleared _ V two _ _ Common.one_le_two (le_refl one)
    (ofGaussian_represents V two Common.one_le_two)
  have norm : Γ ⊢[PRAAx] normSq V ≐ num 16+Y*Y := by
    apply deriveNat
    cases top <;> simp only [V,normSq_code,ZT.toZ,ZT.ofNat,Bool.false_eq_true,if_false,if_true]
    all_goals
      ipra_simps
      ring
  have en := natEq norm
  ipra_le 20*sl (zero_le J) + 19*sl (zero_le one) using
    try ipra_simps
    rw [en]
    dsimp only [Y]
    try ipra_simps
    ring

/-- A physical query on either signed bin chart has norm at most `j+5`. -/
theorem bin_physical_query_bound (J j w : PTm n) (top : Bool) (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] bounded (qadd (radiusPoint (anchor J) one) (binAtPoint J j w top)) (j+num 5) one := by
  let U := qmul diskRadius w
  let c := radiusPoint (anchor J) one
  have hd : Γ ⊢[PRAAx] le one (num 32 : PTm n) := Common.one_le_succ (num 31)
  have u : Γ ⊢[PRAAx] bounded U (num 63) (num 32) :=
    bound_congr (.eqRefl _) (Common.mul_one_right _) (Common.mul_one_right _)
      (bounded_product diskRadius w _ _ _ _ hd (le_refl one) (radius_bounded _ _ hd) hw)
  have cap := bounded_radius_mono U (num 63) (num 32) two one hd (le_refl one)
    (le_of_eq_add (d := one) (by ipra_ring)) u
  have e := (qadd_associative (Γ := Γ) c (binCenter J j top) U).eqSymm.eqTrans
    (qadd_congr (restore_center J j top) (.eqRefl U))
  exact bound_congr e.eqSymm (by ipra_ring) (.eqRefl _)
    (bounded_sum_one (physical_center_bound j top) cap)

theorem physical_query_bound (J w : PTm n) (top : Bool) (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] bounded (qadd (radiusPoint (anchor J) one) (atPoint J w top)) (J+num 5) one :=
  bin_physical_query_bound J J w top hw

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalChartCoordinates
