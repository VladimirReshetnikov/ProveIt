import IPRADerivations.AnalyticNumberTheory.GRH.CountedDiskPrincipalTaylorChart
import IPRADerivations.AnalyticNumberTheory.GRH.PrincipalMeanFreePrefix

/-! Centered-domain room for every rational unit point of the original
principal counted circle. -/

set_option autoImplicit false
set_option maxHeartbeats 150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalBoundaryGeometry

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code normSq normSq_code add scale eval_re_code eval_im_code)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint circleRadius)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radius_bounded radiusPoint radiusNumerator radius_represents)
open GaussianRationalHorner (qmul qadd qadd_canonical qadd_represents ofGaussian ofGaussian_canonical
  ofGaussian_represents canonical_unique represents_rescale represents_congr)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRootAlgebra (equal_of_values re_add im_add re_scale im_scale)
open GaussianRationalMetric (bounded bounded_of_cleared)
open GaussianRationalPowerDifference (bounded_sum_same bounded_sum_one)
open PrincipalMeanFreePrefix (regularizingFactor)
open GaussianRationalReciprocal (bound_congr bounded_product)
open QuarticTaylorCoefficientProgram (anchor)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private theorem anchor_lower (J : PTm n) : Γ ⊢[PRAAx] le two (anchor J) := by
  have hK : Γ ⊢[PRAAx] le one (J+num 12) := le_trans (Common.one_le_succ (num 11)) (le_add_left _ _)
  have hK2 := pw_one_le hK two
  have hpower : Γ ⊢[PRAAx] le two (pw two (num 10)) :=
    le_congr (Common.pw_one two) (.eqRefl _)
      (pw_le_pw_exp Common.one_le_two (Common.one_le_succ (num 9)))
  exact le_trans hpower
    (le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left (pw two (num 10)) hK2))

private theorem center_radius (J S H j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) :
    Γ ⊢[PRAAx] bounded (vertexCenter J S H j) (num 16*monus (anchor J) two+one) (num 16) := by
  let A := anchor J
  let X := monus A two
  let K := J+num 12
  let Y := S*H
  let Z := code (ZT.ofNat zero) ⟨j,Y⟩
  have hK : Γ ⊢[PRAAx] le one K := le_trans (Common.one_le_succ (num 11)) (le_add_left (num 12) J)
  have hKK := Common.mul_le_mul hK hK
  have hAeq : Γ ⊢[PRAAx] A ≐ num 1024*(K*K) := congrMul (pw_numeral 2 10) (Common.pw_two K)
  have hHK : Γ ⊢[PRAAx] le H K :=
    le_trans hH (le_of_eq_add (d := num 4) (by unfold K; ipra_ring))
  have hHH := Common.mul_le_mul hHK hHK
  have hA : Γ ⊢[PRAAx] le two A := anchor_lower J
  have hx : Γ ⊢[PRAAx] A ≐ two+X := eq_add_of_le hA
  have hroom : Γ ⊢[PRAAx] le (num 256*(H*H)) (num 32*X+one) := by
    have ha := natEq hAeq
    have e := natEq hx
    ipra_simps
    ipra_le 256*sl hHH + 63*sl hKK + 32449*sl (zero_le (K*K)) using
      linear_combination 32*ha - 32*e
  have hy : Γ ⊢[PRAAx] le (normSq Z) (Y*Y) := by
    ipra_le 𝔞 j*sl hj using
      simp only [Z, normSq_code, ZT.toZ, ZT.ofNat]
      dsimp only [Y]
      ipra_simps
      ring
  have hn : Γ ⊢[PRAAx] normSq (vertexNumerator J S H (two*S) j) ≐ (S*X)*(S*X)+normSq Z := by
    apply deriveNat
    ipra_simps
    simp only [vertexNumerator, Z, normSq_code, ZT.toZ, ZT.ofNat]
    dsimp only [Y]
    have e := natEq hx
    change 𝔞 (anchor J) = 𝔞 (two+X) at e
    ipra_simps
    rw [e]
    ring
  apply bounded_of_cleared _ _ _ _ _ hS (Common.one_le_succ (num 15))
    (centered_vertex_represents J S H (two*S) j hS)
  have e := natEq hn
  have h := mul_le_mul_right (S*S) hroom
  change Γ ⊢[PRAAx] le ((num 16*num 16)*normSq (vertexNumerator J S H (two*S) j))
    (((num 16*X+one)*(num 16*X+one))*(S*S))
  ipra_le 256*sl hy + sl h using
    try ipra_simps
    rw [e]
    dsimp only [Y]
    ipra_simps
    ring

theorem chart_query_radius (J S H j w : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] bounded (chartPoint (vertexCenter J S H j) w)
      (monus (num 16*anchor J) one) (num 16) := by
  let A := anchor J
  let X := monus A two
  let R := monus (num 16*A) one
  let c := vertexCenter J S H j
  have h16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  let cw := GaussianRationalHorner.qmul circleRadius w
  have rot : Γ ⊢[PRAAx] bounded cw (num 15) (num 8) :=
    bound_congr (.eqRefl _) (Common.mul_one_right _) (Common.mul_one_right _)
      (bounded_product circleRadius w (num 15) (num 8) one one h8 (le_refl one)
        (radius_bounded _ _ h8) hw)
  have eq : Γ ⊢[PRAAx] num 15*num 16 ≐ num 30*num 8 := by ipra_ring
  have rot' : Γ ⊢[PRAAx] bounded (GaussianRationalHorner.qmul circleRadius w) (num 30) (num 16) :=
    bounded_radius_mono cw (num 15) (num 8) (num 30) (num 16) h8 h16
      (le_congr eq.eqSymm (.eqRefl _) (le_refl _)) rot
  have hA : Γ ⊢[PRAAx] le two A := anchor_lower J
  have base : Γ ⊢[PRAAx] le (num 32) (num 16*A) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 16) hA)
  have hR := le_trans (Common.one_le_succ (num 31)) base
  have hx := natEq (eq_add_of_le hA)
  have har := natEq (eq_add_of_le hR)
  have e : Γ ⊢[PRAAx] num 16*X+one+num 30 ≐ R := by
    apply deriveNat
    ipra_simps
    linear_combination har - 16*hx
  exact bound_congr (.eqRefl _) e (.eqRefl _)
    (bounded_sum_same _ _ _ _ _ h16 (center_radius J S H j hS hH hj) rot')

theorem chart_query_in_source (J S H j w : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] bounded (chartPoint (vertexCenter J S H j) w) (succ (anchor J)) one := by
  have h16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
  have cap := le_trans (Γ := Γ) (Common.monus_le_self (num 16*anchor J) one)
    (mul_le_mul_left (num 16) (le_succ_self (anchor J)))
  exact bounded_radius_mono _ _ _ _ _ h16 (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (mul_comm _ _) cap)
    (chart_query_radius J S H j w hS hH hj hw)

private def centerPoleCode (S H j : PTm n) : PTm n :=
  code (ZT.ofNat S) ⟨j,S*H⟩

private theorem pole_chart_value (J S H j w : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] regularizingFactor (anchor J) (chartPoint (vertexCenter J S H j) w) ≐
      qadd (ofGaussian (centerPoleCode S H j) S) (qmul circleRadius w) := by
  let A := anchor J
  let c := vertexCenter J S H j
  let V := vertexNumerator J S H (two*S) j
  let b := radiusPoint (monus A one) one
  let B := radiusNumerator (monus A one)
  let W := centerPoleCode S H j
  let g := ofGaussian W S
  let U := qmul circleRadius w
  have hA : Γ ⊢[PRAAx] le one A := le_trans Common.one_le_two (anchor_lower J)
  have bal := natEq (eq_add_of_le hA)
  have sumEq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (add (scale S B) V) W := by
    apply equal_of_values
    · rw [re_add, re_scale]
      dsimp only [B, V, W, radiusNumerator, vertexNumerator, centerPoleCode]
      rw [eval_re_code, eval_re_code, eval_re_code]
      simp only [ZT.toZ, ZT.ofNat]
      ipra_simps
      linear_combination -𝔞 S*bal
    · rw [im_add, im_scale]
      dsimp only [B, V, W, radiusNumerator, vertexNumerator, centerPoleCode]
      rw [eval_im_code, eval_im_code, eval_im_code]
      simp only [ZT.toZ, ZT.ofNat]
      ipra_simps
      ring
  have rb := represents_rescale (Γ := Γ) b B one S (radius_represents (monus A one) one (le_refl one))
  have shift : Γ ⊢[PRAAx] qadd b c ≐ g :=
    canonical_unique _ _ _ _ (qadd_canonical _ _) (ofGaussian_canonical _ _ hS) hS
      (represents_congr (.eqRefl _) sumEq (.eqRefl _)
        (qadd_represents _ _ _ _ _ hS
          (represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) (one_mul _) rb)
          (centered_vertex_represents J S H (two*S) j hS)))
      (ofGaussian_represents _ _ hS)
  have e : Γ ⊢[PRAAx] regularizingFactor A (chartPoint c w) ≐ qadd g U :=
    (qadd_associative b c U).eqSymm.eqTrans
      (GaussianRationalSyntheticDivision.qadd_congr shift (.eqRefl _))
  exact e

/-- The original adjacent-radius estimate remains available at all heights. -/
theorem pole_multiplier_bound (J S H j w : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] bounded (regularizingFactor (anchor J) (chartPoint (vertexCenter J S H j) w))
      (H+num 3) one := by
  let W := centerPoleCode S H j
  let g := ofGaussian W S
  let U := qmul circleRadius w
  have hG : Γ ⊢[PRAAx] bounded g (H+one) one := by
    apply bounded_of_cleared _ _ _ _ _ hS (le_refl one) (ofGaussian_represents _ _ hS)
    have addY := mul_le_mul_right (Γ := Γ) (S*S) (zero_le H)
    ipra_le 𝔞 j*sl hj + 2*sl addY using
      dsimp only [W,centerPoleCode]
      simp only [normSq_code, ZT.toZ, ZT.ofNat]
      ipra_simps
      ring
  have hd : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have hU : Γ ⊢[PRAAx] bounded U two one := by
    have u := bounded_product circleRadius w (num 15) (num 8) one one hd (le_refl one)
      (radius_bounded _ _ hd) hw
    exact bounded_radius_mono U (num 15*one) (num 8*one) two one
      (le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm hd) (le_refl one)
      (le_congr (by ipra_ring) (by ipra_ring) (le_succ_self (num 15))) u
  exact bound_congr (pole_chart_value J S H j w hS).eqSymm (by ipra_ring) (.eqRefl _)
    (bounded_sum_one hG hU)

/-- At report height at least eight, the actual multiplier has norm at
most H+2. The real unit component costs at most one eighth in radius. -/
theorem pole_multiplier_sharp (J S H j w : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le (num 8) H)
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] bounded (regularizingFactor (anchor J) (chartPoint (vertexCenter J S H j) w))
      (H+two) one := by
  let W := centerPoleCode S H j
  let g := ofGaussian W S
  let U := qmul circleRadius w
  let E := num 8*H+one
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have source : Γ ⊢[PRAAx] le (normSq W) ((S*S)+(H*S)*(H*S)) := by
    ipra_le 𝔞 j*sl hj using
      dsimp only [W,centerPoleCode]
      simp only [normSq_code,ZT.toZ,ZT.ofNat]
      ipra_simps
      ring
  have base : Γ ⊢[PRAAx] le (num 63) (num 128) :=
    le_of_eq_add (d := num 65) (by ipra_ring)
  have pad : Γ ⊢[PRAAx] le (num 63) (num 16*H) :=
    le_trans base (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 16) hH))
  have extra := mul_le_mul_right (S*S) pad
  have gcap : Γ ⊢[PRAAx] bounded g E (num 8) := by
    apply bounded_of_cleared _ _ _ _ _ hS h8 (ofGaussian_represents _ _ hS)
    ipra_le 64*sl source + sl extra using
      dsimp only [E]
      ipra_simps
      ring
  have ucap : Γ ⊢[PRAAx] bounded U (num 15) (num 8) :=
    bound_congr (.eqRefl _) (Common.mul_one_right _) (Common.mul_one_right _)
      (bounded_product circleRadius w (num 15) (num 8) one one h8 (le_refl one)
        (radius_bounded _ _ h8) hw)
  have cap := bounded_sum_same _ _ _ _ _ h8 gcap ucap
  exact bounded_radius_mono _ _ _ _ _ h8 (le_refl one)
    (le_congr (by dsimp only [E]; ipra_ring) (.eqRefl _) (le_refl _))
    (bound_congr (pole_chart_value J S H j w hS).eqSymm (.eqRefl _) (.eqRefl _) cap)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalBoundaryGeometry
