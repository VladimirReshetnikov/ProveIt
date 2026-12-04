import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalExteriorFold
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalDiskRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalWideChart

/-! The original signed horizontal strip stays inside each marked disk. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalExteriorClearance

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code scale normSq normSq_code eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_scale im_scale re_sub im_sub)
open GaussianRationalHorner (positive_product represents_congr represents_rescale ofGaussian_represents)
open GaussianRationalMetric (bounded qsub qsub_represents bounded_of_cleared)
open GaussianRationalReciprocal (bound_congr)
open RetainedHorizontalContourGeometry (centered)
open RetainedHorizontalCostDiskMask (center)
open RetainedHorizontalWideChart (binCenter)
open QuarticTaylorCoefficientProgram (anchor)
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Probability.MedianWeighted (ad_le_of ad_le_of₁)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def verticalNumerator (U : PTm n) (top : Bool) : ZT n :=
  ⟨if top then U else zero, if top then zero else U⟩

private def displacementNumerator (x S U J : PTm n) (top : Bool) : PTm n :=
  let y := (num 4*J+two)*S
  code ⟨num 4*x,num 8*S⟩ (if top then ⟨num 4*U,y⟩ else ⟨y,num 4*U⟩)

private theorem bin_displacement (J j x S U : PTm n) (top : Bool)
    (hS : Γ ⊢[PRAAx] le one S) :
    let D := num 4*S
    let p := centered J x S (if top then U else zero) (if top then zero else U)
    Γ ⊢[PRAAx] GaussianRationalHorner.represents (qsub p (binCenter J j top))
      (displacementNumerator x S U j top) D := by
  let D := num 4*S
  let p := centered J x S (if top then U else zero) (if top then zero else U)
  let C := two*j+one
  let a := code ⟨x,S*anchor J⟩ (verticalNumerator U top)
  let b := code ⟨num 4,two*anchor J⟩ (verticalNumerator C top)
  let u := scale (num 4) a
  let v := scale (two*S) b
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (Common.one_le_succ (num 3)) hS
  have htwo : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_two
  have point := represents_rescale p a S (num 4) (ofGaussian_represents a S hS)
  have middle := represents_rescale (binCenter J j top) b two (two*S) (ofGaussian_represents b two htwo)
  have point' := represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) (mul_comm S (num 4)) point
  have middle' := represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _)
    (by dsimp only [D]; ipra_ring : Γ ⊢[PRAAx] two*(two*S) ≐ D) middle
  have raw := qsub_represents p (binCenter J j top) u v D hD point' middle'
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (GaussianRootAlgebra.sub u v)
      (displacementNumerator x S U j top) := by
    apply equal_of_values
    · dsimp only [u,v,a,b,displacementNumerator]
      rw [re_sub,re_scale,re_scale,eval_re_code,eval_re_code,eval_re_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
    · cases top <;>
        dsimp only [u,v,a,b,C,displacementNumerator,verticalNumerator,Bool.false_eq_true,if_false,if_true] <;>
        rw [im_sub,im_scale,im_scale,eval_im_code,eval_im_code,eval_im_code] <;>
        simp only [ZT.toZ,Bool.false_eq_true,if_false,if_true] <;> ipra_simps <;> ring
  exact represents_congr (.eqRefl _) e (.eqRefl _) raw

private theorem displacement_norm (x S U J : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] normSq (displacementNumerator x S U J top) ≐
      ad (num 4*x) (num 8*S)*ad (num 4*x) (num 8*S)+
        ad (num 4*U) ((num 4*J+two)*S)*ad (num 4*U) ((num 4*J+two)*S) := by
  let X := (⟨num 4*x,num 8*S⟩ : ZT n)
  let T := (⟨num 4*U,(num 4*J+two)*S⟩ : ZT n)
  have rx := sq_nat (Γ := Γ) X
  have tx := sq_nat (Γ := Γ) T
  rw [ZT.toZ_sq] at rx tx
  apply deriveNat
  cases top
  · dsimp only [displacementNumerator,Bool.false_eq_true,if_false]
    rw [normSq_code,rx]
    simp only [Bool.false_eq_true,if_false]
    have back : ZT.toZ Γ (⟨(num 4*J+two)*S,num 4*U⟩ : ZT n) = -ZT.toZ Γ T := by
      simp only [T,ZT.toZ]
      ring
    rw [back,neg_sq,tx]
    change 𝔞(ad (num 4*x) (num 8*S)*ad (num 4*x) (num 8*S))+
      𝔞(ad (num 4*U) ((num 4*J+two)*S)*ad (num 4*U) ((num 4*J+two)*S)) = _
    rw [Q.mk_add,map_add]
  · dsimp only [displacementNumerator,if_true]
    rw [normSq_code,rx]
    simp only [if_true]
    rw [tx]
    change 𝔞(ad (num 4*x) (num 8*S)*ad (num 4*x) (num 8*S))+
      𝔞(ad (num 4*U) ((num 4*J+two)*S)*ad (num 4*U) ((num 4*J+two)*S)) = _
    rw [Q.mk_add,map_add]

/-- A point in any signed unit bin lies in the radius-233/128 disk about
its report center, with the Taylor anchor fixed by the full report. -/
theorem bin_center_distance (J j x S U : PTm n) (top : Bool)
    (hS : Γ ⊢[PRAAx] le one S)
    (hx₀ : Γ ⊢[PRAAx] le S (num 4*x)) (hx₁ : Γ ⊢[PRAAx] le x (two*S))
    (hy₀ : Γ ⊢[PRAAx] le (S*j) U) (hy₁ : Γ ⊢[PRAAx] le U (S*succ j)) :
    Γ ⊢[PRAAx] bounded
      (qsub (centered J x S (if top then U else zero) (if top then zero else U)) (binCenter J j top))
      (num 233) (num 128) := by
  let D := num 4*S
  let g := displacementNumerator x S U j top
  let y := (num 4*j+two)*S
  let R := num 7*S
  let I := two*S
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (Common.one_le_succ (num 3)) hS
  have h128 : Γ ⊢[PRAAx] le one (num 128 : PTm n) := Common.one_le_succ (num 127)
  have hx : Γ ⊢[PRAAx] le (ad (num 4*x) (num 8*S)) R :=
    ad_le_of₁ (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (num 4) hx₁))
      (le_congr (by dsimp only [R]; ipra_ring) (.eqRefl _) (add_le_add_right R hx₀))
  have hy : Γ ⊢[PRAAx] le (ad (num 4*U) y) I :=
    ad_le_of (le_congr (.eqRefl _) (by dsimp only [y,I]; ipra_ring) (mul_le_mul_left (num 4) hy₁))
      (le_congr (by dsimp only [y,I]; ipra_ring) (.eqRefl _)
        (add_le_add_right I (mul_le_mul_left (num 4) hy₀)))
  have hnorm : Γ ⊢[PRAAx] le (normSq g) (num 53*(S*S)) :=
    le_congr (displacement_norm x S U j top).eqSymm (by dsimp only [R,I]; ipra_ring)
      (Common.add_le_add (Common.mul_le_mul hx hx) (Common.mul_le_mul hy hy))
  have outer : Γ ⊢[PRAAx] le ((num 128*num 128)*(num 53*(S*S))) ((num 233*num 233)*(D*D)) :=
    le_of_eq_add (d := num 272*(S*S)) (by unfold D; ipra_ring)
  exact bounded_of_cleared _ _ _ _ _ hD h128 (bin_displacement J j x S U top hS)
    (le_trans (mul_le_mul_left (num 128*num 128) hnorm) outer)


/-- Every point of the original horizontal segment lies in the explicit
233/128 disk about its signed report center. -/
theorem horizontal_center_distance (J x S U : PTm n) (top : Bool)
    (hS : Γ ⊢[PRAAx] le one S)
    (hx₀ : Γ ⊢[PRAAx] le S (num 4*x)) (hx₁ : Γ ⊢[PRAAx] le x (two*S))
    (hy₀ : Γ ⊢[PRAAx] le (S*J) U) (hy₁ : Γ ⊢[PRAAx] le U (S*succ J)) :
    Γ ⊢[PRAAx] bounded
      (qsub (centered J x S (if top then U else zero) (if top then zero else U)) (center J top))
      (num 233) (num 128) :=
  bin_center_distance J J x S U top hS hx₀ hx₁ hy₀ hy₁

open RetainedHorizontalCostDiskMask (diskBit disk_bit_cases disk_bit_lt_iff clearedDistanceSquare clearedRadiusSquare
  radiusNumerator radiusDenominator)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (bounded_iff bounded_to_cleared distanceBounded)
open GaussianRationalLowerBounds (lower lower_from_representation lower_to_cleared)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalReciprocal (bounded_sum)

/-- Read the common lower radius from a cleared exterior distance. -/
theorem outside_center_lower (c R a r : PTm n)
    (outer : let z := qsub c r
      let D := rawDen z
      let N := normSq (rawGaussian z)
      let A := radiusNumerator R a
      let B := radiusDenominator R
      Γ ⊢[PRAAx] le (A*A*(D*D)) (B*B*N)) :
    Γ ⊢[PRAAx] lower (qsub c r) (num 123) (num 64) := by
  let z := qsub c r
  let D := rawDen z
  let N := normSq (rawGaussian z)
  let C := num 5*(length R+two)
  let A := radiusNumerator R a
  let B := radiusDenominator R
  have hD : Γ ⊢[PRAAx] le one D := raw_den_positive z
  have h64 : Γ ⊢[PRAAx] le one (num 64 : PTm n) := Common.one_le_succ (num 63)
  have hC : Γ ⊢[PRAAx] le one C := positive_product _ _ (Common.one_le_succ (num 4))
    (le_trans Common.one_le_two (le_add_left two (length R)))
  have eu : Γ ⊢[PRAAx] B ≐ num 64*C := by unfold B C radiusDenominator; ipra_ring
  have scale : Γ ⊢[PRAAx] num 615*(length R+two) ≐ num 123*C := by unfold C; ipra_ring
  have ea : Γ ⊢[PRAAx] le (num 123*C) A :=
    le_congr scale (by unfold A radiusNumerator; ipra_ring) (le_add_right (num 615*(length R+two)) (a+one))
  have scaled : Γ ⊢[PRAAx] le ((C*C)*(num 123*num 123*(D*D))) ((C*C)*(num 64*num 64*N)) := by
    have left := mul_le_mul_right (D*D) (Common.mul_le_mul ea ea)
    exact le_congr (by ipra_ring)
      ((congrMul (congrMul eu eu) (.eqRefl _)).eqTrans (by ipra_ring)) (le_trans left outer)
  exact lower_from_representation _ _ _ _ _ hD h64 (raw_represents z)
    (Common.mul_cancel_le (positive_product _ _ hC hC) scaled)

/-- A rejected occurrence is at least 123/64 from the original disk center.
The conclusion holds at the boundary as well. -/
theorem omitted_root_center_lower (J R a r : PTm n) (top : Bool)
    (h : Γ ⊢[PRAAx] diskBit J R a r top ≐ zero) :
    Γ ⊢[PRAAx] lower (qsub (center J top) r) (num 123) (num 64) := by
  let z := qsub (center J top) r
  let D := rawDen z
  let N := normSq (rawGaussian z)
  let A := radiusNumerator R a
  let B := radiusDenominator R
  apply outside_center_lower (center J top) R a r
  refine .orE (lt_or_le (B*B*N) (A*A*(D*D))) ?_ Prf.hyp0
  have s := (disk_bit_lt_iff (Γ := lt (B*B*N) (A*A*(D*D)) :: Γ) J R a r top).iffMpr Prf.hyp0
  exact succ_ne_zero' _ (s.eqSymm.eqTrans h.wk)

/-- A query in a report unit-bin disk has reciprocal clearance from every
root outside the disk of radius 123/64 about the same center. -/
theorem pole_lower_of_center (c p r : PTm n)
    (hd : Γ ⊢[PRAAx] bounded (qsub p c) (num 233) (num 128))
    (hm : Γ ⊢[PRAAx] lower (qsub c r) (num 123) (num 64)) :
    Γ ⊢[PRAAx] lower (qsub p r) one (num 10) := by
  let x := qsub p r
  let z := qsub c r
  let D := rawDen x
  let N := normSq (rawGaussian x)
  let E := rawDen z
  let M := normSq (rawGaussian z)
  let L := one*one*(D*D)
  let B := num 10*num 10*N
  have h10 : Γ ⊢[PRAAx] le one (num 10 : PTm n) := Common.one_le_succ (num 9)
  have h128 : Γ ⊢[PRAAx] le one (num 128 : PTm n) := Common.one_le_succ (num 127)
  have h64 : Γ ⊢[PRAAx] le one (num 64 : PTm n) := Common.one_le_succ (num 63)
  have h1280 : Γ ⊢[PRAAx] le one (num 1280 : PTm n) := Common.one_le_succ (num 1279)
  have hE : Γ ⊢[PRAAx] le one E := raw_den_positive z
  have hD : Γ ⊢[PRAAx] le one D := raw_den_positive x
  have out := lower_to_cleared z (rawGaussian z) E (num 123) (num 64)
    hE h64 (raw_represents z) hm
  have safe : Γ ⊢[PRAAx] le L B := by
    refine .orE (lt_or_le B L) ?_ Prf.hyp0
    let Δ := lt B L :: Γ
    have main : Δ ⊢[PRAAx] le B L := le_of_lt Prf.hyp0
    have hx : Δ ⊢[PRAAx] bounded x one (num 10) :=
      (bounded_iff x (rawGaussian x) D one (num 10) hD.wk h10.wk (raw_represents x)).iffMpr main
    have hc : Δ ⊢[PRAAx] bounded (qsub c p) (num 233) (num 128) :=
      distance_symmetric p c (num 233) (num 128) h128.wk hd.wk
    have combine := bounded_sum (qsub c p) (qsub p r) (num 233) (num 128) one (num 10)
      h128.wk h10.wk hc hx
    have e : Δ ⊢[PRAAx] GaussianRationalHorner.qadd (qsub c p) (qsub p r) ≐ z :=
      GaussianReconstructionRoots.difference_chain c p r
    have small : Δ ⊢[PRAAx] bounded z (num 2458) (num 1280) :=
      bound_congr e (by ipra_ring) (by ipra_ring) combine
    have bound := bounded_to_cleared z (rawGaussian z) E (num 2458) (num 1280)
      hE.wk h1280.wk (raw_represents z) small
    have big : Δ ⊢[PRAAx] le ((num 2460*num 2460)*(E*E)) ((num 1280*num 1280)*M) :=
      le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 400) out.wk)
    have hsep : Δ ⊢[PRAAx] lt (num 2458*num 2458) (num 2460*num 2460) :=
      le_of_eq_add (d := num 9835) (by ipra_ring)
    exact le_lt_absurd _ (le_trans big bound)
      (Order.mul_lt_mul_right (positive_product _ _ hE.wk hE.wk) hsep)
  exact lower_from_representation _ _ _ _ _ hD h10 (raw_represents x) safe


/-- The original horizontal rows use this same center clearance. -/
theorem omitted_pole_lower (J R a p r : PTm n) (top : Bool)
    (hd : Γ ⊢[PRAAx] bounded (qsub p (center J top)) (num 233) (num 128))
    (hm : Γ ⊢[PRAAx] diskBit J R a r top ≐ zero) :
    Γ ⊢[PRAAx] lower (qsub p r) one (num 10) :=
  pole_lower_of_center (center J top) p r hd (omitted_root_center_lower J R a r top hm)

open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedSelectedMeshSchedule (reportHeightDivisions)
open RetainedHorizontalCostSample (subst_reportHeightDivisions)
open RetainedHorizontalMarkSearch (findMark subst_findMark)
open RetainedSelectedSignedRectangleClock (selected_height_interval)
open RetainedHorizontalMarkedResidual (height_mesh_positive)
open RetainedHorizontalContourFold (queryRows query_lookup subst_queryRows)
open RetainedHorizontalContourGeometry (rowCount row_index_bounds subst_rowCount)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length)

private theorem marked_height_interval (J R N b A : PTm n)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R)) :
    let M := reportHeightDivisions R
    let S := A*meshDenominator N M
    let U := A*heightNumerator J N M b
    Γ ⊢[PRAAx] le (S*J) U ⋏ le U (S*succ J) := by
  let M := reportHeightDivisions R
  let u := selected_height_interval J N M b hb
  exact .andI
    (le_congr (mul_assoc A (meshDenominator N M) J).eqSymm (.eqRefl _)
      (mul_le_mul_left A u.andE₁))
    (le_congr (.eqRefl _) (mul_assoc A (meshDenominator N M) (succ J)).eqSymm
      (mul_le_mul_left A u.andE₂))

/-- The clearance bound applies to each exact cell of the original
common refinement of the two marked horizontal segments. -/
theorem marked_row_center_bound (q J R N a atop abot A j : PTm n) (top : Bool)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le (findMark q J R atop abot) (reportHeightDivisions R))
    (hL : let M := reportHeightDivisions R
      Γ ⊢[PRAAx] le (A*leftNumerator N M a) (two*(A*meshDenominator N M)))
    (hj : let M := reportHeightDivisions R
      Γ ⊢[PRAAx] lt j (rowCount (A*meshDenominator N M) (A*leftNumerator N M a))) :
    let b := findMark q J R atop abot
    let M := reportHeightDivisions R
    let S := A*meshDenominator N M
    let L := A*leftNumerator N M a
    let U := A*heightNumerator J N M b
    let V := queryRows J S L (if top then U else zero) (if top then zero else U)
    Γ ⊢[PRAAx] bounded (qsub (entry V j) (center J top)) (num 233) (num 128) := by
  let b := findMark q J R atop abot
  let M := reportHeightDivisions R
  let S := A*meshDenominator N M
  let L := A*leftNumerator N M a
  let U := A*heightNumerator J N M b
  let tpos := if top then U else zero
  let tneg := if top then zero else U
  have hS : Γ ⊢[PRAAx] le one S := positive_product _ _ hA (positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 7)) hN) (height_mesh_positive R))
  have hx : Γ ⊢[PRAAx] le S (num 4*L) :=
    le_of_eq_add (d := A*num 4*a*M) (by unfold S L meshDenominator leftNumerator; ipra_ring)
  have h := (row_index_bounds S L j hL hj)
  have hor := le_trans hx (mul_le_mul_left (num 4) h.andE₁)
  have ver := marked_height_interval J R N b A hb
  have read := query_lookup J S L tpos tneg j hj
  exact bound_congr (GaussianRationalSyntheticDivision.qsub_congr read (.eqRefl _)).eqSymm
    (.eqRefl _) (.eqRefl _)
    (horizontal_center_distance J (L+j) S U top hS hor (le_of_lt h.andE₂) ver.andE₁ ver.andE₂)

open RetainedHorizontalDiskOutsidePolynomial (omittedPhysicalPoleSum omitted_physical_pole_at)
open GaussianRationalNaturalScale (natScale_congr natScale_zero natScale_one_canonical)
open GaussianRationalReciprocal (reciprocal reciprocal_canonical)
open GaussianUniformFiniteSumBound (uniform_sum_bound)

/-- A degree-only exterior bound at the exact query. The complement mask
stays inside the Gaussian sum and pays at most ten per omitted occurrence. -/
theorem omitted_physical_row_degree_cap (J R a p : PTm n) (top : Bool)
    (hd : Γ ⊢[PRAAx] bounded (qsub p (center J top)) (num 233) (num 128)) :
    Γ ⊢[PRAAx] bounded (omittedPhysicalPoleSum J R a p top) (length R*num 10) one := by
  unfold omittedPhysicalPoleSum GaussianRationalBlockSums.maskedPrefix
  refine uniform_sum_bound _ _ _ _ _ (le_refl one) (.allI (.impI ?_))
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh (length R)) :: Γ.map Fm.shift
  let r := entry (sh R) i
  let u := diskBit (sh J) (sh R) (sh a) r top
  let z := qsub (sh p) r
  have hDist : Δ ⊢[PRAAx] bounded (qsub (sh p) (center (sh J) top)) (num 233) (num 128) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,GaussianRationalMetric.subst_bounded,GaussianRationalMetric.subst_qsub,
      RetainedHorizontalCostDiskMask.subst_center,PTm.subst_num] using hd.shift.wk
  have read := omitted_physical_pole_at (Γ := Δ) (sh J) (sh R) (sh a) (sh p) i top
  have cap : Δ ⊢[PRAAx] bounded (GaussianRationalNaturalScale.natScale (monus one u) (reciprocal z))
      (num 10) one := by
    refine .orE (disk_bit_cases (sh J) (sh R) (sh a) r top) ?_ ?_
    · have notIn : (u ≐ zero) :: Δ ⊢[PRAAx] u ≐ zero := Prf.hyp0
      have inv := GaussianRationalLowerBounds.inverse_bound z one (num 10) (le_refl one)
        (Common.one_le_succ (num 9)) (omitted_pole_lower (sh J) (sh R) (sh a) (sh p) r top hDist.wk notIn)
      exact bound_congr (((natScale_congr (monus_eq_of_right_zero notIn) (.eqRefl _)).eqTrans
        (natScale_one_canonical (reciprocal z) (reciprocal_canonical z))).eqSymm)
        (.eqRefl _) (.eqRefl _) inv
    · have inDisk : (u ≐ one) :: Δ ⊢[PRAAx] u ≐ one := Prf.hyp0
      exact bound_congr (((natScale_congr (monus_eq_zero_of_eq inDisk) (.eqRefl _)).eqTrans
        (natScale_zero _)).eqSymm) (.eqRefl _) (.eqRefl _)
        (GaussianMonicResidualRadius.zero_bounded (num 10) one (le_refl one))
  simpa only [Δ,u,z,r,i,sh,Syn.shift,subst_pairT,RetainedHorizontalCostFold.subst_diskData,
    RetainedHorizontalDiskOutsidePolynomial.subst_chartPoleData,PTm.subst_num,PTm.subst_succ,PTm.subst_zero] using
    bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) cap


open RetainedHorizontalExteriorFold (physicalRowCaps exterior_fold_of_row_caps)
open RetainedHorizontalReturnedCost (exteriorFold horizontal_weight_bounds)
open RetainedHorizontalContourFold (weightRows)
open RetainedHorizontalContourGeometry (top_span bottom_span)
open GaussianCoefficientNameBounds (bounded_radius_mono)

ipra_subst meshDenominator [PTm.subst_num]
ipra_subst leftNumerator [two,PTm.subst_succ,PTm.subst_zero]
ipra_subst heightNumerator [PTm.subst_num]

private theorem subst_split_coordinate {m : ℕ} (σ : Fin n → PTm m) (T U : PTm n) (top : Bool) :
    Syn.subst σ (if top then T else U) = (if top then Syn.subst σ T else Syn.subst σ U) := by
  cases top <;> rfl

/-- The exterior part of the actual marked horizontal fold is bounded by
sixty times the root count and the cubic kernel numerator, divided by
the original h·J² denominator. This bound is independent of the mesh
refinement and the stage used to evaluate the horizontal kernel. -/
theorem marked_horizontal_exterior_degree_bound (p y h q J R N a m atop abot A : PTm n) (top : Bool)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hJ : Γ ⊢[PRAAx] le one J)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le (findMark q J R atop abot) (reportHeightDivisions R))
    (hL : let M := reportHeightDivisions R
      Γ ⊢[PRAAx] le (A*leftNumerator N M a) (two*(A*meshDenominator N M))) :
    let b := findMark q J R atop abot
    let M := reportHeightDivisions R
    let S := A*meshDenominator N M
    let L := A*leftNumerator N M a
    let U := A*heightNumerator J N M b
    let tpos := if top then U else zero
    let tneg := if top then zero else U
    let V := queryRows J S L tpos tneg
    let W := weightRows p y h S L tpos tneg
    Γ ⊢[PRAAx] bounded (exteriorFold J R m V W (rowCount S L) top)
      (num 60*length R*(pw (y+h) (num 3)+pw y (num 3))) (h*(J*J)) := by
  let b := findMark q J R atop abot
  let M := reportHeightDivisions R
  let S := A*meshDenominator N M
  let L := A*leftNumerator N M a
  let U := A*heightNumerator J N M b
  let tpos := if top then U else zero
  let tneg := if top then zero else U
  let V := queryRows J S L tpos tneg
  let W := weightRows p y h S L tpos tneg
  let T := rowCount S L
  let K := num 3*(pw (y+h) (num 3)+pw y (num 3))
  let D := h*(J*J)
  let E := length R*num 10
  have hS : Γ ⊢[PRAAx] le one S := positive_product _ _ hA (positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 7)) hN) (height_mesh_positive R))
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hh (positive_product _ _ hJ hJ)
  have hSD := positive_product _ _ hS hD
  have height : Γ ⊢[PRAAx] le (S*J) (ad tpos tneg) := by
    have h := (marked_height_interval J R N b A hb).andE₁
    cases top
    · exact le_congr (.eqRefl _) (bottom_span U).eqSymm h
    · exact le_congr (.eqRefl _) (top_span U).eqSymm h
  have weights := horizontal_weight_bounds p y h S J L tpos tneg hy hh hS hJ height
  have cap : Γ ⊢[PRAAx] physicalRowCaps J R m V T E one top := by
    refine .allI (.impI ?_)
    let sh (u : PTm n) := Syn.shift u
    let j : PTm (n+1) := var 0
    let Δ := lt j (sh T) :: Γ.map Fm.shift
    have b' : Δ ⊢[PRAAx] le (findMark (sh q) (sh J) (sh R) (sh atop) (sh abot))
        (reportHeightDivisions (sh R)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_findMark,subst_reportHeightDivisions] using hb.shift.wk
    have l' : Δ ⊢[PRAAx] le ((sh A)*leftNumerator (sh N) (reportHeightDivisions (sh R)) (sh a))
        (two*((sh A)*meshDenominator (sh N) (reportHeightDivisions (sh R)))) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,
        subst_leftNumerator,subst_meshDenominator,subst_reportHeightDivisions] using hL.shift.wk
    have j' : Δ ⊢[PRAAx] lt j (rowCount ((sh A)*meshDenominator (sh N) (reportHeightDivisions (sh R)))
          ((sh A)*leftNumerator (sh N) (reportHeightDivisions (sh R)) (sh a))) := by
      have k : Δ ⊢[PRAAx] lt j (sh T) := Prf.hyp0
      simpa only [T,S,L,M,sh,Syn.shift,PTm.subst_mul,subst_rowCount,subst_leftNumerator,
        subst_meshDenominator,subst_reportHeightDivisions] using k
    have centerCap := marked_row_center_bound (sh q) (sh J) (sh R) (sh N) (sh a) (sh atop) (sh abot) (sh A) j top
      (Order.shift_one_le hA).wk (Order.shift_one_le hN).wk b' l' j'
    have near : Δ ⊢[PRAAx] bounded (qsub (entry (sh V) j) (center (sh J) top)) (num 233) (num 128) := by
      simpa only [Δ,V,tpos,tneg,S,L,U,M,b,sh,Syn.shift,subst_queryRows,subst_split_coordinate,
        PTm.subst_mul,PTm.subst_zero,subst_meshDenominator,subst_leftNumerator,subst_heightNumerator,
        subst_reportHeightDivisions,subst_findMark] using centerCap
    simpa only [Δ,E,sh,Syn.shift,PTm.subst_mul,PTm.subst_num,subst_length,PTm.subst_succ,PTm.subst_zero] using
      omitted_physical_row_degree_cap (sh J) (sh R) (sh m) (entry (sh V) j) top near
  have ext := exterior_fold_of_row_caps J R m V W T K (S*D) E one top hSD (le_refl one) weights cap
  have narrow : Γ ⊢[PRAAx] le T (two*S) := GaussianRationalMonicReconstruction.monus_le_left _ _
  have pay : Γ ⊢[PRAAx] le ((T*(K*E))*D)
      ((num 60*length R*(pw (y+h) (num 3)+pw y (num 3)))*((S*D)*one)) :=
    le_congr (by ipra_ring) (by unfold K E; ipra_ring) (mul_le_mul_right (K*E*D) narrow)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hSD (le_refl one)) hD pay ext

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalExteriorClearance
