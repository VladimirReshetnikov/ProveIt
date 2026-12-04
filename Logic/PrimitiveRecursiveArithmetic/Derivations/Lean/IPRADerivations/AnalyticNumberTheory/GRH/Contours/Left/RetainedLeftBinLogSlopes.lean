import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedCenteredRadiusMark
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinMask
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskLogTable

/-! The original bin selector already computes a translated occurrence
table. Its affine logarithm slopes read the original mask and poles. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinLogSlopes

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit subst_ltBit)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (qsub bounded)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianRationalConjugation (point)
open RetainedHorizontalCostDiskMask (center radiusNumerator radiusDenominator clearedRadiusSquare clearedDistanceSquare)
open RetainedRadiusMark (radius_mark_partition_at)
open RetainedCenteredRadiusMark
  (translatedRoots subst_translatedRoots translated_length translated_difference translated_squares radiusMarkAt)
open RetainedLeftBinMask (diskBit)
open RetainedHorizontalSelectedDiskSlopes (displacement slope insideSlope outsideSlope outside_inverse)
open RetainedHorizontalSelectedDiskLogTable
  (slopes slope_at commonDenominator common_denominator_two slopes_bounded subst_slopes subst_commonDenominator)
open CountedDiskMercatorSum (slopesBounded subst_slopesBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def displacementAt (c R a r : PTm n) : PTm n :=
  qmul (radiusPoint (radiusDenominator R) (radiusNumerator R a)) (qsub c r)

def slopesAt (c R : PTm n) : PTm n := slopes zero (translatedRoots c R) true

def commonDenominatorAt (c R : PTm n) : PTm n := commonDenominator zero (translatedRoots c R) true

ipra_subst displacementAt [RetainedHorizontalCostDiskMask.subst_radiusNumerator,
  RetainedHorizontalCostDiskMask.subst_radiusDenominator, GaussianDominantPairAlgebra.subst_radiusPoint]
ipra_subst slopesAt [subst_translatedRoots,subst_slopes]
ipra_subst commonDenominatorAt [subst_translatedRoots,subst_commonDenominator]

theorem common_denominator_at_two (c R : PTm n) : Γ ⊢[PRAAx] le two (commonDenominatorAt c R) :=
  common_denominator_two zero (translatedRoots c R) true

theorem slopes_at_bounded (c R : PTm n) :
    Γ ⊢[PRAAx] slopesBounded (slopesAt c R) (length R) (commonDenominatorAt c R) := by
  let d := commonDenominatorAt c R
  let S := slopesAt c R
  let r := length (translatedRoots c R)
  let F : Fm PTm 3 := slopesBounded (var 0) (var 1) (var 2)
  have e : Γ ⊢[PRAAx] F.subst ![S,length R,d] := by
    refine Prf.eqSubst F ![S,r,d] ![S,length R,d] ?_ ?_
    · intro j
      fin_cases j
      · exact .eqRefl S
      · exact translated_length c R
      · exact .eqRefl d
    · simpa only [F,S,r,d,slopesAt,commonDenominatorAt,subst_slopesBounded,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
        using (slopes_bounded (Γ := Γ) zero (translatedRoots c R) true : Γ ⊢[PRAAx] slopesBounded S r d)
  simpa only [F,S,r,d,slopesAt,commonDenominatorAt,subst_slopesBounded,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using e

private theorem translated_scale (c R a : PTm n) :
    Γ ⊢[PRAAx] radiusPoint (radiusDenominator (translatedRoots c R)) (radiusNumerator (translatedRoots c R) a) ≐
      radiusPoint (radiusDenominator R) (radiusNumerator R a) := by
  have len := translated_length (Γ := Γ) c R
  exact radius_congr (congrMul (.eqRefl _) (congrAdd len (.eqRefl _)))
    (congrAdd (congrAdd (congrMul (.eqRefl _) (congrAdd len (.eqRefl _))) (.eqRefl a)) (.eqRefl _))

theorem displacement_read (c R a i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    Γ ⊢[PRAAx] displacement zero (translatedRoots c R) a (entry (translatedRoots c R) i) true ≐
      displacementAt c R a (entry R i) :=
  qmul_congr (translated_scale c R a) (translated_difference c R i hi)

private theorem bit_read (c R a i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    Γ ⊢[PRAAx] RetainedHorizontalCostDiskMask.diskBit zero (translatedRoots c R) a (entry (translatedRoots c R) i) true ≐
      diskBit R c a (entry R i) := by
  have p := translated_squares c R a i hi
  unfold RetainedHorizontalCostDiskMask.diskBit diskBit
  ipra_congr (ltBit (var 0) (var 1) : PTm 2) with [p.andE₁,p.andE₂] using [subst_ltBit,RetainedCenteredRadiusMark.distanceSquareAt,RetainedCenteredRadiusMark.radiusSquareAt]

/-- On the actual mask, inside occurrences contribute the conjugate of
the normalized displacement, and outside occurrences its exact inverse. -/
theorem slope_branches_at (c R i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    let a := radiusMarkAt c R
    let r := entry R i
    let v := displacementAt c R a r
    let s := entry (slopesAt c R) i
    Γ ⊢[PRAAx] (diskBit R c a r ≐ one ⋏ s ≐ point v) ⋎
      (diskBit R c a r ≐ zero ⋏ qmul v s ≐ qone) := by
  let T := translatedRoots c R
  let t := entry T i
  let r := entry R i
  let a := radiusMarkAt c R
  let B := RetainedHorizontalCostDiskMask.diskBit zero T a t true
  let v := displacement zero T a t true
  let s := slope zero T a t true
  have ht : Γ ⊢[PRAAx] lt i (length T) := lt_congr (.eqRefl _) (translated_length c R).eqSymm hi
  have p : Γ ⊢[PRAAx] entry (slopesAt c R) i ≐ s := slope_at zero T i true ht
  have bit := bit_read c R a i hi
  have coordinate := displacement_read c R a i hi
  refine .orE (radius_mark_partition_at zero T i true ht) ?_ ?_
  · let E := B ≐ one ⋏ lt (clearedDistanceSquare zero T t true) (clearedRadiusSquare zero T a t true)
    have h : E :: Γ ⊢[PRAAx] E := Prf.hyp0
    have choose : E :: Γ ⊢[PRAAx] s ≐ point v :=
      RationalArithmetic.select_one B (outsideSlope zero T a t true) (insideSlope zero T a t true) h.andE₁
    have read : E :: Γ ⊢[PRAAx] point v ≐ point (displacementAt c R a r) := by
      ipra_congr (point (var 0) : PTm 1) with [coordinate.wk]
    exact .orI₁ (.andI (bit.wk.eqSymm.eqTrans h.andE₁) (p.wk.eqTrans (choose.eqTrans read)))
  · let E := B ≐ zero ⋏ lt (clearedRadiusSquare zero T a t true) (clearedDistanceSquare zero T t true)
    have h : E :: Γ ⊢[PRAAx] E := Prf.hyp0
    have choose : E :: Γ ⊢[PRAAx] s ≐ outsideSlope zero T a t true :=
      RationalArithmetic.select_zero B (outsideSlope zero T a t true) (insideSlope zero T a t true) h.andE₁
    have read := qmul_congr coordinate.wk.eqSymm (p.wk.eqTrans choose)
    exact .orI₂ (.andI (bit.wk.eqSymm.eqTrans h.andE₁)
      (read.eqTrans (outside_inverse zero T a t true h.andE₂)))

theorem outside_slope_inverse_at (c R i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R))
    (hm : Γ ⊢[PRAAx] diskBit R c (radiusMarkAt c R) (entry R i) ≐ zero) :
    Γ ⊢[PRAAx] qmul (displacementAt c R (radiusMarkAt c R) (entry R i)) (entry (slopesAt c R) i) ≐ qone := by
  let bit := diskBit R c (radiusMarkAt c R) (entry R i)
  let E := bit ≐ one ⋏ entry (slopesAt c R) i ≐ point (displacementAt c R (radiusMarkAt c R) (entry R i))
  let F := bit ≐ zero ⋏ qmul (displacementAt c R (radiusMarkAt c R) (entry R i)) (entry (slopesAt c R) i) ≐ qone
  exact .orE (slope_branches_at c R i hi)
    (LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ ((Prf.hyp0 : E :: Γ ⊢[PRAAx] E).andE₁.eqSymm.eqTrans hm.wk))
    ((Prf.hyp0 : F :: Γ ⊢[PRAAx] F).andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinLogSlopes
