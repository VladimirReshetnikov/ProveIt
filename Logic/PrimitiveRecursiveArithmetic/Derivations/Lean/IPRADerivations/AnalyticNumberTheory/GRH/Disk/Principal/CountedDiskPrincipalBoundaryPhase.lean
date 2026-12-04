import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalBoundaryCoordinates

/-! On the literal unit-circle observations the phase's defining
imaginary coordinate has a height bound independent of the Taylor anchor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalBoundaryPhase

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re im code normSq normSq_eval eval_re_code eval_im_code add scale)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator imaginaryPositive imaginaryNegative chart_readback coordinate_bound)
open CountedDiskPrincipalBoundaryGeometry (chart_query_radius pole_multiplier_sharp)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianDominantPairAlgebra (radiusNumerator radiusPoint radius_represents)
open GaussianRationalHorner (ofGaussian_represents qadd qadd_represents represents_congr represents_rescale)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (bounded bounded_iff bounded_of_cleared)
open GaussianRationalReciprocal (bound_congr bounded_negative)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open PrincipalRawWeightDefect (chart_coordinate)
open GaussianRootAlgebra (re_add im_add im_scale equal_refl)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterNamedRationalPower (weightCoordinate)
open RawCharacterWeightedPhaseAgreement (coordinate ordinate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem imaginary_norm_le (a tpos tneg : PTm n) :
    let V := radiusNumerator a
    let W := ComplexPhase.numerator tpos tneg
    Γ ⊢[PRAAx] le (normSq W) (normSq (add V W)) := by
  intro V W
  let T := add V W
  have e : Γ ⊢[PRAAx] normSq T ≐ a*a+normSq W := by
    apply deriveNat
    ipra_simps
    rw [normSq_eval (Γ := Γ) T, normSq_eval (Γ := Γ) W]
    simp only [T, re_add, im_add]
    dsimp only [V, W, radiusNumerator, ComplexPhase.numerator]
    rw [eval_re_code, eval_re_code, eval_im_code, eval_im_code]
    simp only [ZT.toZ, ZT.ofNat]
    ipra_simps
    ring
  exact le_congr (.eqRefl _) e.eqSymm (le_add_left _ _)

theorem phase_bound_from_coordinate (a E tpos tneg M : PTm n)
    (hE : Γ ⊢[PRAAx] le one E)
    (hc : Γ ⊢[PRAAx] bounded (coordinate a E tpos tneg E) M one) :
    Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg E) M one := by
  let V := radiusNumerator a
  let W := ComplexPhase.numerator tpos tneg
  let T := add V W
  have hW := ofGaussian_represents (Γ := Γ) W E hE
  have hC := qadd_represents (weightCoordinate a E) (ordinate tpos tneg E) V W E
    hE (radius_represents a E hE) hW
  have h := (bounded_iff _ T E M one hE (le_refl one) hC).iffMp hc
  have small := le_trans (mul_le_mul_left (one*one) (imaginary_norm_le a tpos tneg)) h
  exact bounded_negative _ _ _ (le_refl one) (bounded_of_cleared _ _ _ _ _ hE (le_refl one) hW small)

theorem chart_phase_bound (J S H j w : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one) :
    let z := chartPoint (vertexCenter J S H j) w
    let E := rawDen z
    Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient (imaginaryPositive z) (imaginaryNegative z) E) (H+num 4) one := by
  intro z E
  exact phase_bound_from_coordinate (realNumerator (anchor J) z) E (imaginaryPositive z)
    (imaginaryNegative z) (H+num 4) (chart_readback J S H j w hS hH hj hw).andE₁
    (coordinate_bound J S H j w hS hH hj hw)

/-- A real translation leaves the negative imaginary phase coordinate
bounded by the norm of the translated rational. -/
theorem phase_bound_after_real_shift (X z R : PTm n)
    (h : Γ ⊢[PRAAx] bounded (qadd (radiusPoint X one) z) R one) :
    Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient (imaginaryPositive z) (imaginaryNegative z) (rawDen z)) R one := by
  let E := rawDen z
  let Z := rawGaussian z
  let V := scale E (radiusNumerator X)
  let T := add V Z
  let W := ComplexPhase.numerator (imaginaryPositive z) (imaginaryNegative z)
  let Y := code (re T) (ZT.ofNat zero)
  let b := radiusPoint X one
  have hE := raw_den_positive (Γ := Γ) z
  have bRep := represents_rescale (Γ := Γ) b (radiusNumerator X) one E (radius_represents X one (le_refl one))
  have tRep := qadd_represents b z V Z E hE
    (represents_congr (.eqRefl _) (equal_refl _) (one_mul _) bRep) (raw_represents z)
  have sq : Γ ⊢[PRAAx] normSq T ≐ normSq W+normSq Y := by
    apply deriveNat
    ipra_simps
    rw [normSq_eval (Γ := Γ) T, normSq_eval (Γ := Γ) W, normSq_eval (Γ := Γ) Y]
    dsimp only [W,Y,ComplexPhase.numerator,imaginaryPositive,imaginaryNegative,Z]
    rw [eval_re_code,eval_im_code,eval_re_code,eval_im_code]
    have e : ZT.toZ Γ (im T) = ZT.toZ Γ (im (rawGaussian z)) := by
      simp only [T,V,Z,im_add,im_scale,radiusNumerator,eval_im_code,ZT.toZ_ofNat]
      ipra_simps
      ring
    rw [e]
    simp only [ZT.toZ,ZT.ofNat]
    ipra_simps
    ring
  have small : Γ ⊢[PRAAx] le (normSq W) (normSq T) :=
    le_congr (.eqRefl _) sq.eqSymm (le_add_right _ _)
  have ht := (bounded_iff (qadd b z) T E R one hE (le_refl one) tRep).iffMp h
  have hn := le_trans (mul_le_mul_left (one*one) small) ht
  exact bounded_negative _ _ _ (le_refl one)
    (bounded_of_cleared _ _ _ _ _ hE (le_refl one) (ofGaussian_represents W E hE) hn)

theorem chart_phase_sharp (J S H j w : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le (num 8) H)
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one) :
    let z := chartPoint (vertexCenter J S H j) w
    Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient (imaginaryPositive z) (imaginaryNegative z) (rawDen z)) (H+two) one :=
  phase_bound_after_real_shift (monus (anchor J) one) _ _ (pole_multiplier_sharp J S H j w hS hH hj hw)

theorem chart_coordinate_sharp (J S H j w : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le (num 8) H)
    (hHeight : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one) :
    let z := chartPoint (vertexCenter J S H j) w
    let E := rawDen z
    Γ ⊢[PRAAx] bounded (coordinate (realNumerator (anchor J) z) E (imaginaryPositive z) (imaginaryNegative z) E)
      (H+num 3) one := by
  intro z E
  have read := chart_readback J S H j w hS hHeight hj hw
  have eq := chart_coordinate (anchor J) (realNumerator (anchor J) z) E (imaginaryPositive z) (imaginaryNegative z) E z
    (QuarticTaylorBudgets.anchor_positive J) read.andE₂.andE₂.eqSymm
  exact bound_congr eq (by ipra_ring) (.eqRefl _)
    (bounded_sum_one (pole_multiplier_sharp J S H j w hS hH hj hw)
      GaussianRationalReciprocal.qone_bounded)

theorem chart_query_anchor (J S H j w : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hHeight : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] bounded (chartPoint (vertexCenter J S H j) w) (anchor J) one := by
  have h16 := Common.one_le_succ (Γ := Γ) (num 15)
  refine bounded_radius_mono _ _ _ _ _ h16 (le_refl one) ?_ (chart_query_radius J S H j w hS hHeight hj hw)
  exact le_congr (Common.mul_one_right _).eqSymm (mul_comm _ _) (Common.monus_le_self _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalBoundaryPhase
