import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalSplitCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalWideChart

/-! # The principal returned polynomial at the original horizontal centers -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalPrincipalCenter

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code scale eval_re_code eval_im_code)
open CountedDiskPrincipalSplitChart (reportSplitStage splitBuffer source_value)
open CountedDiskPrincipalSplitCenter (report_split_success)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner
  (evaluate canonical_unique ofGaussian_canonical ofGaussian_represents represents_congr positive_product)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded squaredTolerance squared_tolerance_represents comparison_of_cleared)
open GaussianRationalSyntheticDivision (rescale_to)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRootAlgebra (equal_of_values re_scale im_scale)
open GeneratedVertexNormSamples (principalValue)
open PrincipalRawRightStripReport (original_precision scorer_uniform_lower_sharp)
open PrincipalRightGridFormula (denominatorT denominator_positive firstT)
open PrincipalTaylorActiveAgreement (sample scorer_vertex sampling_denominator)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedHorizontalContourGeometry (centered top_centered bottom_centered)
open RetainedHorizontalCostDiskMask (center)
open RetainedHorizontalWideChart (binCenter bin_center_radius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def halfDenominator (q L H D : PTm n) : PTm n :=
  (num 8*D*(num 262144*q*pw (H+num 14) two))*(num 8*L)

private theorem denominator_twice_half (q L H D : PTm n) :
    Γ ⊢[PRAAx] denominatorT q L H D ≐ two*halfDenominator q L H D := by
  let W := num 8*D*(num 262144*q*pw (H+num 14) two)
  change Γ ⊢[PRAAx] W*(num 16*L) ≐ two*(W*(num 8*L))
  ipra_ring


private theorem center_scaled (J j S B : PTm n) (top : Bool) (hS : Γ ⊢[PRAAx] le one S)
    (h : Γ ⊢[PRAAx] S ≐ two*B) :
    let Y := B*(two*j+one)
    Γ ⊢[PRAAx] binCenter J j top ≐
      centered J (two*S) S (if top then Y else zero) (if top then zero else Y) := by
  intro Y
  let A := anchor J
  let V := two*j+one
  let c := centered J (two*S) S (if top then Y else zero) (if top then zero else Y)
  let X := code (⟨num 4,two*A⟩ : ZT n)
    (⟨if top then V else zero, if top then zero else V⟩ : ZT n)
  let Z := code (⟨two*S,S*A⟩ : ZT n)
    (⟨if top then Y else zero, if top then zero else Y⟩ : ZT n)
  have rescaled := rescale_to (Γ := Γ) (binCenter J j top) X two B S
    (ofGaussian_represents X two Common.one_le_two) h.eqSymm
  have sameCoordinates : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (scale B X) Z := by
    have e := natEq h
    apply equal_of_values
    · dsimp only [X,Z,A]
      rw [re_scale,eval_re_code,eval_re_code]
      simp only [ZT.toZ]
      ipra_simps
      rw [e]
      ring
    · cases top <;> dsimp only [X,Z,V,Y] <;> rw [im_scale,eval_im_code,eval_im_code] <;>
        simp only [ZT.toZ,Bool.false_eq_true,if_false,if_true] <;> ipra_simps <;> ring
  exact canonical_unique (binCenter J j top) c Z S (ofGaussian_canonical X two Common.one_le_two)
    (ofGaussian_canonical Z S hS) hS
    (represents_congr (.eqRefl _) sameCoordinates (.eqRefl _) rescaled) (ofGaussian_represents Z S hS)

private def centerRow (J j S B : PTm n) (top : Bool) : PTm n :=
  let U := B*(two*j+one)
  let H := J+num 8
  if top then S*H+U else monus (S*H) U

private theorem center_row_geometry (J j S B : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J) (hS : Γ ⊢[PRAAx] le one S)
    (h : Γ ⊢[PRAAx] S ≐ two*B) :
    let H := J+num 8
    let row := centerRow J j S B top
    Γ ⊢[PRAAx] le row (two*H*S) ⋏ (binCenter J j top ≐ centeredVertex J S H (two*S) row) := by
  intro H row
  let U := B*(two*j+one)
  have upper : Γ ⊢[PRAAx] le U (S*H) :=
    le_trans (mul_le_mul_left B (add_le_add_right one (mul_le_mul_left two hj)))
      (le_of_eq_add (d := num 15*B)
        ((congrMul h (.eqRefl H)).eqTrans (by dsimp only [H]; ipra_ring)))
  have eq := center_scaled J j S B top hS h
  have htop : Γ ⊢[PRAAx] le (S*H+U) (two*H*S) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left (S*H) upper)
  have hbot : Γ ⊢[PRAAx] le (monus (S*H) U) (two*H*S) :=
    le_trans (Common.monus_le_self _ _) (le_trans (le_add_right (S*H) (S*H))
      (le_congr (.eqRefl _) (by ipra_ring) (le_refl (S*H+S*H))))
  cases top
  · exact .andI hbot (eq.eqTrans (bottom_centered J (two*S) S H U hS upper))
  · exact .andI htop (eq.eqTrans (top_centered J (two*S) S H U hS))

private theorem center_in_split_disk (J j : PTm n) (top : Bool) (hj : Γ ⊢[PRAAx] le j J) :
    Γ ⊢[PRAAx] bounded (binCenter J j top) (succ (anchor J)) one := by
  let A := anchor J
  let X := monus A two
  have h128 : Γ ⊢[PRAAx] le one (num 128) := Common.one_le_succ (num 127)
  have one' : Γ ⊢[PRAAx] le (num 2) (num 128) := le_of_eq_add (d := num 126) (by ipra_ring)
  have sum := add_le_add₂ (mul_le_mul_left (num 128) (Common.monus_le_self A two)) one'
  have cross : Γ ⊢[PRAAx] le ((num 128*X+num 2)*one) (succ A*num 128) :=
    le_congr (Common.mul_one_right _).eqSymm (by ipra_ring) sum
  exact bounded_radius_mono _ _ _ _ _ h128 (le_refl one) cross (bin_center_radius J j top hj)

theorem transfer_margin (r f D : PTm n)
    (hD : Γ ⊢[PRAAx] le (num 12) D)
    (hraw : Γ ⊢[PRAAx] lower r (num 11) (num 64))
    (hclose : Γ ⊢[PRAAx] distanceBounded r f (num 7+two) (num 16*D)) :
    Γ ⊢[PRAAx] lower f one (num 8) := by
  have h16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have hT := positive_product (num 16) D h16 (le_trans (Common.one_le_succ (num 11)) hD)
  have cross : Γ ⊢[PRAAx] le ((num 7+two)*num 64) (num 3*(num 16*D)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 48) hD)
  have paid := distance_radius_mono r f _ _ (num 3) (num 64) hT h64 cross hclose
  have floor := lower_after_error r f (num 8) (num 3) (num 64) (Common.one_le_succ two) h64
    (lower_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) hraw) paid
  have order : Γ ⊢[PRAAx] RationalArgmin.rationalLE
      (squaredTolerance one (num 8)) (squaredTolerance (num 8) (num 64)) :=
    comparison_of_cleared _ _ _ _ _ _ (positive_product _ _ h8 h8) (positive_product _ _ h64 h64)
      (squared_tolerance_represents one (num 8) h8)
      (squared_tolerance_represents (num 8) (num 64) h64)
      (le_of_eq_add (d := zero) (by ipra_ring))
  exact RationalArgmin.transitive order floor

/-- The original principal returned polynomial has a one-eighth
margin at every signed bin center of the prescribed report. -/
theorem bin_split_center_lower (q J j L : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    Γ ⊢[PRAAx] lower (evaluate (splitBuffer q J (reportSplitStage q J L)) (binCenter J j top)) one (num 8) := by
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  let B := halfDenominator q L H D
  let i := two*S
  let row := centerRow J j S B top
  let z := centeredVertex J S H i row
  let t := reportSplitStage q J L
  let k := prescribedStage q J L
  let stored := principalValue q J k z
  have D12 := (original_precision q J L hq).andE₂
  have Dpos : Γ ⊢[PRAAx] le one D := unit_positive _
  have Lpos := le_trans (Common.one_le_succ (num 7)) hL
  have Spos := denominator_positive q L H D hq Lpos Dpos
  have g := center_row_geometry J j S B top hj Spos (denominator_twice_half q L H D)
  have hmesh : Γ ⊢[PRAAx] le (num 8*L+one) (num 16*L) := by
    ipra_le 8*sl Lpos + 7*sl (zero_le one)
  have first : Γ ⊢[PRAAx] le (firstT q L H D) S := mul_le_mul_left _ hmesh
  have left : Γ ⊢[PRAAx] le (firstT q L H D) i :=
    le_congr (.eqRefl _) (by unfold i; ipra_ring) (le_trans first (le_add_left S S))
  have right : Γ ⊢[PRAAx] le i (num 4*S) := le_of_eq_add (d := two*S) (by unfold i; ipra_ring)
  have source := scorer_vertex q J L i row hq hL left right g.andE₁
  have margin := scorer_uniform_lower_sharp q J L i row hq hL (le_refl i)
  have hz := bound_congr g.andE₂ (.eqRefl _) (.eqRefl _) (center_in_split_disk J j top hj)
  have native := PrincipalTaylorSplitValueError.scheduled_error q J t z (report_split_success q J L hq hL) hz
  have native' := distance_congr (source_value q J L z) (.eqRefl _) (.eqRefl _) (.eqRefl _) native
  have stage : Γ ⊢[PRAAx] succ t ≐ k :=
    (Common.pos_of_one_le (le_trans (Common.one_le_succ (num 6)) (original_precision q J L hq).andE₁)).eqSymm
  have unitEq : Γ ⊢[PRAAx] unit (succ t) ≐ num 8*D :=
    (congrAp2 powF stage (.eqRefl two)).eqTrans (sampling_denominator q J L)
  have h16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
  have hT := positive_product (num 16) D h16 Dpos
  have split : Γ ⊢[PRAAx] distanceBounded stored (evaluate (splitBuffer q J t) z) two (num 16*D) :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive _) hT
      (le_congr (by ipra_ring) (congrMul (.eqRefl two) unitEq.eqSymm) (le_refl (two*(num 8*D)))) native'
  have combined := distance_triangle_same _ _ _ (num 7) two (num 16*D) hT source split
  exact lower_congr (evaluate_congr (.eqRefl _) g.andE₂.eqSymm) (.eqRefl _) (.eqRefl _)
    (transfer_margin _ _ D D12 margin combined)

/-- The original principal returned polynomial has the required
one-eighth margin at each exact signed disk center. -/
theorem split_center_lower (q J L : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    Γ ⊢[PRAAx] lower (evaluate (splitBuffer q J (reportSplitStage q J L)) (center J top)) one (num 8) :=
  bin_split_center_lower q J J L top (le_refl J) hq hL

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalPrincipalCenter
