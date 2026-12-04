import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskRetainedTaylorChart
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.GeneratedVertexNormSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.RightGridVertexTranslation

/-! The literal principal scorer polynomial on the normalized counted
disk at the same-ordinate center with real part two. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalTaylorChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ComplexLogarithmRemainder (add code normSq zeroCode eval_re_code eval_im_code)
open CountedDiskRetainedTaylorChart (circleRadius chartPoint degree)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalHorner (evaluate qadd qmul qzero ofGaussian represents qadd_represents represents_congr
  canonical_unique ofGaussian_represents ofGaussian_canonical qadd_canonical positive_product)
open GaussianRationalMetric (bounded bounded_of_cleared)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bounded_product)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right qzero_canonical)
open GaussianRationalTranslation (translated translated_length translation_evaluation evaluate_congr)
open GaussianRationalTravelScaling (inverse ratio inverse_radius)
open GaussianRootAlgebra (equal_of_values re_add im_add)
open GeneratedVertexNormSamples (principalValue)
open PrincipalTaylorScheduledTable (scheduledTable scheduled_length scheduled_table_at)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (termCountFor_positive)
open RationalNormalForm (normalize_well_formed)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def chartTable (q J k c : PTm n) : PTm n :=
  let N := degree q J k
  dilated (translated (scheduledTable q J k) N c) N circleRadius

theorem chart_length (q J k c : PTm n) :
    Γ ⊢[PRAAx] length (chartTable q J k c) ≐ succ (degree q J k) :=
  dilated_length _ _ _

theorem chart_value (q J k c w : PTm n) :
    Γ ⊢[PRAAx] evaluate (chartTable q J k c) w ≐ principalValue q J k (chartPoint c w) := by
  let C := scheduledTable q J k
  let N := degree q J k
  have hLen : Γ ⊢[PRAAx] length C ≐ succ N :=
    (scheduled_length q J k).eqTrans (Common.pos_of_one_le (termCountFor_positive q J k))
  exact (dilation_evaluation (translated C N c) N circleRadius w (translated_length C N c)).eqTrans
    ((translation_evaluation C N c (qmul circleRadius w) hLen).eqTrans
      (evaluate_congr (scheduled_table_at q J k).eqSymm (.eqRefl _)))

def vertexCenter (J S H j : PTm n) : PTm n := centeredVertex J S H (two*S) j

private def horizontalNumerator (S i : PTm n) : PTm n := code ⟨i,two*S⟩ (ZT.ofNat zero)

private def horizontalDisplacement (S i : PTm n) : PTm n := ofGaussian (horizontalNumerator S i) S

def vertexQuery (S i : PTm n) : PTm n := ratio (num 15) (num 8) (horizontalDisplacement S i)

/-- The original column at real part two is the exact origin of
its same-ordinate normalized chart. -/
theorem vertex_query_center (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] vertexQuery S (two*S) ≐ qzero := by
  let r := horizontalNumerator S (two*S)
  let d := horizontalDisplacement S (two*S)
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal r zeroCode := by
    apply equal_of_values
    · dsimp only [r,horizontalNumerator,zeroCode]
      rw [eval_re_code,eval_re_code,ZT.toZ_ofNat]
      simp only [ZT.toZ]
      ipra_simps
      ring
    · dsimp only [r,horizontalNumerator,zeroCode]
      rw [eval_im_code,eval_im_code]
  have hd : Γ ⊢[PRAAx] d ≐ qzero :=
    canonical_unique _ _ zeroCode S (ofGaussian_canonical r S hS) qzero_canonical hS
      (represents_congr (.eqRefl _) e (.eqRefl _) (ofGaussian_represents r S hS))
      (GaussianRationalHorner.zero_represents S)
  exact (qmul_congr (.eqRefl _) hd).eqTrans (qmul_zero_right _)

private theorem add_displacement (J S H i j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qadd (vertexCenter J S H j) (horizontalDisplacement S i) ≐ centeredVertex J S H i j := by
  let c := vertexCenter J S H j
  let d := horizontalDisplacement S i
  let V := vertexNumerator J S H (two*S) j
  let W := vertexNumerator J S H i j
  let X := horizontalNumerator S i
  have hsum : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (add V X) W := by
    apply equal_of_values
    · rw [re_add]
      dsimp only [V,W,X,vertexNumerator,horizontalNumerator]
      rw [eval_re_code,eval_re_code,eval_re_code]
      simp only [ZT.toZ]
      ring
    · rw [im_add]
      dsimp only [V,W,X,vertexNumerator,horizontalNumerator]
      rw [eval_im_code,eval_im_code,eval_im_code,ZT.toZ_ofNat]
      ipra_simps
      ring
  have hc := centered_vertex_represents (Γ := Γ) J S H (two*S) j hS
  have hd := ofGaussian_represents X S hS
  exact canonical_unique _ _ W S (qadd_canonical c d)
    (GaussianRationalHorner.canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS))
    hS (represents_congr (.eqRefl _) hsum (.eqRefl _) (qadd_represents _ _ _ _ _ hS hc hd))
    (centered_vertex_represents J S H i j hS)

/-- The affine chart returns the original centered query exactly,
including its literal imaginary coordinate. -/
theorem vertex_query_readback (J S H i j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] chartPoint (vertexCenter J S H j) (vertexQuery S i) ≐ centeredVertex J S H i j := by
  let d := horizontalDisplacement S i
  let b : PTm n := inverse (num 15) (num 8)
  let a : PTm n := circleRadius
  have hInv : Γ ⊢[PRAAx] qmul a b ≐ GaussianRationalReciprocal.qone :=
    (qmul_commutative a b).eqTrans (inverse_radius (num 15) (num 8)
      (Common.one_le_succ (num 14)) (Common.one_le_succ (num 7)))
  have back := GaussianRationalInvertibleNorm.qmul_roundtrip a b d hInv
    (ofGaussian_canonical (horizontalNumerator S i) S hS)
  exact (qadd_congr (.eqRefl _) back).eqTrans (add_displacement J S H i j hS)

private theorem horizontal_bound (S i : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (two*S)) :
    Γ ⊢[PRAAx] bounded (horizontalDisplacement S i) (num 3) two := by
  let X := horizontalNumerator S i
  let G := monus (two*S) i
  have balance := natEq (eq_add_of_le hr)
  have e : 𝔞 i - 2*𝔞 S = -𝔞 G := by
    dsimp only [G]
    ipra_simps
    linear_combination -balance
  have nrm : Γ ⊢[PRAAx] normSq X ≐ G*G := by
    apply deriveNat
    rw [ComplexLogarithmRemainder.normSq_eval (Γ := Γ) X]
    dsimp only [X,horizontalNumerator]
    rw [eval_re_code,eval_im_code,ZT.toZ_ofNat]
    simp only [ZT.toZ]
    ipra_simps
    calc
      _ = (𝔞 i - 2*𝔞 S)^2 := by ring
      _ = _ := by rw [e]; ring
  have gain : Γ ⊢[PRAAx] le (two*G) (num 3*S) := by
    ipra_le sl hl using
      try dsimp only [G]
      try ipra_simps
      linear_combination 2*balance
  have square := AnalyticNumberTheory.PhiLower.le_mul_mono gain gain
  exact bounded_of_cleared _ _ _ _ _ hS Common.one_le_two (ofGaussian_represents X S hS)
    (le_congr ((by ipra_ring : Γ ⊢[PRAAx] (two*G)*(two*G) ≐ two*two*(G*G)).eqTrans
      (congrMul (.eqRefl _) nrm.eqSymm)) (by ipra_ring) square)

/-- Every left active column lies in the counted disk at radius at
most four fifths, using the original integer grid inequalities. -/
theorem vertex_query_bound (S i : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (two*S)) :
    Γ ⊢[PRAAx] bounded (vertexQuery S i) (num 4) (num 5) := by
  have h15 : Γ ⊢[PRAAx] le one (num 15) := Common.one_le_succ (num 14)
  have h5 : Γ ⊢[PRAAx] le one (num 5) := Common.one_le_succ (num 4)
  have b := bounded_product (inverse (num 15) (num 8)) (horizontalDisplacement S i)
    (num 8) (num 15) (num 3) two h15 Common.one_le_two (radius_bounded _ _ h15)
    (horizontal_bound S i hS hl hr)
  have compare : Γ ⊢[PRAAx] le ((num 8*num 3)*num 5) (num 4*(num 15*two)) :=
    le_of_eq_add (d := zero) (by ipra_ring)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ h15 Common.one_le_two) h5 compare b

theorem vertex_value (q J k S H i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] evaluate (chartTable q J k (vertexCenter J S H j)) (vertexQuery S i) ≐
      principalValue q J k (centeredVertex J S H i j) := by
  have e := vertex_query_readback (Γ := Γ) J S H i j hS
  have read : Γ ⊢[PRAAx] principalValue q J k (chartPoint (vertexCenter J S H j) (vertexQuery S i)) ≐
      principalValue q J k (centeredVertex J S H i j) := by
    ipra_congr (principalValue (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl _,.eqRefl _,.eqRefl _,e] using [GeneratedVertexNormSamples.subst_principalValue]
  exact (chart_value q J k (vertexCenter J S H j) (vertexQuery S i)).eqTrans read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalTaylorChart
