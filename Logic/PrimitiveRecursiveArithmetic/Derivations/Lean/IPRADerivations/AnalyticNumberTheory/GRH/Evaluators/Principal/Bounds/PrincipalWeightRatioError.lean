import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalWeightRatioName
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalZetaBoundaryCell
import IPRADerivations.Analysis.Exponential.Names.LocalEstimates.GaussianNamedExponentialLinearRate

/-! A second-order defect for the literal adjacent ratio name. Its
input precision is already paid by the normalized product clock. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalWeightRatioError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalHorner (qadd qmul qmul_canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianNameEquivalence (cross_refl cross_diagonal_at)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open PrincipalWeightRatioName
  (amplification ratioExponentF ratioExponentData ratioF ratioData ratio_exponent_regular paid_adjacent_log_remainder)
open PrincipalZetaBoundaryCell (firstOrderRatio)
open GaussianGammaFiniteApproximantName (exponential_input)
open GaussianNamedExponentialLinearRate (smallSamples source linearF linearData unit_input diagonal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)
local notation "ratioLogF" => GaussianPositiveRationalLogarithm.logF
local notation "ratioLogData" => GaussianPositiveRationalLogarithm.data

private theorem fraction_one (H : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.fraction one H ≐ radiusPoint one H := by
  let z : PTm n := ComplexLogarithmRemainder.scale one ComplexLogarithmRemainder.oneCode
  let w : PTm n := ComplexLogarithmRemainder.oneCode
  have same : Γ ⊢[PRAAx] GaussianRootAlgebra.equal z w := by
    apply GaussianRootAlgebra.equal_of_values <;>
      simp only [z, w, GaussianRootAlgebra.re_scale,
        GaussianRootAlgebra.im_scale, GaussianRootAlgebra.re_one, GaussianRootAlgebra.im_one] <;>
      ipra_simps <;> ring
  exact GaussianRationalHorner.canonical_unique _ _ w H
    (GaussianRationalHorner.ofGaussian_canonical z H hH) (GaussianRationalHorner.ofGaussian_canonical w H hH) hH
    (GaussianRationalHorner.represents_congr (.eqRefl _) same (.eqRefl _)
      (GaussianRationalHorner.ofGaussian_represents z H hH))
    (GaussianRationalHorner.ofGaussian_represents w H hH)

private theorem product_sample (H s B p : PTm n) :
    let r := GaussianBoundedConstantProductName.clock p (amplification H B)
    Γ ⊢[PRAAx] ap2 ratioExponentF p (ratioExponentData H s B) ≐
      qmul s (GaussianPositiveRationalLogarithm.sample r (succ H) H) :=
  GaussianBoundedConstantProductName.sample_at ratioLogF p (amplification H B) s (ratioLogData (succ H) H)

theorem exponent_error (H s B p : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hs : Γ ⊢[PRAAx] bounded s B one) :
    Γ ⊢[PRAAx] distanceBounded (ap2 ratioExponentF p (ratioExponentData H s B))
      (qmul (radiusPoint one H) s) (B*num 9) (H*H) := by
  let L := amplification H B
  let r := GaussianBoundedConstantProductName.clock p L
  have hHH : Γ ⊢[PRAAx] le one (H*H) := positive_product _ _ hH hH
  have hL : Γ ⊢[PRAAx] le L (L*unit p) :=
    le_congr (Common.mul_one_right L) (.eqRefl _) (mul_le_mul_left L (unit_positive p))
  have paid : Γ ⊢[PRAAx] le (H*H) (unit r) :=
    le_trans (le_add_right (H*H) B) (le_trans hL (GaussianFastValueCut.query_budget L p))
  have h := distance_mul_left_one hHH hs (paid_adjacent_log_remainder H r hH paid)
  exact distance_congr (product_sample H s B p).eqSymm
    ((qmul_congr (.eqRefl _) (fraction_one H hH)).eqTrans (GaussianRationalPowerAlgebra.qmul_commutative _ _))
    (.eqRefl _) (.eqRefl _) h

theorem exponent_bounded (H s B p : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hs : Γ ⊢[PRAAx] bounded s B one) :
    Γ ⊢[PRAAx] bounded (ap2 ratioExponentF p (ratioExponentData H s B)) (num 10*B) H := by
  have hHH := positive_product _ _ hH hH
  have target := bounded_product_one_left hH hs (radius_bounded one H hH)
  have near := GaussianReconstructionRoots.norm_from_distance _ _ _ _ _ _ hHH hH (exponent_error H s B p hH hs)
    (bound_congr (GaussianRationalPowerAlgebra.qmul_commutative _ _) (Common.mul_one_right B) (.eqRefl _) target)
  refine bounded_radius_mono _ _ _ _ _ (positive_product _ _ hHH hH) hH ?_ near
  ipra_le 9*𝔞 B*𝔞 H*𝔞 H*sl hH

private theorem compact_source (H s B : PTm n) (hH : Γ ⊢[PRAAx] le one H) (hB : Γ ⊢[PRAAx] le (num 10*B) H)
    (hs : Γ ⊢[PRAAx] bounded s B one) :
    Γ ⊢[PRAAx] source ratioExponentF (ratioExponentData H s B) (num 10*B) H := by
  refine .andI hH (.andI hB (.andI (ratio_exponent_regular H s B hH hs) (.allI ?_)))
  let d (x : PTm n) := Syn.shift x
  let Δ := Γ.map Fm.shift
  let p : PTm (n+1) := var 0
  have hss : Δ ⊢[PRAAx] bounded (d s) (d B) one := by
    simpa only [Δ,d,Fm.shift,Syn.shift,GaussianRationalMetric.subst_bounded,one,
      ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ] using hs.shift
  have e := product_sample (Γ := Δ) (d H) (d s) (d B) p
  have hb := exponent_bounded (d H) (d s) (d B) p (Order.shift_one_le hH) hss
  have hc := GaussianRationalHorner.canonical_congr e (qmul_canonical _ _)
  simpa only [smallSamples, d, Δ, p, Syn.shift, ratioExponentData, amplification,
    GaussianBoundedConstantProductName.subst_data, GaussianPositiveRationalLogarithm.subst_data,
    PTm.subst_num, PTm.subst_mul, PTm.subst_add, ConciseIPRA.PTm.subst_succ] using Prf.andI hb hc

def ratioCost (B : PTm n) : PTm n := num 100*(B*B)+num 9*B+num 10

/-- The actual ratio exponential differs from the affine adjacent
predictor by an explicit quadratic bound. The external exponential
clock pays the two names' second-order observation error. -/
theorem ratio_error (H s B p : PTm n) (hH : Γ ⊢[PRAAx] le one H) (hB : Γ ⊢[PRAAx] le (num 10*B) H)
    (hs : Γ ⊢[PRAAx] bounded s B one) (hp : Γ ⊢[PRAAx] le (H*H) (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (ap2 ratioF p (ratioData H s B)) (firstOrderRatio H s) (ratioCost B) (H*H) := by
  let F := ratioExponentF
  let x := ratioExponentData H s B
  let D := H*H
  let U := unit p
  let X := ap2 F p x
  let Y := qmul (radiusPoint one H) s
  let R := GaussianNameBounds.U F x
  let L := GaussianRadiusExponentialName.data one x
  let T := ratioData H s B
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hH hH
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have hDU := positive_product _ _ hD hU
  have h := compact_source H s B hH hB hs
  have hf : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN F x := h.andE₂.andE₂.andE₁
  have same := GaussianExponentialRadiusIndependence.independent_radii_proper F F R one x x
    (exponential_input F x hf) (unit_input F x (num 10*B) H h) (cross_refl F x hf)
  have first : Γ ⊢[PRAAx] distanceBounded (ap2 ratioF p T) (ap2 ratioF p L) (two*D) (D*U) :=
    distance_radius_mono _ _ _ _ _ _ hU hDU (le_of_eq_add (d := zero) (by ipra_ring)) (cross_diagonal_at p same)
  have middle := diagonal F x (num 10*B) H p h
  have add₀ := GaussianNameRingLaws.add_sample_error GaussianNameRingLaws.oneF F zero x p
    (GaussianNameRingLaws.one_fast zero) hf
  have add : Γ ⊢[PRAAx] distanceBounded (ap2 (linearF F) p (linearData x)) (qadd qone X)
      (GaussianNameRingLaws.three*D) (D*U) :=
    distance_radius_mono _ _ _ _ _ _ hU hDU (le_of_eq_add (d := zero) (by ipra_ring))
      (distance_congr (.eqRefl _) (qadd_congr (GaussianNameRingLaws.one_at p zero) (.eqRefl _))
        (.eqRefl _) (.eqRefl _) add₀)
  have last₀ := GaussianNameRingLaws.sum_right_error qone X Y (B*num 9) D hD
    (exponent_error H s B p hH hs)
  have last : Γ ⊢[PRAAx] distanceBounded (qadd qone X) (firstOrderRatio H s) (B*num 9*U) (D*U) :=
    distance_radius_mono _ _ _ _ _ _ hD hDU (le_of_eq_add (d := zero) (by ipra_ring)) last₀
  have all := distance_triangle_same _ _ _ _ _ _ hDU
    (distance_triangle_same _ _ _ _ _ _ hDU
      (distance_triangle_same _ _ _ _ _ _ hDU first middle) add) last
  refine distance_radius_mono _ _ _ _ _ _ hDU hD ?_ all
  ipra_le 10*𝔞 D*sl hp using
    dsimp only [ratioCost, D, U, GaussianNamedLipschitzRate.diagonalNumerator, GaussianNameRingLaws.three]
    ipra_simps
    ring

/-- At a precision paying eight copies of the square scale, the
unnormalized exponential argument has a tight second-order error. -/
theorem exponent_error_sharp (H s B p : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hs : Γ ⊢[PRAAx] bounded s B one)
    (hp : Γ ⊢[PRAAx] le (num 3) p) :
    Γ ⊢[PRAAx] distanceBounded (ap2 ratioExponentF p (ratioExponentData H s B))
      (qmul (radiusPoint one H) s) (two*B) (H*H) := by
  let D := H*H
  let L := amplification H B
  let r := GaussianBoundedConstantProductName.clock p L
  let U := unit r
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hH hH
  have hU : Γ ⊢[PRAAx] le one U := unit_positive r
  have h8 : Γ ⊢[PRAAx] le (num 8) (unit p) :=
    le_congr (show Γ ⊢[PRAAx] unit (num 3) ≐ num 8 from pw_numeral 2 3) (.eqRefl _)
      (GaussianExponentialReference.unit_monotone hp)
  have paid : Γ ⊢[PRAAx] le (num 8*D) U :=
    le_trans (Common.mul_le_mul h8 (le_add_right D B))
      (le_congr (mul_comm (unit p) L).eqSymm (.eqRefl _) (GaussianFastValueCut.query_budget L p))
  have log : Γ ⊢[PRAAx] distanceBounded (GaussianPositiveRationalLogarithm.sample r (succ H) H)
      (GaussianPositiveRationalLogarithm.fraction one H) two D := by
    refine distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hU hD) hD ?_
      (PrincipalWeightRatioName.adjacent_log_remainder H r hH)
    ipra_le 𝔞 D*sl paid using dsimp only [D, U]; ipra_simps; ring
  have h := distance_mul_left_one hD hs log
  exact distance_congr (product_sample H s B p).eqSymm
    ((qmul_congr (.eqRefl _) (fraction_one H hH)).eqTrans (GaussianRationalPowerAlgebra.qmul_commutative _ _))
    (mul_comm _ _) (.eqRefl _) h

private theorem exponent_bound_sharp (H s B p : PTm n)
    (hH : Γ ⊢[PRAAx] le (num 16) H) (hs : Γ ⊢[PRAAx] bounded s B one)
    (hp : Γ ⊢[PRAAx] le (num 3) p) :
    Γ ⊢[PRAAx] bounded (ap2 ratioExponentF p (ratioExponentData H s B)) (num 9*B) (num 8*H) := by
  have hH' := le_trans (Common.one_le_succ (Γ := Γ) (num 15)) hH
  let D := H*H
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hH' hH'
  have original := bounded_product_one_left hH' hs (radius_bounded one H hH')
  have near := GaussianReconstructionRoots.norm_from_distance _ _ _ _ _ _ hD hH'
    (exponent_error_sharp H s B p hH' hs hp)
    (bound_congr (GaussianRationalPowerAlgebra.qmul_commutative _ _) (Common.mul_one_right B) (.eqRefl _) original)
  refine bounded_radius_mono _ _ _ _ _ (positive_product _ _ hD hH')
    (positive_product _ _ (Common.one_le_succ (num 7)) hH') ?_ near
  ipra_le 𝔞 B*𝔞 H*𝔞 H*sl hH using
    dsimp only [D]
    ipra_simps
    ring

private theorem sharp_radius_one_index (p : PTm n) :
    Γ ⊢[PRAAx] le one (GaussianRadiusExponentialName.index one p) := by
  let i := GaussianRadiusExponentialName.index one p
  have floor : Γ ⊢[PRAAx] le two (GaussianRationalExponentialTail.cutoff one (p+num 4)) := by
    unfold GaussianRationalExponentialTail.cutoff ExponentialTail.Nt
    ipra_le 𝔞(p)+10
  exact (succ_monus_succ one i).eqSymm.eqTrans
    (le_congr (.eqRefl _) (GaussianRationalExponentialTail.last_successor one (p+num 4)).eqSymm floor)

/-- The literal adjacent exponential ratio has a quadratic error
with the smaller numerator needed for a uniform report-circle bound. -/
theorem ratio_error_sharp (H s B p : PTm n)
    (hB0 : Γ ⊢[PRAAx] le (num 8) B) (hB : Γ ⊢[PRAAx] le (num 10*B) H)
    (hs : Γ ⊢[PRAAx] bounded s B one) (hp : Γ ⊢[PRAAx] le (H*H) (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (ap2 ratioF p (ratioData H s B)) (firstOrderRatio H s) (two*(B*B)) (H*H) := by
  let F := ratioExponentF
  let x := ratioExponentData H s B
  let D := H*H
  let U := unit p
  let R := GaussianNameBounds.U F x
  let L := GaussianRadiusExponentialName.data one x
  let T := ratioData H s B
  let t := GaussianRadiusExponentialName.inputPrecision one p
  let X := ap2 F t x
  let Y := qmul (radiusPoint one H) s
  have hH16 : Γ ⊢[PRAAx] le (num 16) H := by ipra_le 10*sl hB0+sl hB+64
  have hH := le_trans (Common.one_le_succ (Γ := Γ) (num 15)) hH16
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hH hH
  have h2D : Γ ⊢[PRAAx] le one (two*D) := positive_product _ _ Common.one_le_two hD
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have h8H : Γ ⊢[PRAAx] le one (num 8*H) := positive_product _ _ (Common.one_le_succ (num 7)) hH
  have h3 : Γ ⊢[PRAAx] le (num 3) t := by
    dsimp only [t, GaussianRadiusExponentialName.inputPrecision]
    ipra_le 𝔞 p+1+𝔞 ((one+two)*GaussianRadiusExponentialName.index one p)
  have h8 : Γ ⊢[PRAAx] le (num 9*B) (num 8*H) :=
    by ipra_le 8*sl hB+71*sl (zero_le B)
  have h := compact_source H s B hH hB hs
  have hf : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN F x := h.andE₂.andE₂.andE₁
  have same := GaussianExponentialRadiusIndependence.independent_radii_proper F F R one x x
    (exponential_input F x hf) (unit_input F x (num 10*B) H h) (cross_refl F x hf)
  have first : Γ ⊢[PRAAx] distanceBounded (ap2 ratioF p T) (ap2 ratioF p L) (num 4) (two*D) := by
    refine distance_radius_mono _ _ _ _ _ _ hU h2D ?_ (cross_diagonal_at p same)
    ipra_le 4*sl hp using dsimp only [D, U]; ipra_simps; ring
  have hcan := (GaussianNamedExponentialLinearRate.sample_input F x _ _ t h.andE₂.andE₂.andE₂).andE₂
  have finite := GaussianExponentialLinearRemainder.original_finite_linear_remainder X (num 9*B) (num 8*H)
    (GaussianRadiusExponentialName.index one p) h8H h8
    (exponent_bound_sharp H s B t hH16 hs h3) hcan (sharp_radius_one_index p)
  have middle : Γ ⊢[PRAAx] distanceBounded (ap2 ratioF p L) (qadd qone X) (num 3*(B*B)) (two*D) := by
    apply distance_radius_mono _ _ _ _ _ _ (positive_product _ _ h8H h8H) h2D ?_
      (distance_congr (GaussianRadiusExponentialName.sample_at F one p x).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) finite)
    ipra_le 30*sl (zero_le ((B*B)*(H*H))) using dsimp only [D]; ipra_simps; ring
  have last : Γ ⊢[PRAAx] distanceBounded (qadd qone X) (firstOrderRatio H s) (num 4*B) (two*D) := by
    have src : Γ ⊢[PRAAx] distanceBounded (qadd qone X) (firstOrderRatio H s) (two*B) D :=
      GaussianNameRingLaws.sum_right_error qone X Y (two*B) D hD
        (exponent_error_sharp H s B t hH hs h3)
    exact distance_radius_mono _ _ _ _ _ _ hD h2D (le_of_eq_add (d := zero) (by dsimp only [D]; ipra_ring)) src
  have total := distance_triangle_same _ _ _ _ _ _ h2D first
    (distance_triangle_same _ _ _ _ _ _ h2D middle last)
  apply distance_radius_mono _ _ _ _ _ _ h2D hD ?_ total
  ipra_le 𝔞(D)*𝔞(B)*sl hB0+4*𝔞(D)*sl hB0+28*sl (zero_le D)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalWeightRatioError
