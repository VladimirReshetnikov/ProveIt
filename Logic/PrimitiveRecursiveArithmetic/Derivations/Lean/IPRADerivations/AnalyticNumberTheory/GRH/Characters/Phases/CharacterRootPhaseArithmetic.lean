import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterPiRadius
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootObservation
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialProductTail

/-!
# Object arithmetic for the literal character-root phase

The common Machin observation is fixed throughout a phase addition.
The exact Gaussian fraction for each exponent supplies both the
addition law and a radius for finite exponential estimates.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootPhaseArithmetic

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open GaussianRootAlgebra (equal_of_values re_add im_add)
open GaussianRationalHorner (ofGaussian qadd qmul qadd_canonical ofGaussian_canonical
  ofGaussian_represents qadd_represents represents_congr canonical_unique)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalMetric (bounded bounded_of_same_denominator distanceBounded)
open GaussianRationalReciprocal (bounded_product_one bound_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianScalarExponentialProductTail (rectangleCutoff actual_scalar_product_dyadic)
open ComplexLogarithmRemainder (code normSq normSq_code eval_re_code eval_im_code)
open CharacterPiObservation (piSample)
open CharacterRootObservation (phaseInput rootSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def phaseNumerator (r : PTm n) : PTm n := code (ZT.ofNat zero) (ZT.ofNat (two*r))
private def phaseSlope (h r : PTm n) : PTm n := ofGaussian (phaseNumerator r) h

private theorem phaseSlope_add (h r s : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] qadd (phaseSlope h r) (phaseSlope h s) ≐ phaseSlope h (r+s) := by
  have heq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (ComplexLogarithmRemainder.add (phaseNumerator r) (phaseNumerator s)) (phaseNumerator (r+s)) := by
    apply equal_of_values
    · simp only [phaseNumerator,re_add,eval_re_code,ZT.toZ_ofNat]
      ipra_simps
      ring
    · simp only [phaseNumerator,im_add,eval_im_code,ZT.toZ_ofNat]
      ipra_simps
      ring
  have hrep := qadd_represents (phaseSlope h r) (phaseSlope h s) (phaseNumerator r) (phaseNumerator s) h hh
    (ofGaussian_represents _ _ hh) (ofGaussian_represents _ _ hh)
  exact canonical_unique _ _ _ _ (qadd_canonical _ _) (ofGaussian_canonical _ _ hh) hh
    (represents_congr (.eqRefl _) heq (.eqRefl _) hrep) (ofGaussian_represents _ _ hh)

/-- Addition of two literal phases uses the sum of the exponent numerators
and the very same Machin sample. -/
theorem phaseInput_add (p h r s : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] qadd (phaseInput p h r) (phaseInput p h s) ≐ phaseInput p h (r+s) := by
  let P := piSample (p+num 3)
  let a := phaseSlope h r
  let b := phaseSlope h s
  change _ ⊢[PRAAx] qadd (qmul a P) (qmul b P) ≐ qmul (phaseSlope h (r+s)) P
  exact (qadd_congr (qmul_commutative a P) (qmul_commutative b P)).eqTrans
    ((qmul_add P a b).eqSymm.eqTrans
      ((qmul_commutative P (qadd a b)).eqTrans (qmul_congr (phaseSlope_add h r s hh) (.eqRefl P))))

private theorem phaseSlope_bounded (h r M : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r (M*h)) :
    Γ ⊢[PRAAx] bounded (phaseSlope h r) (two*M) one := by
  have hn : Γ ⊢[PRAAx] normSq (phaseNumerator r) ≐ (two*r)*(two*r) := by
    apply deriveNat
    simp only [phaseNumerator,normSq_code,ZT.toZ_ofNat]
    ipra_simps
    ring
  have hNum : Γ ⊢[PRAAx] le (two*r) ((two*M)*h) :=
    le_congr (.eqRefl _) (mul_assoc two M h).eqSymm (mul_le_mul_left two hr)
  exact GaussianRationalMetric.bounded_of_cleared (phaseSlope h r) (phaseNumerator r)
    h (two*M) one hh (le_refl one) (ofGaussian_represents _ _ hh)
    (le_congr ((congrMul (one_mul one) hn).eqTrans (one_mul _)).eqSymm
      (by ipra_ring) (le_mul_mono hNum hNum))

/-- If the exponent is at most M times the order, the literal phase
has radius 8M under the Machin radius bound. -/
theorem phaseInput_bounded_mul (p h r M : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r (M*h))
    (hPi : Γ ⊢[PRAAx] bounded (piSample (p+num 3)) (num 4) one) :
    Γ ⊢[PRAAx] bounded (phaseInput p h r) (num 8*M) one := by
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (bounded_product_one (phaseSlope_bounded h r M hh hr) hPi)

/-- A single residue exponent up to the order gives a radius-eight
input to the actual finite exponential. -/
theorem phaseInput_bounded (p h r : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h)
    (hPi : Γ ⊢[PRAAx] bounded (piSample (p+num 3)) (num 4) one) :
    Γ ⊢[PRAAx] bounded (phaseInput p h r) (num 8) one :=
  bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (phaseInput_bounded_mul p h r one hh (le_congr (.eqRefl _) (one_mul h).eqSymm hr) hPi)

/-- At a fixed order and exponent, changing precision scales the distance
of the two literal Machin observations by at most two. -/
theorem phaseInput_distance (p q h r A D : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h) (hD : Γ ⊢[PRAAx] le one D)
    (hPi : Γ ⊢[PRAAx] distanceBounded (piSample (q+num 3)) (piSample (p+num 3)) A D) :
    Γ ⊢[PRAAx] distanceBounded (phaseInput q h r) (phaseInput p h r) (two*A) D := by
  have hs := phaseSlope_bounded h r one hh (le_congr (.eqRefl _) (one_mul h).eqSymm hr)
  exact GaussianRationalRoundedPower.distance_mul_left_one hD
    (bound_congr (.eqRefl _) (Common.mul_one_right two) (.eqRefl _) hs) hPi

/-- The existing finite rectangular product estimate at the literal phases. -/
theorem phaseInput_rectangular_product (p h r s t : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h) (hs : Γ ⊢[PRAAx] le s h)
    (hPi : Γ ⊢[PRAAx] bounded (piSample (p+num 3)) (num 4) one) :
    let K := rectangleCutoff (num 8) t
    Γ ⊢[PRAAx] distanceBounded
      (qmul (scalarSum (phaseInput p h r) K) (scalarSum (phaseInput p h s) K))
      (scalarSum (phaseInput p h (r+s)) K) one (pw two t) := by
  let K := rectangleCutoff (num 8) t
  have hProduct := actual_scalar_product_dyadic (phaseInput p h r) (phaseInput p h s) (num 8) t
    (by ipra_le 7) (phaseInput_bounded p h r hh hr hPi) (phaseInput_bounded p h s hh hs hPi)
  have he : Γ ⊢[PRAAx] scalarSum (qadd (phaseInput p h r) (phaseInput p h s)) K ≐
      scalarSum (phaseInput p h (r+s)) K := by
    ipra_congr (scalarSum (var 0) (var 1) : PTm 2) with [phaseInput_add p h r s hh,.eqRefl K]
  exact distance_congr (.eqRefl _) he (.eqRefl _) (.eqRefl _) hProduct


/-- The ordinary real coefficient r/h. It uses the same numerator code
as the cyclic exponential name. -/
def phaseRatio (h r : PTm n) : PTm n :=
  ofGaussian (ComplexLogarithmRemainder.scale r ComplexLogarithmRemainder.oneCode) h

theorem phaseRatio_bounded (h r : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h) :
    Γ ⊢[PRAAx] bounded (phaseRatio h r) one one := by
  let a := ComplexLogarithmRemainder.scale r ComplexLogarithmRemainder.oneCode
  have en : Γ ⊢[PRAAx] normSq a ≐ r*r :=
    (ComplexLogarithmRemainder.normSq_scale r _).eqTrans
      ((congrMul (.eqRefl _) ComplexLogarithmRemainder.normSq_one).eqTrans (by ipra_ring))
  apply GaussianRationalMetric.bounded_of_cleared _ a h one one hh (le_refl one)
    (ofGaussian_represents _ _ hh)
  exact le_congr (en.eqSymm.eqTrans (by ipra_ring)) (by ipra_ring) (le_mul_mono hr hr)

private theorem phase_slope_scale (h r : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] qmul (phaseRatio h r) (phaseSlope h h) ≐ phaseSlope h r := by
  let a := ComplexLogarithmRemainder.scale r ComplexLogarithmRemainder.oneCode
  let b := phaseNumerator h
  let c := phaseNumerator r
  let E := h*h
  have hE := GaussianRationalHorner.positive_product _ _ hh hh
  have left := GaussianRationalHorner.qmul_represents (phaseRatio h r) (phaseSlope h h)
    a b h h hh hh (ofGaussian_represents _ _ hh) (ofGaussian_represents _ _ hh)
  have right := GaussianRationalHorner.represents_rescale (phaseSlope h r) c h h
    (ofGaussian_represents _ _ hh)
  apply canonical_unique _ _ _ E (GaussianRationalHorner.qmul_canonical _ _)
    (ofGaussian_canonical _ _ hh) hE (hrv := right)
  apply represents_congr (.eqRefl _) (hAB := .eqRefl _) (h := left)
  apply equal_of_values
  · dsimp only [a,b,c,phaseNumerator]
    simp only [GaussianRootAlgebra.re_mul, GaussianRootAlgebra.re_scale, GaussianRootAlgebra.im_scale,
      GaussianRootAlgebra.re_one, GaussianRootAlgebra.im_one, eval_re_code, eval_im_code, ZT.toZ_ofNat]
    ipra_simps
    ring
  · dsimp only [a,b,c,phaseNumerator]
    simp only [GaussianRootAlgebra.im_mul, GaussianRootAlgebra.re_scale, GaussianRootAlgebra.im_scale,
      GaussianRootAlgebra.re_one, GaussianRootAlgebra.im_one, eval_re_code, eval_im_code, ZT.toZ_ofNat]
    ipra_simps
    ring

theorem phaseInput_from_full_turn (p h r : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] qmul (phaseRatio h r) (phaseInput p h h) ≐ phaseInput p h r := by
  change Γ ⊢[PRAAx] qmul (phaseRatio h r) (qmul (phaseSlope h h) (piSample (p+num 3))) ≐
    qmul (phaseSlope h r) (piSample (p+num 3))
  exact (GaussianReciprocalHorner.qmul_associative _ _ _).eqSymm.eqTrans
    (qmul_congr (phase_slope_scale h r hh) (.eqRefl _))

/-- Passing from a full turn to a residue cannot enlarge the comparison
error because the coefficient r/h is in the unit interval. -/
theorem phaseInput_distance_from_full_turn (p h r z A D : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h) (hD : Γ ⊢[PRAAx] le one D)
    (hd : Γ ⊢[PRAAx] distanceBounded (phaseInput p h h) z A D) :
    Γ ⊢[PRAAx] distanceBounded (phaseInput p h r) (qmul (phaseRatio h r) z) A D :=
  distance_congr (phaseInput_from_full_turn p h r hh) (.eqRefl _) (one_mul A) (.eqRefl _)
    (GaussianRationalRoundedPower.distance_mul_left_one hD (phaseRatio_bounded h r hh hr) hd)


/-- The sampled full turn itself is independent of the positive order. -/
theorem phaseInput_at_order (p h : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] phaseInput p h h ≐ phaseInput p one one := by
  let a := phaseNumerator (one : PTm n)
  let b := phaseNumerator h
  have repr := GaussianRationalHorner.represents_rescale (Γ := Γ) (phaseSlope one one) a one h
    (ofGaussian_represents _ _ (le_refl one))
  have eq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.scale h a) b := by
    apply equal_of_values
    · simp only [a,b,phaseNumerator,GaussianRootAlgebra.re_scale,eval_re_code,ZT.toZ_ofNat]
      ipra_simps
      ring
    · simp only [a,b,phaseNumerator,GaussianRootAlgebra.im_scale,eval_im_code,ZT.toZ_ofNat]
      ipra_simps
      ring
  have e : Γ ⊢[PRAAx] phaseSlope h h ≐ phaseSlope one one :=
    canonical_unique _ _ b h (ofGaussian_canonical _ _ hh) (ofGaussian_canonical _ _ (le_refl one))
      hh (ofGaussian_represents _ _ hh) (represents_congr (.eqRefl _) eq (one_mul h) repr)
  exact qmul_congr e (.eqRefl _)


/-- Rescaling the exponent and its positive order by the same positive
factor gives the identical normalized literal phase. -/
theorem phaseInput_scale_order (p h r m : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] phaseInput p (m*h) (m*r) ≐ phaseInput p h r := by
  let a := phaseNumerator r
  let b := phaseNumerator (m*r)
  have hD := GaussianRationalHorner.positive_product _ _ hm hh
  have scaled := GaussianRationalHorner.represents_rescale (phaseSlope h r) a h m
    (ofGaussian_represents _ _ hh)
  have equal : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.scale m a) b := by
    apply equal_of_values
    · simp only [a,b,phaseNumerator,GaussianRootAlgebra.re_scale,eval_re_code,ZT.toZ_ofNat]
      ipra_simps
      ring
    · simp only [a,b,phaseNumerator,GaussianRootAlgebra.im_scale,eval_im_code,ZT.toZ_ofNat]
      ipra_simps
      ring
  have e : Γ ⊢[PRAAx] phaseSlope (m*h) (m*r) ≐ phaseSlope h r :=
    canonical_unique _ _ b (m*h) (ofGaussian_canonical _ _ hD) (ofGaussian_canonical _ _ hh) hD
      (ofGaussian_represents _ _ hD) (represents_congr (.eqRefl _) equal (mul_comm h m) scaled)
  exact qmul_congr e (.eqRefl _)

theorem rootSample_scale_order (p h r m : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] rootSample p (m*h) (m*r) ≐ rootSample p h r := by
  unfold rootSample
  exact GaussianRationalFiniteSum.sum_index_congr GaussianRationalPolynomialExponential.scalarBody
    (.eqRefl _) (phaseInput_scale_order p h r m hh hm)


/-- A residue in the first half of the cycle has a quarter phase in the
closed disk of radius 15/16. -/
theorem quarterPhase_bounded (p h r : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le (two*r) h) :
    Γ ⊢[PRAAx] bounded (phaseInput p (num 4*h) r) (num 15) (num 16) := by
  let a := phaseNumerator r
  let E := num 4*h
  have h4 : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ (num 3)
  have hE := GaussianRationalHorner.positive_product _ _ h4 hh
  have hn : Γ ⊢[PRAAx] normSq a ≐ (two*r)*(two*r) := by
    apply deriveNat
    simp only [a,phaseNumerator,normSq_code,ZT.toZ_ofNat]
    ipra_simps
    ring
  have scaled := mul_le_mul_left (num 4) hr
  have hSlope : Γ ⊢[PRAAx] bounded (phaseSlope E r) one (num 4) :=
    GaussianRationalMetric.bounded_of_cleared _ a E one (num 4) hE h4
      (ofGaussian_represents _ _ hE)
      (le_congr ((by ipra_ring :
         Γ ⊢[PRAAx] ((num 4*(two*r))*(num 4*(two*r))) ≐ (num 4*num 4)*((two*r)*(two*r))).eqTrans
         (congrMul (.eqRefl _) hn.eqSymm)) (by dsimp only [E]; ipra_ring) (le_mul_mono scaled scaled))
  exact bound_congr (.eqRefl _) (one_mul _) (by ipra_ring)
    (GaussianRationalReciprocal.bounded_product _ _ _ _ _ _ h4 h4 hSlope
      (CharacterPiRadius.piSample_bounded_tight (p+num 3)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootPhaseArithmetic
