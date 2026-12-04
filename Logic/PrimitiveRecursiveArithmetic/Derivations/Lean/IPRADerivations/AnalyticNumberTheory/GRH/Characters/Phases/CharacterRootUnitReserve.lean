import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootPhaseCutoffs
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootWrappedProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterMachinSampleReal
import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialRealPart
import IPRADerivations.Analysis.Gamma.EulerProducts.CanonicalProducts.Tails.GaussianGammaCanonicalTailExponential
import IPRADerivations.Analysis.RationalArithmetic.Fibers.GaussianRationalFiberRightInverse
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianSquaredNormUpper
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianNamedPositiveExponentialOrder

/-!
# Unit magnitude reserve for the literal finite character roots

The Machin sample is exactly real in the object theory, so its
literal phase argument is purely imaginary. The conjugate product of
the two finite Taylor samples is close to their exponent-zero reference.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootUnitReserve

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_neg im_neg)
open GaussianRationalReciprocal (conjugate re_conjugate im_conjugate)
open GaussianRationalHorner (qmul qadd ofGaussian qzero ofGaussian_canonical ofGaussian_represents
  represents_congr canonical_unique positive_product)
open GaussianRationalMetric (qnegative qnegative_canonical qnegative_represents qnormSq bounded distanceBounded)
open GaussianRationalConjugation (point point_canonical point_congr point_represents point_mul
  point_bound point_distance point_scalar_sum point_embed)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalPolynomialExponential (scalarSum)
open CharacterPiObservation (piSample piSample_canonical)
open CharacterRootObservation (phaseInput rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor rootSample_rectangle_close productBudget)
open GaussianScalarExponentialProductTail (rectangleCutoff actual_scalar_product_dyadic)
open GaussianCoefficientNameBounds (unit unit_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem point_pure (a : ZT n) (E : PTm n) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] point (ofGaussian (code (ZT.ofNat zero) a) E) ≐
      qnegative (ofGaussian (code (ZT.ofNat zero) a) E) := by
  let C := code (ZT.ofNat zero) a
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (conjugate C)
      (ComplexLogarithmRemainder.neg C) := by
    apply equal_of_values
    · rw [re_conjugate,re_neg]
      simp only [C,eval_re_code,ZT.toZ_ofNat]
      ipra_simps
      ring
    · rw [im_conjugate,im_neg]
  have rep := ofGaussian_represents (Γ := Γ) C E hE
  exact canonical_unique (point (ofGaussian C E)) (qnegative (ofGaussian C E))
    (ComplexLogarithmRemainder.neg C) E (point_canonical _) (qnegative_canonical _) hE
    (represents_congr (.eqRefl _) e (.eqRefl _) (point_represents _ _ _ hE rep))
    (qnegative_represents _ _ _ rep)

/-- The actual finite Machin sample is fixed by conjugation. -/
theorem pi_sample_fixed (p : PTm n) : Γ ⊢[PRAAx] point (piSample p) ≐ piSample p := by
  have real := RationalGaussianEmbedding.canonical_axis_roundtrip (Γ := Γ) (piSample p)
    (piSample_canonical p) (CharacterMachinSampleReal.pi_sample_axis p)
  exact (point_congr real.eqSymm).eqTrans ((point_embed _).eqTrans real)

/-- The precise original phase input is purely imaginary. -/
theorem phase_input_conjugate (p h r : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] point (phaseInput p h r) ≐ qnegative (phaseInput p h r) := by
  let U := ofGaussian (code (ZT.ofNat zero) (ZT.ofNat (two*r))) h
  let V := piSample (p+num 3)
  change Γ ⊢[PRAAx] point (qmul U V) ≐ qnegative (qmul U V)
  refine (point_mul U V).eqTrans ((qmul_congr (point_pure _ _ hh) (pi_sample_fixed _)).eqTrans ?_)
  have e : Γ ⊢[PRAAx] qnegative (qmul V U) ≐ qnegative (qmul U V) := by
    ipra_congr (qnegative (var 0) : PTm 1) with [GaussianRationalPowerAlgebra.qmul_commutative V U]
  exact (GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
    ((GaussianRationalFiberRightInverse.multiply_negative_right V U).eqTrans e)

/-- The squared modulus of the exact finite root observation is close
to one at the specified phase accuracy. -/
theorem root_norm_square_distance (p h r t : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (RationalGaussianEmbedding.embed (qnormSq (rootSample p h r)))
      qone (productBudget) (unit t) := by
  let W := phaseInput p h r
  let K := rectangleCutoff (num 8) t
  let Z := rootSample p h r
  let A := scalarSum W K
  let M : PTm n := pw (num 3) (num 8)
  let D := unit t
  have hD := unit_positive (Γ := Γ) t
  have pi := CharacterPiRadius.piSample_bounded (Γ := Γ) (p+num 3)
  have rootBound : Γ ⊢[PRAAx] bounded Z M one := CharacterRootWrappedProduct.root_sample_bounded p h r hh hr
  have wBound : Γ ⊢[PRAAx] bounded W (num 8) one :=
    CharacterRootPhaseArithmetic.phaseInput_bounded p h r hh hr pi
  have aBound : Γ ⊢[PRAAx] bounded A M one := GaussianPositiveExponentialMajorant.disk_bound W (num 8) K wBound
  have hr2 : Γ ⊢[PRAAx] le r (two*h) :=
    le_trans hr (le_congr (one_mul h) (.eqRefl _) (mul_le_mul_right h (le_succ_self one)))
  have near : Γ ⊢[PRAAx] distanceBounded Z A one D :=
    rootSample_rectangle_close p h r t hh hr2 hp pi
  have nearConj := point_distance _ _ _ _ hD near
  have product := GaussianNameArithmetic.product_distance Z A (point Z) (point A)
    one one D M M hD near nearConj (point_bound _ _ _ (le_refl one) rootBound) aBound
  have sumZero : Γ ⊢[PRAAx] qadd W (point W) ≐ qzero :=
    (qadd_congr (.eqRefl _) (phase_input_conjugate p h r hh)).eqTrans
      (GaussianCoefficientNormOrder.qsub_self W)
  have zeroSum : Γ ⊢[PRAAx] scalarSum (qadd W (point W)) K ≐ qone := by
    have same : Γ ⊢[PRAAx] scalarSum (qadd W (point W)) K ≐ scalarSum qzero K := by
      ipra_congr (scalarSum (var 0) (var 1) : PTm 2) with [sumZero,.eqRefl _]
    exact same.eqTrans (GaussianGammaCanonicalTailExponential.scalar_zero_point K)
  have rect := distance_congr (qmul_congr (.eqRefl _) (point_scalar_sum W K).eqSymm)
    zeroSum (.eqRefl _) (.eqRefl _)
    (actual_scalar_product_dyadic W (point W) (num 8) t (Common.one_le_succ (num 7)) wBound
      (point_bound _ _ _ (le_refl one) wBound))
  have close := distance_triangle_same _ _ _ _ _ _ hD product rect
  exact distance_congr (GaussianExponentialRealPart.conjugate_product Z) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (GaussianRationalDistanceOrder.distance_radius_mono_same hD
      (le_of_eq_add (d := one) (by dsimp only [productBudget,M]; ipra_ring)) close)

private theorem unit_scalar_represents : Γ ⊢[PRAAx]
    RationalArithmetic.represents (fstT (qone : PTm n)) (ZT.ofNat (one*one)) (one*one) := by
  have h := (ofGaussian_represents (Γ := Γ)
    (ComplexLogarithmRemainder.oneCode : PTm n) one (le_refl one)).andE₁
  apply GaussianRationalHorner.scalar_congr (.eqRefl _) _ (one_mul one).eqSymm h
  apply ZT.derive
  simp only [ComplexLogarithmRemainder.oneCode,eval_re_code,ZT.toZ_ofNat]
  ipra_simps
  ring

/-- The exact character root has radius 65/64 once its original
Taylor tolerance pays for the strong squared-norm reserve. -/
theorem root_sample_unit_reserve (p h r : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h)
    (hp : Γ ⊢[PRAAx] le (num 552) p) :
    Γ ⊢[PRAAx] bounded (rootSample p h r) (num 65) (num 64) := by
  let Z := rootSample p h r
  let u : PTm n := num 6
  let t : PTm n := num 26
  have hClock : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p :=
    le_congr (by dsimp only [t,phasePrecisionFloor]; ipra_ring) (.eqRefl _) hp
  have budget : Γ ⊢[PRAAx] (productBudget : PTm n) ≐ num 13124 := by
    unfold productBudget
    exact (congrAdd (congrMul (.eqRefl _) (pw_numeral 3 8)) (.eqRefl _)).eqTrans (by ipra_ring)
  have den : Γ ⊢[PRAAx] unit (u+u) ≐ num 4096 :=
    (congrAp2 powF (by dsimp only [u]; ipra_ring) (.eqRefl _)).eqTrans (pw_numeral 2 12)
  have pay : Γ ⊢[PRAAx] le (productBudget*unit (u+u)) (one*unit t) := by
    have base : Γ ⊢[PRAAx] le (num 13124*num 4096) (one*num 67108864) :=
      le_of_eq_add (d := num 13352960) (by ipra_ring)
    exact le_congr (congrMul budget.eqSymm den.eqSymm)
      (congrMul (.eqRefl _) (pw_numeral 2 26).eqSymm) base
  have hu := unit_positive (Γ := Γ) (u+u)
  have near := distance_radius_mono _ _ _ _ one (unit (u+u)) (unit_positive t) hu pay
    (root_norm_square_distance p h r t hh hr hClock)
  have upper := RationalValueBounds.upper_of_radius _ _ _ _
    (GaussianNamedPositiveExponentialOrder.scalar_coordinate_distance _ _ _ _ hu near)
  have eq : Γ ⊢[PRAAx] fstT (RationalGaussianEmbedding.embed (qnormSq Z)) ≐ qnormSq Z :=
    (fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _
      (GaussianRationalMetric.qnormSq_canonical _))
  have upper' := RationalValueBounds.upper_congr eq (.eqRefl _) (.eqRefl _) (.eqRefl _) upper
  have hBound := GaussianSquaredNormUpper.bound_of_dyadic_squared_upper Z _ one one u
    (le_refl _) unit_scalar_represents upper'
  have du : Γ ⊢[PRAAx] unit u ≐ num 64 := pw_numeral 2 6
  exact GaussianRationalReciprocal.bound_congr (.eqRefl _)
    ((congrAdd (congrMul (.eqRefl _) du) (.eqRefl _)).eqTrans (by ipra_ring))
    ((one_mul _).eqTrans du) hBound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootUnitReserve
