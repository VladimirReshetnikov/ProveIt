import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhase
import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialRealPart
import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialInverse
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianNamedPositiveExponentialOrder
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianSquaredNormUpper

/-!
# Object-theory magnitude of the compiled complex phase

The literal logarithm observations are real, and the signed multiplier
has zero real part. The original squared-exponential name is therefore
identified with the constant one by the checked real-part identity.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexPhaseMagnitude

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero represents positive_product)
open GaussianExponentialRealPart (projection doubleRealF doubleRealData squareF squareData squarePrecision)
open GaussianRationalNaturalScale (natScale)
open RationalGaussianEmbedding (native)
open RationalSupMetric (numeratorOf denominatorOf)
open ComplexLogarithmRemainder (code re im zeroCode)
open GaussianRootAlgebra (equal equal_of_values re_mul im_mul re_scale im_scale re_zero im_zero)
open GaussianNameRingLaws (zeroF oneF zero_at one_at zero_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans)
open GaussianRationalMetric (bounded qnormSq)
open GaussianRationalSyntheticDivision (qone)
open GaussianCoefficientNameBounds (unit unit_positive)
open RationalValueBounds (upper)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalDistanceOrder (distance_congr)

variable {n : Nat} {Γ : List (Fm PTm n)}

/-- The exact real projection of every input to the phase exponential is zero. -/
theorem exponent_projection_zero (p N tpos tneg den : PTm n) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] projection (ap2 ComplexPhase.exponentF p (ComplexPhase.exponentData N tpos tneg den)) ≐ qzero := by
  let h := GammaMeshRobinLogBridge.harmonicLog N (GammaEulerConstantName.mesh (ComplexPhase.logClock p N tpos tneg den))
  let a := native (numeratorOf h)
  let b := ComplexLogarithmRemainder.neg (ComplexPhase.numerator tpos tneg)
  let E := denominatorOf h
  let raw := GaussianRationalHorner.qmul (RationalGaussianEmbedding.embed h) (ComplexPhase.coefficient tpos tneg den)
  have hE : Γ ⊢[PRAAx] le one E := RationalArgmin.denominator_positive h
  have hprod : Γ ⊢[PRAAx] represents raw (ComplexLogarithmRemainder.mul a b) (E*den) :=
    GaussianRationalHorner.qmul_represents _ _ _ _ _ _ hE hden
      (RationalGaussianEmbedding.embed_represents h) (ComplexPhase.coefficient_represents tpos tneg den hden)
  have hzero : Γ ⊢[PRAAx] equal (native (re (ComplexLogarithmRemainder.mul a b))) zeroCode := by
    apply equal_of_values <;>
      simp only [a, b, native, ComplexPhase.numerator, re_mul, GaussianRootAlgebra.re_neg,
        ComplexLogarithmRemainder.eval_re_code, ComplexLogarithmRemainder.eval_im_code,
        ZT.toZ_ofNat, re_zero, im_zero] <;> ipra_simps
    ring
  have hp : Γ ⊢[PRAAx] represents (projection raw) zeroCode (E*den) :=
    GaussianRationalHorner.represents_congr (.eqRefl _) hzero (.eqRefl _)
      (GaussianExponentialRealPart.projection_represents _ _ _ hprod)
  have hr : Γ ⊢[PRAAx] projection raw ≐ qzero :=
    GaussianRationalHorner.canonical_unique _ _ _ _ (RationalGaussianEmbedding.embed_canonical _)
      (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl _)) (positive_product _ _ hE hden)
      hp (GaussianRationalHorner.zero_represents _)
  have hread := (ComplexPhase.exponent_at (Γ := Γ) p N tpos tneg den).eqTrans
    (GaussianExponentialReference.recode_fixed raw (GaussianRationalHorner.qmul_canonical _ _))
  exact (RationalGaussianRealPart.embed_congr (congrFst hread)).eqTrans hr

private theorem natScale_qzero (t : PTm n) : Γ ⊢[PRAAx] natScale t (qzero : PTm n) ≐ qzero := by
  have hz : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.scale t zeroCode) zeroCode := by
    apply equal_of_values <;> simp only [re_scale, im_scale, re_zero, im_zero] <;> ring
  have h := GaussianRationalNaturalScale.natScale_represents (Γ := Γ) t qzero zeroCode one (le_refl _)
    (GaussianRationalHorner.zero_represents one)
  exact GaussianRationalHorner.canonical_unique _ _ zeroCode one (GaussianRationalNaturalScale.natScale_canonical _ _)
    (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl _)) (le_refl _)
    (GaussianRationalHorner.represents_congr (.eqRefl _) hz (.eqRefl _) h) (GaussianRationalHorner.zero_represents _)

private theorem double_real_zero (p N tpos tneg den : PTm n) (hden : Γ ⊢[PRAAx] le one den) : Γ ⊢[PRAAx]
    ap2 (doubleRealF ComplexPhase.exponentF) p (doubleRealData (ComplexPhase.exponentData N tpos tneg den)) ≐ qzero :=
  (GaussianExponentialRealPart.double_real_sample ComplexPhase.exponentF p _).eqTrans
    ((GaussianRationalNaturalScale.natScale_congr (.eqRefl _)
      (exponent_projection_zero _ N tpos tneg den hden)).eqTrans (natScale_qzero _))

/-- The actual squared-magnitude name of the compiled phase is equivalent to constant one. -/
theorem square_cross_one (N tpos tneg den : PTm n) (h : Γ ⊢[PRAAx] ComplexPhase.source N den) :
    Γ ⊢[PRAAx] crossEquivalent (squareF ComplexPhase.nameF) oneF
      (squareData ComplexPhase.nameF (ComplexPhase.data N tpos tneg den))
      (doubleRealData (ComplexPhase.exponentData N tpos tneg den)) := by
  let f := ComplexPhase.exponentF
  let x := ComplexPhase.exponentData N tpos tneg den
  let R := ComplexPhase.radius N tpos tneg den
  let y := doubleRealData x
  have hf : Γ ⊢[PRAAx] GaussianRadiusExponentialName.input f R x := ComplexPhase.exponent_input N tpos tneg den h.andE₁
  have heq : Γ ⊢[PRAAx] crossEquivalent (doubleRealF f) zeroF y y := by
    apply GaussianNameConjugation.equal_samples_cross _ _ _ _
      (GaussianExponentialRealPart.double_real_regular f x hf.andE₁) (zero_fast y)
    refine .allI ?_
    have hd : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift den) := by simpa [Fm.shift, Syn.shift] using h.andE₂.shift
    have hs := double_real_zero (var 0) (Syn.shift N) (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den) hd
    simpa only [GaussianNameConjugation.pointwiseEqual, y, x, f, Syn.shift,
      GaussianExponentialRealPart.subst_doubleRealData, ComplexPhase.subst_exponentData] using
      hs.eqTrans (zero_at (var 0) (Syn.shift y)).eqSymm
  have hreal := GaussianExponentialRealPart.double_real_input f R x hf
  have hzero := GaussianRadiusExponentialName.cross_proper _ _ (R+R) y y hreal
    (GaussianExponentialInverse.zero_input _ _) heq
  exact cross_trans _ _ _ _ _ _ (GaussianExponentialRealPart.exponential_norm_square f R x hf)
    (cross_trans _ _ _ _ _ _ hzero (GaussianExponentialInverse.zero_exponential_cross _ _))

/-- The unit squared-magnitude identity is a closed iPRA derivation. -/
theorem square_cross_one_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (ComplexPhase.source (var 0) (var 3) ⟶ crossEquivalent (squareF ComplexPhase.nameF) oneF
      (squareData ComplexPhase.nameF (ComplexPhase.data (var 0) (var 1) (var 2) (var 3)))
      (doubleRealData (ComplexPhase.exponentData (var 0) (var 1) (var 2) (var 3)))) :=
  closeUniv 4 (.impI (square_cross_one _ _ _ _ Prf.hyp0))

private theorem unit_scalar_represents : Γ ⊢[PRAAx]
    RationalArithmetic.represents (fstT (qone : PTm n)) (ZT.ofNat (one*one)) (one*one) := by
  have h := (GaussianRationalHorner.ofGaussian_represents (Γ := Γ)
    (ComplexLogarithmRemainder.oneCode : PTm n) one (le_refl one)).andE₁
  apply GaussianRationalHorner.scalar_congr (.eqRefl _) _ (one_mul one).eqSymm h
  apply ZT.derive
  simp only [ComplexLogarithmRemainder.oneCode, ComplexLogarithmRemainder.eval_re_code, ZT.toZ_ofNat]
  ipra_simps
  ring

private theorem later_squared_upper (p N tpos tneg den : PTm n)
    (h : Γ ⊢[PRAAx] ComplexPhase.source N den) : Γ ⊢[PRAAx]
    upper (qnormSq (ComplexPhase.sample (squarePrecision ComplexPhase.nameF p (ComplexPhase.data N tpos tneg den))
      N tpos tneg den)) (fstT qone) (unit p+unit p) (unit p*unit p) := by
  let F := ComplexPhase.nameF
  let x := ComplexPhase.data N tpos tneg den
  let y := doubleRealData (ComplexPhase.exponentData N tpos tneg den)
  let sq := qnormSq (ComplexPhase.sample (squarePrecision F p x) N tpos tneg den)
  have hcross := GaussianNameEquivalence.cross_at (squareF F) oneF (squareData F x) y p p
    (square_cross_one N tpos tneg den h)
  have hdist := distance_congr (.eqRefl _) (one_at p y) (.eqRefl _) (.eqRefl _) hcross
  have right := RationalValueBounds.upper_of_radius _ _ _ _
    (GaussianNamedPositiveExponentialOrder.scalar_coordinate_distance _ _ _ _
      (positive_product _ _ (unit_positive p) (unit_positive p)) hdist)
  have fixed : Γ ⊢[PRAAx] RationalArithmetic.recode sq ≐ sq :=
    RationalNormalForm.normalize_fixed_point _ (GaussianRationalMetric.qnormSq_canonical _)
  have he := (congrFst (GaussianExponentialRealPart.square_sample (Γ := Γ) F p x)).eqTrans
    ((fst_pair _ _).eqTrans fixed)
  exact RationalValueBounds.upper_congr he (.eqRefl _) (.eqRefl _) (.eqRefl _) right

/-- At precision `p` the actual phase sample has Euclidean norm at most `1 + 2·2⁻ᵖ`. -/
theorem sample_bound (p N tpos tneg den : PTm n) (h : Γ ⊢[PRAAx] ComplexPhase.source N den) :
    Γ ⊢[PRAAx] bounded (ComplexPhase.sample p N tpos tneg den) (unit p+two) (unit p) := by
  let r := succ (p+p)
  let s := squarePrecision ComplexPhase.nameF r (ComplexPhase.data N tpos tneg den)
  let z := ComplexPhase.sample s N tpos tneg den
  have hu : Γ ⊢[PRAAx] unit r ≐ two * unit (p+p) :=
    (pw_succ two (p+p)).eqTrans (mul_comm _ _)
  have hpay : Γ ⊢[PRAAx] (unit r+unit r)*unit (p+p) ≐ one*(unit r*unit r) :=
    (congrMul (congrAdd hu hu) (.eqRefl _)).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] ((two*unit (p+p))+(two*unit (p+p)))*unit (p+p) ≐
          one*((two*unit (p+p))*(two*unit (p+p)))).eqTrans
        (congrMul (.eqRefl one) (congrMul hu hu)).eqSymm)
  have hup := RationalValueBounds.upper_mono _ _ _ _ one (unit (p+p))
    (positive_product _ _ (unit_positive r) (unit_positive r))
    (later_squared_upper r N tpos tneg den h) (le_of_eq_add (d := zero) (hpay.eqSymm.eqTrans (add_zero _).eqSymm))
  have hnorm := GaussianSquaredNormUpper.bound_of_dyadic_squared_upper z _ one one p
    (le_refl _) unit_scalar_represents hup
  have hpr : Γ ⊢[PRAAx] le p r := le_trans (le_add_right p p) (le_succ_self _)
  have hps : Γ ⊢[PRAAx] le p s := le_trans hpr (le_add_right _ _)
  have hd := ComplexPhase.later_error p s N tpos tneg den h.andE₁ hps
  have hb : Γ ⊢[PRAAx] bounded z (unit p+one) (unit p) :=
    bound_congr (.eqRefl _) (by ipra_ring) (one_mul _) hnorm
  have htoZero := (GaussianReconstructionRoots.distance_zero_iff _ _ _ (unit_positive p)).iffMpr hb
  have hsum := GaussianRationalDistanceOrder.distance_triangle_same _ _ _ _ _ _ (unit_positive p)
    (GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ (unit_positive p) hd) htoZero
  have hbSum := (GaussianReconstructionRoots.distance_zero_iff _ _ _ (unit_positive p)).iffMp hsum
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) hbSum

/-- A single numerical magnitude cap works for every phase precision and every integer input. -/
theorem sample_bound_three (p N tpos tneg den : PTm n) (h : Γ ⊢[PRAAx] ComplexPhase.source N den) :
    Γ ⊢[PRAAx] bounded (ComplexPhase.sample p N tpos tneg den) (num 3) one :=
  GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ (unit_positive p) (le_refl one)
    (by ipra_le 2*sl (unit_positive p)) (sample_bound p N tpos tneg den h)

/-- Closed magnitude bound for the literal primitive-recursive phase observations. -/
theorem sample_bound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (ComplexPhase.source (var 1) (var 4) ⟶
      bounded (ComplexPhase.sample (var 0) (var 1) (var 2) (var 3) (var 4))
        (unit (var 0)+two) (unit (var 0))) :=
  closeUniv 5 (.impI (sample_bound _ _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexPhaseMagnitude
