import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhaseMagnitude
import IPRADerivations.Analysis.Exponential.Names.Evaluators.GaussianExactDiskExponential
import IPRADerivations.Analysis.Gamma.EulerProducts.Exponents.Folded.GaussianGammaFoldedApproximantBalance
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference
import IPRADerivations.Analysis.Names.Rates.Perturbations.GaussianNamedUnitPrefactorTransport
import IPRADerivations.Analysis.Gamma.FunctionalEquations.Multiplication.PowerEstimates.GaussianGaussMultiplicationLogarithm

/-!
# Variation of the complex Dirichlet phase at neighboring integers

A common harmonic-logarithm clock gives the leading `1/N` estimate.
The checked exponential addition law and the small-exponent estimate
then give a uniform adjacent-index bound on the actual phase samples.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexPhaseVariation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGammaFiniteApproximantName (logF log_regular log_sample_at)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same distance_triangle_same)
open GaussianCoefficientNameBounds (unit unit_positive)
open ComplexPhase (logClock coefficient exponentF exponentData data sample source)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans)
open GaussianNameArithmetic (multiplyF multiplyData)

variable {n : Nat} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- At a common clock the original integer logarithms differ by at
most the length of the interval divided by its left endpoint. -/
theorem log_interval (N M p : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] distanceBounded (ap2 logF p M) (ap2 logF p N) (monus M N) N :=
  GaussianGaussMultiplicationLogarithm.integer_log_distance_at N M p (monus M N) N hN hNM hN
    (le_congr (.eqRefl _) (mul_comm _ _) (le_refl _))

/-- The original one-step bound follows from the common-clock interval. -/
theorem log_adjacent (N p : PTm n) (hN : Γ ⊢[PRAAx] le one N) : Γ ⊢[PRAAx]
    distanceBounded (ap2 logF p (succ N)) (ap2 logF p N) one N := by
  have hgap : Γ ⊢[PRAAx] monus (succ N) N ≐ one :=
    (congrMonus (by ipra_ring) (.eqRefl _)).eqTrans (add_monus' _ _)
  exact distance_congr (.eqRefl _) (.eqRefl _) hgap (.eqRefl _)
    (log_interval N (succ N) p hN (le_succ_self N))

private theorem log_clock_regular (N M p tpos tneg den : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] distanceBounded (ap2 logF (logClock p M tpos tneg den) N)
      (ap2 logF (logClock p N tpos tneg den) N) two (unit p) := by
  let s := logClock p M tpos tneg den
  let t := logClock p N tpos tneg den
  have raw := GaussianNameEquivalence.point_at logF N s t (log_regular N hN)
  have hs : Γ ⊢[PRAAx] le (unit p) (unit s) := GaussianExponentialReference.unit_monotone (le_add_right _ _)
  have ht : Γ ⊢[PRAAx] le (unit p) (unit t) := GaussianExponentialReference.unit_monotone (le_add_right _ _)
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ (unit_positive s) (unit_positive t)) (unit_positive p)
    (by ipra_le 𝔞 (unit t)*sl hs+𝔞 (unit s)*sl ht) raw

/-- Read an exponent query as the product of the literal log and coefficient. -/
theorem exponent_query (p N tpos tneg den : PTm n) : Γ ⊢[PRAAx]
    ap2 exponentF p (exponentData N tpos tneg den) ≐
      qmul (ap2 logF (logClock p N tpos tneg den) N) (coefficient tpos tneg den) :=
  (ComplexPhase.exponent_at p N tpos tneg den).eqTrans
    ((GaussianNameArithmetic.recode_congr (GaussianRationalSyntheticDivision.qmul_congr
      (log_sample_at _ _).eqSymm (.eqRefl _))).eqTrans
      (GaussianExponentialReference.recode_fixed _ (GaussianRationalHorner.qmul_canonical _ _)))

/-- The original fractional ordinate multiplies the interval bound, with
a separate allowance for the two actual internal logarithm clocks. -/
theorem exponent_interval (p N M tpos tneg den R T : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] bounded (coefficient tpos tneg den) R T) :
    Γ ⊢[PRAAx] distanceBounded (ap2 exponentF p (exponentData M tpos tneg den))
      (ap2 exponentF p (exponentData N tpos tneg den))
      (R*(monus M N*unit p+two*N)) (T*(N*unit p)) := by
  let s := logClock p M tpos tneg den
  let t := logClock p N tpos tneg den
  let c := coefficient tpos tneg den
  let D := N*unit p
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hN (unit_positive p)
  have logdist := GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hN (unit_positive p)
    (log_interval N M s hN hNM) (log_clock_regular N M p tpos tneg den hN)
  have product := GaussianRationalRoundedPower.distance_mul_left hT hD hR logdist
  have left := (exponent_query (Γ := Γ) p M tpos tneg den).eqTrans (GaussianRationalPowerAlgebra.qmul_commutative _ c)
  have right := (exponent_query (Γ := Γ) p N tpos tneg den).eqTrans (GaussianRationalPowerAlgebra.qmul_commutative _ c)
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) product

/-- For adjacent bases, the compiled exponents have leading variation
R/N with at most two internal logarithm rounding units. -/
theorem exponent_adjacent (p N tpos tneg den R : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hR : Γ ⊢[PRAAx] bounded (coefficient tpos tneg den) R one) : Γ ⊢[PRAAx]
    distanceBounded (ap2 exponentF p (exponentData (succ N) tpos tneg den))
      (ap2 exponentF p (exponentData N tpos tneg den)) (R*unit p+two*R*N)
      (N*unit p) := by
  have hgap : Γ ⊢[PRAAx] monus (succ N) N ≐ one :=
    (congrMonus (by ipra_ring) (.eqRefl _)).eqTrans (add_monus' _ _)
  have read : Γ ⊢[PRAAx] R*(monus (succ N) N*unit p+two*N) ≐ R*unit p+two*R*N :=
    (congrMul (.eqRefl _) (congrAdd (congrMul hgap (.eqRefl _)) (.eqRefl _))).eqTrans (by ipra_ring)
  exact distance_congr (.eqRefl _) (.eqRefl _) read (one_mul _)
    (exponent_interval p N (succ N) tpos tneg den R one hN (le_succ_self _) (le_refl _) hR)

abbrev exponentDifferenceF := GaussianNamedDifference.nameF exponentF exponentF

def exponentDifferenceData (N tpos tneg den M spos sneg sden : PTm n) : PTm n :=
  GaussianNamedDifference.data (exponentData N tpos tneg den) (exponentData M spos sneg sden)

ipra_subst exponentDifferenceData [GaussianNamedDifference.subst_data, ComplexPhase.subst_exponentData]

private abbrev differenceData (N tpos tneg den : PTm n) :=
  exponentDifferenceData (succ N) tpos tneg den N tpos tneg den

/-- The literal difference program adds six units of internal precision error. -/
theorem exponentDifference_bound (p N tpos tneg den M spos sneg sden A B C : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hB : Γ ⊢[PRAAx] le one B)
    (hd : Γ ⊢[PRAAx] distanceBounded (ap2 exponentF p (exponentData N tpos tneg den))
      (ap2 exponentF p (exponentData M spos sneg sden)) (A*unit p+C*B) (B*unit p)) :
    Γ ⊢[PRAAx] bounded (ap2 exponentDifferenceF p (exponentDifferenceData N tpos tneg den M spos sneg sden))
      (A*unit p+(C+num 6)*B) (B*unit p) := by
  let D := B*unit p
  have hp := unit_positive (Γ := Γ) p
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hB hp
  have rx := ComplexPhase.exponent_regular N tpos tneg den hN
  have ry := ComplexPhase.exponent_regular M spos sneg sden hM
  have reading := GaussianNamedDifference.sample_error exponentF exponentF _ _ p rx ry
  have reading' := distance_radius_mono _ _ _ _ (num 6*B) D hp hD
    (le_of_eq_add (d := zero) (by dsimp only [D]; ipra_ring)) reading
  have dzero := (GaussianReconstructionRoots.distance_zero_iff _ _ _ hD).iffMpr hd
  exact (GaussianReconstructionRoots.distance_zero_iff _ _ _ hD).iffMp
    (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ hD reading' dzero))

private theorem difference_bound (p N tpos tneg den R : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hR : Γ ⊢[PRAAx] bounded (coefficient tpos tneg den) R one) : Γ ⊢[PRAAx]
    bounded (ap2 exponentDifferenceF p (differenceData N tpos tneg den))
      (R*unit p+(two*R+num 6)*N) (N*unit p) :=
  exponentDifference_bound p (succ N) tpos tneg den N tpos tneg den R N (two*R)
    (le_trans hN (le_succ_self N)) hN hN (exponent_adjacent p N tpos tneg den R hN hR)

private theorem difference_envelope (N tpos tneg den R : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hR : Γ ⊢[PRAAx] bounded (coefficient tpos tneg den) R one) : Γ ⊢[PRAAx]
    GaussianFastValueCut.rawEnvelope exponentDifferenceF (differenceData N tpos tneg den) R N (two*R+num 6) := by
  refine .allI ?_
  have hs : Γ.map Fm.shift ⊢[PRAAx] bounded
      (coefficient (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den)) (Syn.shift R) one := by
    simpa [Fm.shift, Syn.shift] using hR.shift
  simpa only [GaussianFastValueCut.rawEnvelope, differenceData, Syn.shift, subst_exponentDifferenceData, PTm.subst_add, PTm.subst_mul, PTm.subst_num, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero] using
    difference_bound (var 0) (Syn.shift N) (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den) (Syn.shift R)
      (Order.shift_one_le hN) hs

theorem prefactor_samples (N tpos tneg den : PTm n) (h : Γ ⊢[PRAAx] source N den) : Γ ⊢[PRAAx]
    GaussianNamedUnitPrefactorTransport.unitPrefactorSamples ComplexPhase.nameF (data N tpos tneg den) := by
  refine .allI ?_
  have hs : Γ.map Fm.shift ⊢[PRAAx] source (Syn.shift N) (Syn.shift den) := by
    simpa [Fm.shift, Syn.shift] using h.shift
  simpa only [GaussianNamedUnitPrefactorTransport.unitPrefactorSamples, ComplexPhase.sample, Syn.shift, ComplexPhase.subst_data,
    PTm.subst_num, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using
    Prf.andI (ComplexPhase.sample_canonical (var 0) (Syn.shift N) (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den))
      (ComplexPhaseMagnitude.sample_bound (var 0) (Syn.shift N) (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den) hs)

/-- The two exact phase names differ by multiplication by the exponential
of the shrunk difference of their literal exponents. -/
theorem phase_product_of_difference (N tpos tneg den M spos sneg sden A B C : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] source M sden) (hB : Γ ⊢[PRAAx] le one B)
    (hAB : Γ ⊢[PRAAx] le A B)
    (he : Γ ⊢[PRAAx] GaussianFastValueCut.rawEnvelope exponentDifferenceF
      (exponentDifferenceData N tpos tneg den M spos sneg sden) A B C) :
    let H := ComplexPhase.nameF
    let E := GaussianUnitDiskExponentialName.nameF (GaussianExactDiskShrinking.nameF exponentDifferenceF)
    let u := GaussianExactDiskShrinking.data (exponentDifferenceData N tpos tneg den M spos sneg sden) A B C
    Γ ⊢[PRAAx] crossEquivalent H (multiplyF H E) (data N tpos tneg den)
      (multiplyData H E (data M spos sneg sden) u) := by
  let f := exponentF
  let H := ComplexPhase.nameF
  let x := exponentData N tpos tneg den
  let y := exponentData M spos sneg sden
  let x' := data N tpos tneg den
  let y' := data M spos sneg sden
  let d := exponentDifferenceData N tpos tneg den M spos sneg sden
  let D := GaussianExactDiskShrinking.nameF exponentDifferenceF
  let E := GaussianUnitDiskExponentialName.nameF D
  let u := GaussianExactDiskShrinking.data d A B C
  have hx := ComplexPhase.exponent_input N tpos tneg den hN
  have hy := ComplexPhase.exponent_input M spos sneg sden hM.andE₁
  have hd := GaussianNamedDifference.name_regular f f x y hx.andE₁ hy.andE₁
  have hin : Γ ⊢[PRAAx] GaussianRadiusExponentialName.input exponentDifferenceF (GaussianNameBounds.U exponentDifferenceF d) d :=
    GaussianGammaFiniteApproximantName.exponential_input exponentDifferenceF d hd
  have shrink := GaussianExactDiskExponential.original_exp_equiv_shrunk_unit exponentDifferenceF _ d A B C hin hB hAB he
  have small := GaussianExactDiskShrinking.exponential_near_one exponentDifferenceF d A B C hB hAB hd he
  have eq := cross_trans _ _ _ _ _ _ (GaussianNameRingLaws.add_commutative f exponentDifferenceF y d hy.andE₁ hd)
    (GaussianNamedDifference.sub_add_cancel f f x y hx.andE₁ hy.andE₁)
  have exp_product := GaussianGammaFoldedApproximantBalance.exponential_product_equivalent f exponentDifferenceF f _ _ _
    y d x hy hin hx eq
  let G := GaussianRadiusExponentialName.nameF exponentDifferenceF
  let v := GaussianRadiusExponentialName.data (GaussianNameBounds.U exponentDifferenceF d) d
  have hH := ComplexPhase.name_regular M spos sneg sden hM.andE₁
  show Γ ⊢[PRAAx] crossEquivalent H (multiplyF H E) x' (multiplyData H E y' u)
  exact
    cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ exp_product)
      (GaussianGammaAdjacentCutoff.multiply_cross H H G E y' y' v u hH hH
        (GaussianRadiusExponentialName.name_regular _ _ _ hin) small.andE₁ (cross_refl _ _ hH) shrink)

/-- Transfer an envelope on the difference of two compiled exponents to their literal phases. -/
theorem sample_of_difference_envelope_unit (p q N tpos tneg den M spos sneg sden A B C : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] source M sden) (hB : Γ ⊢[PRAAx] le one B)
    (hAB : Γ ⊢[PRAAx] le A B)
    (he : Γ ⊢[PRAAx] GaussianFastValueCut.rawEnvelope exponentDifferenceF
      (exponentDifferenceData N tpos tneg den M spos sneg sden) A B C) : Γ ⊢[PRAAx]
    distanceBounded (sample p N tpos tneg den) (sample q M spos sneg sden)
      (num 3*A*unit p*unit q+B*(unit p+unit q)) (B*unit p*unit q) := by
  let H := ComplexPhase.nameF
  let D := GaussianExactDiskShrinking.nameF exponentDifferenceF
  let E := GaussianUnitDiskExponentialName.nameF D
  let d := exponentDifferenceData N tpos tneg den M spos sneg sden
  let u := GaussianExactDiskShrinking.data d A B C
  let x' := data N tpos tneg den
  let y' := data M spos sneg sden
  have hx := ComplexPhase.exponent_regular N tpos tneg den hN
  have hy := ComplexPhase.exponent_regular M spos sneg sden hM.andE₁
  have hd := GaussianNamedDifference.name_regular exponentF exponentF _ _ hx hy
  have small := GaussianExactDiskShrinking.exponential_near_one exponentDifferenceF d A B C hB hAB hd he
  have hH := ComplexPhase.name_regular M spos sneg sden hM.andE₁
  have product := phase_product_of_difference N tpos tneg den M spos sneg sden A B C hN hM hB hAB he
  have bound := GaussianNamedUnitPrefactorTransport.independent_error H E H y' u x' A B p q hB hH
    (prefactor_samples M spos sneg sden hM) small.andE₂ product
  exact distance_congr (.eqRefl _) (.eqRefl _)
    (by unfold GaussianNamedSmallPerturbationTransport.budgetNumerator; ipra_ring) (.eqRefl _) bound

/-- The original coarser transport bound remains available for callers. -/
theorem sample_of_difference_envelope (p q N tpos tneg den M spos sneg sden A B C : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] source M sden) (hB : Γ ⊢[PRAAx] le one B)
    (hAB : Γ ⊢[PRAAx] le A B)
    (he : Γ ⊢[PRAAx] GaussianFastValueCut.rawEnvelope exponentDifferenceF
      (exponentDifferenceData N tpos tneg den M spos sneg sden) A B C) : Γ ⊢[PRAAx]
    distanceBounded (sample p N tpos tneg den) (sample q M spos sneg sden)
      (num 9*A*unit p*unit q+B*(unit p+unit q)) (B*unit p*unit q) :=
  GaussianRationalDistanceOrder.distance_radius_mono_same
    (positive_product _ _ (positive_product _ _ hB (unit_positive p)) (unit_positive q))
    (le_of_eq_add (d := num 6*A*unit p*unit q) (by ipra_ring))
    (sample_of_difference_envelope_unit p q N tpos tneg den M spos sneg sden A B C hN hM hB hAB he)

/-- The adjacent literal phase samples use the unit magnitude of the
named prefactor, with coefficient three in the leading variation. -/
theorem sample_adjacent_unit (p q N tpos tneg den R : PTm n) (h : Γ ⊢[PRAAx] source N den)
    (hR : Γ ⊢[PRAAx] bounded (coefficient tpos tneg den) R one) (hRN : Γ ⊢[PRAAx] le R N) :
    Γ ⊢[PRAAx] distanceBounded (sample p (succ N) tpos tneg den) (sample q N tpos tneg den)
      (num 3*R*unit p*unit q+N*(unit p+unit q)) (N*unit p*unit q) :=
  sample_of_difference_envelope_unit p q (succ N) tpos tneg den N tpos tneg den R N (two*R+num 6)
    (le_trans h.andE₁ (le_succ_self N)) h h.andE₁ hRN (difference_envelope N tpos tneg den R h.andE₁ hR)

/-- Literal phase samples at neighboring positive integers differ by at most
`9R/N + 2^-p + 2^-q`, for an imaginary coefficient of magnitude at most `R ≤ N`. -/
theorem sample_adjacent (p q N tpos tneg den R : PTm n) (h : Γ ⊢[PRAAx] source N den)
    (hR : Γ ⊢[PRAAx] bounded (coefficient tpos tneg den) R one) (hRN : Γ ⊢[PRAAx] le R N) : Γ ⊢[PRAAx]
    distanceBounded (sample p (succ N) tpos tneg den) (sample q N tpos tneg den)
      (num 9*R*unit p*unit q+N*(unit p+unit q)) (N*unit p*unit q) :=
  sample_of_difference_envelope p q (succ N) tpos tneg den N tpos tneg den R N (two*R+num 6)
    (le_trans h.andE₁ (le_succ_self N)) h h.andE₁ hRN (difference_envelope N tpos tneg den R h.andE₁ hR)

/-- The Gaussian numerator has only its signed imaginary component. -/
theorem numerator_norm1 (tpos tneg : PTm n) : Γ ⊢[PRAAx]
    GaussianL1.norm1 (ComplexPhase.numerator tpos tneg) ≐ Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT n) := by
  let z := ComplexPhase.numerator tpos tneg
  let abs : ZT n → PTm n := Foundations.GapDecision.zabs
  have re0 : Γ ⊢[PRAAx] abs (ComplexLogarithmRemainder.re z) ≐ zero :=
    (Foundations.GapDecision.zabs_congr (v := ZT.ofNat zero)
      (by simp only [z, ComplexPhase.numerator, ComplexLogarithmRemainder.eval_re_code])).eqTrans (GaussianL1.abs_ofNat _)
  have imId : Γ ⊢[PRAAx] abs (ComplexLogarithmRemainder.im z) ≐ abs ⟨tpos,tneg⟩ :=
    Foundations.GapDecision.zabs_congr (by simp only [z, ComplexPhase.numerator, ComplexLogarithmRemainder.eval_im_code])
  exact (congrAdd re0 imId).eqTrans (zero_add _)

/-- The literal imaginary coefficient has the exact numerical height
bound without rounding the ordinate up to an integer. -/
theorem coefficient_height_bound (tpos tneg den : PTm n) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (coefficient tpos tneg den)
      (Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT n)) den := by
  let z := ComplexPhase.numerator tpos tneg
  let A := Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT n)
  have exactNorm : Γ ⊢[PRAAx] le (ComplexLogarithmRemainder.normSq z) (A*A) :=
    le_congr (.eqRefl _) (congrMul (numerator_norm1 _ _) (numerator_norm1 _ _))
      (GaussianL1.normSq_le_norm1_square z)
  exact GaussianRationalMetric.bounded_of_same_denominator hden (ComplexPhase.coefficient_represents _ _ _ hden)
    (le_congr (ComplexLogarithmRemainder.normSq_neg z).eqSymm (.eqRefl _) exactNorm)

/-- A numerical bound on the signed numerator supplies the exact Gaussian coefficient bound. -/
theorem coefficient_bound (tpos tneg den R : PTm n) (hden : Γ ⊢[PRAAx] le one den)
    (habs : Γ ⊢[PRAAx] le (Foundations.GapDecision.zabs (⟨tpos, tneg⟩ : ZT n)) (R*den)) : Γ ⊢[PRAAx]
    bounded (coefficient tpos tneg den) R one := by
  have hn := le_congr (numerator_norm1 tpos tneg).eqSymm (.eqRefl _) habs
  exact GaussianRationalReciprocal.bounded_negative _ _ _ (le_refl one)
    (GaussianGammaEulerHead.fraction_disk _ R den hden
      (le_trans (GaussianL1.normSq_le_norm1_square _) (Common.mul_le_mul hn hn)))


/-- The exact exponent difference across the base interval is bounded
at the original rational ordinate. -/
theorem exponent_base_interval (p N M tpos tneg den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M) (hden : Γ ⊢[PRAAx] le one den) :
    let A := Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT n)
    Γ ⊢[PRAAx] distanceBounded (ap2 exponentF p (exponentData M tpos tneg den))
      (ap2 exponentF p (exponentData N tpos tneg den))
      (A*(monus M N*unit p+two*N)) (den*(N*unit p)) :=
  exponent_interval p N M tpos tneg den _ den hN hNM hden (coefficient_height_bound tpos tneg den hden)

def baseIntervalNumerator (N M tpos tneg : PTm n) : PTm n :=
  Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT n)*monus M N

ipra_subst baseIntervalNumerator [Foundations.GapDecision.subst_zabs, ZT.subst]

private theorem base_interval_difference_bound (p N M tpos tneg den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M) (hden : Γ ⊢[PRAAx] le one den) :
    let R := Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT n)
    let A := baseIntervalNumerator N M tpos tneg
    let B := den*N
    Γ ⊢[PRAAx] bounded
      (ap2 exponentDifferenceF p (exponentDifferenceData M tpos tneg den N tpos tneg den))
      (A*unit p+(two*R+num 6)*B) (B*unit p) := by
  intro R A B
  have hB := positive_product _ _ hden hN
  have hD := positive_product _ _ hB (unit_positive p)
  have coarse : Γ ⊢[PRAAx] le (R*(monus M N*unit p+two*N)) (A*unit p+(two*R)*B) := by
    have increase := mul_le_mul_right (two*R*N) hden
    exact le_congr (by unfold A baseIntervalNumerator R; ipra_ring)
      (by unfold B; ipra_ring) (add_le_add₂ (le_refl (A*unit p)) increase)
  have dist := distance_radius_mono_same hD coarse
    (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (by ipra_ring)
      (exponent_base_interval p N M tpos tneg den hN hNM hden))
  exact exponentDifference_bound p M tpos tneg den N tpos tneg den A B (two*R)
    (le_trans hN hNM) hN hB dist

theorem base_interval_exponent_envelope (N M tpos tneg den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M) (hden : Γ ⊢[PRAAx] le one den) :
    let R := Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT n)
    let A := baseIntervalNumerator N M tpos tneg
    let B := den*N
    Γ ⊢[PRAAx] GaussianFastValueCut.rawEnvelope exponentDifferenceF
      (exponentDifferenceData M tpos tneg den N tpos tneg den) A B (two*R+num 6) := by
  intro R A B
  refine .allI ?_
  let N' := Syn.shift N
  let M' := Syn.shift M
  let S := Syn.shift den
  have mono : Γ.map Fm.shift ⊢[PRAAx] le N' M' := by simpa [N', M', Syn.shift, Fm.shift] using hNM.shift
  simpa only [A, B, R, N', M', S, Syn.shift, GaussianFastValueCut.rawEnvelope, subst_exponentDifferenceData,
    subst_baseIntervalNumerator, Foundations.GapDecision.subst_zabs, ZT.subst, PTm.subst_add, PTm.subst_monus,
    PTm.subst_mul, PTm.subst_num, PTm.subst_succ, PTm.subst_zero] using
    base_interval_difference_bound (var 0) N' M' (Syn.shift tpos) (Syn.shift tneg) S
      (Order.shift_one_le hN) mono (Order.shift_one_le hden)

/-- Variation of the literal phase at a fixed rational ordinate when
its base changes, at independent external observation clocks. -/
theorem sample_base_interval (p q N M tpos tneg den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M) (hden : Γ ⊢[PRAAx] le one den)
    (room : Γ ⊢[PRAAx] le (baseIntervalNumerator N M tpos tneg) (den*N)) :
    let A := baseIntervalNumerator N M tpos tneg
    let B := den*N
    Γ ⊢[PRAAx] distanceBounded (sample p M tpos tneg den) (sample q N tpos tneg den)
      (num 3*A*unit p*unit q+B*(unit p+unit q)) (B*unit p*unit q) := by
  intro A B
  let R := Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT n)
  have he := base_interval_exponent_envelope N M tpos tneg den hN hNM hden
  exact sample_of_difference_envelope_unit p q M tpos tneg den N tpos tneg den A B (two*R+num 6)
    (le_trans hN hNM) (.andI hN hden) (positive_product _ _ hden hN) room he

/-- Closed adjacent-index variation with only integer guards on the encoded ordinate. -/
theorem sample_adjacent_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (source (var 2) (var 5) ⟶
      le (Foundations.GapDecision.zabs (⟨var 3, var 4⟩ : ZT 7)) (var 6*var 5) ⟶ le (var 6) (var 2) ⟶
      distanceBounded (sample (var 0) (succ (var 2)) (var 3) (var 4) (var 5))
        (sample (var 1) (var 2) (var 3) (var 4) (var 5))
        (num 9*var 6*unit (var 0)*unit (var 1)+var 2*(unit (var 0)+unit (var 1)))
        (var 2*unit (var 0)*unit (var 1))) :=
  closeUniv 7 (.impI (.impI (.impI
    (sample_adjacent _ _ _ _ _ _ _ hyp2 (coefficient_bound _ _ _ _ hyp2.andE₂ Prf.hyp1) Prf.hyp0))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexPhaseVariation
