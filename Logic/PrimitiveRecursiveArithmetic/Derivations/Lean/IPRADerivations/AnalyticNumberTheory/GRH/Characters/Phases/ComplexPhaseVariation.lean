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
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianCoefficientNameBounds (unit unit_positive)
open ComplexPhase (logClock coefficient exponentF exponentData data sample source)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans)
open GaussianNameArithmetic (multiplyF multiplyData)

variable {n : Nat} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- The actual harmonic-mesh logarithm samples differ by at most `1/N` at any common clock. -/
theorem log_adjacent (N p : PTm n) (hN : Γ ⊢[PRAAx] le one N) : Γ ⊢[PRAAx]
    distanceBounded (ap2 logF p (succ N)) (ap2 logF p N) one N := by
  have hgap : Γ ⊢[PRAAx] monus (succ N) N ≐ one :=
    (congrMonus (by ipra_ring) (.eqRefl _)).eqTrans (add_monus' _ _)
  apply GaussianGaussMultiplicationLogarithm.integer_log_distance_at N (succ N) p one N hN (le_succ_self N) hN
  exact le_congr (congrMul (.eqRefl N) hgap).eqSymm (mul_comm _ _) (le_refl (N*one))

private theorem log_clock_regular (N p tpos tneg den : PTm n) (hN : Γ ⊢[PRAAx] le one N) : Γ ⊢[PRAAx]
    distanceBounded (ap2 logF (logClock p (succ N) tpos tneg den) N)
      (ap2 logF (logClock p N tpos tneg den) N) two (unit p) := by
  let s := logClock p (succ N) tpos tneg den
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

/-- The compiled exponent observations have leading variation `R/N` and at most `2R/2^p`
from using different internal log clocks. -/
theorem exponent_adjacent (p N tpos tneg den R : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hR : Γ ⊢[PRAAx] bounded (coefficient tpos tneg den) R one) : Γ ⊢[PRAAx]
    distanceBounded (ap2 exponentF p (exponentData (succ N) tpos tneg den))
      (ap2 exponentF p (exponentData N tpos tneg den)) (R*unit p+two*R*N)
      (N*unit p) := by
  let s := logClock p (succ N) tpos tneg den
  let t := logClock p N tpos tneg den
  let c := coefficient tpos tneg den
  let D := N*unit p
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hN (unit_positive p)
  have logdist := GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hN (unit_positive p)
    (log_adjacent N s hN) (log_clock_regular N p tpos tneg den hN)
  have product := GaussianNameArithmetic.product_distance _ _ c c _ zero D R (GaussianNameBounds.U logF N)
    hD logdist (GaussianRationalPowerDifference.distance_refl_zero c D hD) hR
    (GaussianNameBounds.sample_bound logF N t (log_regular N hN))
  exact distance_congr (exponent_query p (succ N) tpos tneg den).eqSymm
    (exponent_query p N tpos tneg den).eqSymm (by ipra_ring) (.eqRefl _) product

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

private theorem prefactor_samples (N tpos tneg den : PTm n) (h : Γ ⊢[PRAAx] source N den) : Γ ⊢[PRAAx]
    GaussianNamedUnitPrefactorTransport.unitPrefactorSamples ComplexPhase.nameF (data N tpos tneg den) := by
  refine .allI ?_
  have hs : Γ.map Fm.shift ⊢[PRAAx] source (Syn.shift N) (Syn.shift den) := by
    simpa [Fm.shift, Syn.shift] using h.shift
  simpa only [GaussianNamedUnitPrefactorTransport.unitPrefactorSamples, ComplexPhase.sample, Syn.shift, ComplexPhase.subst_data,
    PTm.subst_num, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using
    Prf.andI (ComplexPhase.sample_canonical (var 0) (Syn.shift N) (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den))
      (ComplexPhaseMagnitude.sample_bound (var 0) (Syn.shift N) (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den) hs)

/-- Transfer an envelope on the difference of two compiled exponents to their literal phases. -/
theorem sample_of_difference_envelope_unit (p q N tpos tneg den M spos sneg sden A B C : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] source M sden) (hB : Γ ⊢[PRAAx] le one B)
    (hAB : Γ ⊢[PRAAx] le A B)
    (he : Γ ⊢[PRAAx] GaussianFastValueCut.rawEnvelope exponentDifferenceF
      (exponentDifferenceData N tpos tneg den M spos sneg sden) A B C) : Γ ⊢[PRAAx]
    distanceBounded (sample p N tpos tneg den) (sample q M spos sneg sden)
      (num 3*A*unit p*unit q+B*(unit p+unit q)) (B*unit p*unit q) := by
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
  have product : Γ ⊢[PRAAx] crossEquivalent H (multiplyF H E) x' (multiplyData H E y' u) :=
    cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ exp_product)
      (GaussianGammaAdjacentCutoff.multiply_cross H H G E y' y' v u hH hH
        (GaussianRadiusExponentialName.name_regular _ _ _ hin) small.andE₁ (cross_refl _ _ hH) shrink)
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

/-- A numerical bound on the signed numerator supplies the exact Gaussian coefficient bound. -/
theorem coefficient_bound (tpos tneg den R : PTm n) (hden : Γ ⊢[PRAAx] le one den)
    (habs : Γ ⊢[PRAAx] le (Foundations.GapDecision.zabs (⟨tpos, tneg⟩ : ZT n)) (R*den)) : Γ ⊢[PRAAx]
    bounded (coefficient tpos tneg den) R one := by
  have hn := le_congr (numerator_norm1 tpos tneg).eqSymm (.eqRefl _) habs
  exact GaussianRationalReciprocal.bounded_negative _ _ _ (le_refl one)
    (GaussianGammaEulerHead.fraction_disk _ R den hden
      (le_trans (GaussianL1.normSq_le_norm1_square _) (Common.mul_le_mul hn hn)))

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
