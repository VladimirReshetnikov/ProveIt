import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhaseVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticEvaluator
import IPRADerivations.Analysis.Beta.Endpoints.Upper.GaussianBetaUpperPowerCancellation
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianGeneralCoefficientNames
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds

/-!
# Ordinates of the compiled complex quartic prefix

At a fixed integer index `n`, changing the imaginary argument by at most
`A/B` changes the exponent by at most `n A/B`. Comparing actual internal
logarithm clocks and using the checked exponential perturbation law gives
an explicit disk for each sampled phase. The compiled real weights lie in
the unit disk, so a length-`N` prefix has variation bounded by
`9 N² A/B + N(2⁻ᵖ + 2⁻ᑫ)` when `NA ≤ B`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticOrdinate

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexPhase (coefficient logClock exponentF exponentData sample)
open ComplexPhaseVariation (exponent_query exponentDifferenceF exponentDifferenceData exponentDifference_bound
  sample_of_difference_envelope numerator_norm1)
open ComplexQuarticEvaluator (finiteValue weighted_class_bound)
open GaussianGammaFiniteApproximantName (logF log_regular)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_scale)
open GaussianCoefficientNameBounds (unit unit_positive)

variable {k : Nat} {Γ : List (Fm PTm k)}

private theorem log_bound (p n N : PTm k) (hn : Γ ⊢[PRAAx] le one n) (hN : Γ ⊢[PRAAx] le n N) :
    Γ ⊢[PRAAx] bounded (ap2 logF p n) N one := by
  have gap := le_congr (one_mul (monus n one)).eqSymm (Common.mul_one_right N).eqSymm
    (le_trans (Common.monus_le_self n one) hN)
  have raw := GaussianGaussMultiplicationLogarithm.integer_log_distance_at one n p N one (le_refl one) hn
    (le_refl one) gap
  exact (GaussianReconstructionRoots.distance_zero_iff _ _ _ (le_refl one)).iffMp
    (distance_congr (.eqRefl _) (GaussianBetaUpperPowerCancellation.integer_log_at_one p) (.eqRefl _) (.eqRefl _) raw)

private theorem log_clock_gap (p n tpos tneg den spos sneg sden : PTm k) (hn : Γ ⊢[PRAAx] le one n) :
    Γ ⊢[PRAAx] distanceBounded (ap2 logF (logClock p n tpos tneg den) n)
      (ap2 logF (logClock p n spos sneg sden) n) two (unit p) := by
  let s := logClock p n tpos tneg den
  let t := logClock p n spos sneg sden
  have hs : Γ ⊢[PRAAx] le (unit p) (unit s) := GaussianExponentialReference.unit_monotone (le_add_right _ _)
  have ht : Γ ⊢[PRAAx] le (unit p) (unit t) := GaussianExponentialReference.unit_monotone (le_add_right _ _)
  apply distance_radius_mono _ _ _ _ _ _ (positive_product _ _ (unit_positive s) (unit_positive t)) (unit_positive p) _
    (GaussianNameEquivalence.point_at logF n s t (log_regular n hn))
  exact le_congr (by ipra_ring) (by ipra_ring)
    (add_le_add₂ (mul_le_mul_right (unit t) hs) (mul_le_mul_right (unit s) ht))

private theorem exponent_gap (p n N tpos tneg den spos sneg sden R A B : PTm k)
    (hn : Γ ⊢[PRAAx] le one n) (hnN : Γ ⊢[PRAAx] le n N) (hB : Γ ⊢[PRAAx] le one B)
    (hR : Γ ⊢[PRAAx] bounded (coefficient tpos tneg den) R one)
    (hgap : Γ ⊢[PRAAx] distanceBounded (coefficient tpos tneg den) (coefficient spos sneg sden) A B) :
    Γ ⊢[PRAAx] distanceBounded (ap2 exponentF p (exponentData n tpos tneg den))
      (ap2 exponentF p (exponentData n spos sneg sden)) (N*A*unit p+two*R*B) (B*unit p) := by
  have hp := unit_positive (Γ := Γ) p
  have logs := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm (unit p) B)
    (distance_radius_scale hp hB (log_clock_gap p n tpos tneg den spos sneg sden hn))
  have raw := GaussianNameArithmetic.product_distance _ _ _ _ (two*B) (A*unit p) (B*unit p) R N
    (positive_product _ _ hB hp) logs (distance_radius_scale hB hp hgap) hR
    (log_bound (logClock p n spos sneg sden) n N hn hnN)
  exact distance_congr (exponent_query p n tpos tneg den).eqSymm (exponent_query p n spos sneg sden).eqSymm
    (by ipra_ring) (.eqRefl _) raw

/-- Numerator of the phase variation bound at independent precisions. -/
def phaseBudget (N p q A B : PTm k) : PTm k := num 9*(N*A)*unit p*unit q+B*(unit p+unit q)

ipra_subst phaseBudget [GaussianCoefficientNameBounds.subst_unit]

/-- The literal phase varies by at most `9NA/B + 2⁻ᵖ + 2⁻ᑫ` at index `n ≤ N`. -/
theorem sample_ordinate_error (p q n N tpos tneg den spos sneg sden R A B : PTm k)
    (hn : Γ ⊢[PRAAx] le one n) (hnN : Γ ⊢[PRAAx] le n N)
    (hden : Γ ⊢[PRAAx] le one sden) (hB : Γ ⊢[PRAAx] le one B) (hcut : Γ ⊢[PRAAx] le (N*A) B)
    (hR : Γ ⊢[PRAAx] bounded (coefficient tpos tneg den) R one)
    (hgap : Γ ⊢[PRAAx] distanceBounded (coefficient tpos tneg den) (coefficient spos sneg sden) A B) :
    Γ ⊢[PRAAx] distanceBounded (sample p n tpos tneg den) (sample q n spos sneg sden)
      (phaseBudget N p q A B) (B*unit p*unit q) := by
  apply sample_of_difference_envelope p q n tpos tneg den n spos sneg sden (N*A) B (two*R+num 6)
    hn (.andI hn hden) hB hcut
  refine .allI ?_
  have Rs : Γ.map Fm.shift ⊢[PRAAx] bounded (coefficient (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den))
      (Syn.shift R) one := by
    simpa [Fm.shift,Syn.shift] using hR.shift
  have gap : Γ.map Fm.shift ⊢[PRAAx] distanceBounded
      (coefficient (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den))
      (coefficient (Syn.shift spos) (Syn.shift sneg) (Syn.shift sden)) (Syn.shift A) (Syn.shift B) := by
    simpa [Fm.shift,Syn.shift] using hgap.shift
  simpa only [GaussianFastValueCut.rawEnvelope, Syn.shift, ComplexPhaseVariation.subst_exponentDifferenceData,
    PTm.subst_add, PTm.subst_mul, PTm.subst_num, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using
    exponentDifference_bound (var 0) (Syn.shift n) (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den)
      (Syn.shift n) (Syn.shift spos) (Syn.shift sneg) (Syn.shift sden) (Syn.shift N*Syn.shift A) (Syn.shift B)
      (two*Syn.shift R) (Order.shift_one_le hn) (Order.shift_one_le hn) (Order.shift_one_le hB)
      (exponent_gap (var 0) _ _ _ _ _ _ _ _ _ _ _ (Order.shift_one_le hn) (Order.shift_le hnN)
        (Order.shift_one_le hB) Rs gap)

/-- Absolute difference of the signed ordinate numerators, in a common denominator. -/
def ordinateGap (tpos tneg spos sneg : PTm k) : PTm k :=
  Foundations.GapDecision.zabs (⟨tneg+spos, tpos+sneg⟩ : ZT k)

/-- The signed-numerator gap bounds the rational coefficient distance at a shared denominator. -/
theorem coefficient_ordinate_gap (tpos tneg spos sneg den : PTm k) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] distanceBounded (coefficient tpos tneg den) (coefficient spos sneg den)
      (ordinateGap tpos tneg spos sneg) den := by
  let u := ComplexLogarithmRemainder.neg (ComplexPhase.numerator tpos tneg)
  let v := ComplexLogarithmRemainder.neg (ComplexPhase.numerator spos sneg)
  let w := GaussianRootAlgebra.sub u v
  let z := ComplexPhase.numerator (tneg+spos) (tpos+sneg)
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal w z := by
    apply GaussianRootAlgebra.equal_of_values
    · simp only [w, u, v, z, GaussianRootAlgebra.re_sub, GaussianRootAlgebra.re_neg,
        ComplexPhase.numerator, ComplexLogarithmRemainder.eval_re_code, ZT.toZ_ofNat, Q.mk_zero, map_zero, sub_self, neg_zero]
    · simp only [w, u, v, z, GaussianRootAlgebra.im_sub, GaussianRootAlgebra.im_neg,
        ComplexPhase.numerator, ComplexLogarithmRemainder.eval_im_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
  have e1 : Γ ⊢[PRAAx] GaussianL1.norm1 w ≐ ordinateGap tpos tneg spos sneg :=
    (GaussianL1.norm1_equal e).eqTrans (numerator_norm1 _ _)
  have sq := le_congr (.eqRefl _) (congrMul e1 e1) (GaussianL1.normSq_le_norm1_square w)
  apply (GaussianRationalMetric.bounded_difference_iff _ _ u v den _ den hden hden
    (ComplexPhase.coefficient_represents _ _ _ hden) (ComplexPhase.coefficient_represents _ _ _ hden)).iffMpr
  exact le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left (den*den) sq)

/-- Simultaneous finite comparison of the actual two quartic prefixes with the same real weights. -/
theorem prefix_ordinate_error (N K p q m a b tpos tneg den spos sneg sden R A B : PTm k)
    (hm : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hden : Γ ⊢[PRAAx] le one sden)
    (hB : Γ ⊢[PRAAx] le one B) (hcut : Γ ⊢[PRAAx] le (N*A) B)
    (hR : Γ ⊢[PRAAx] bounded (coefficient tpos tneg den) R one)
    (hgap : Γ ⊢[PRAAx] distanceBounded (coefficient tpos tneg den) (coefficient spos sneg sden) A B) :
    Γ ⊢[PRAAx] distanceBounded (finiteValue N K p m a b tpos tneg den) (finiteValue N K q m a b spos sneg sden)
      (N*phaseBudget N p q A B) (B*unit p*unit q) := by
  have hD : Γ ⊢[PRAAx] le one (B*unit p*unit q) :=
    positive_product _ _ (positive_product _ _ hB (unit_positive p)) (unit_positive q)
  refine GaussianRationalRiemannRefinement.sum_distance ComplexQuarticEvaluator.body ComplexQuarticEvaluator.body
    N _ _ _ _ hD (.allI (.impI ?_))
  have hms := AnalyticNumberTheory.Fermat.prime_shift hm
  rw [qch_shift_P] at hms
  have cut : Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift N*Syn.shift A) (Syn.shift B) := by
    simpa only [Fm.shift, Syn.shift, subst_le, PTm.subst_mul] using hcut.shift
  have Rs : Γ.map Fm.shift ⊢[PRAAx] bounded (coefficient (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den))
      (Syn.shift R) one := by
    simpa [Fm.shift,Syn.shift] using hR.shift
  have gap : Γ.map Fm.shift ⊢[PRAAx] distanceBounded
      (coefficient (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den))
      (coefficient (Syn.shift spos) (Syn.shift sneg) (Syn.shift sden)) (Syn.shift A) (Syn.shift B) := by
    simpa [Fm.shift,Syn.shift] using hgap.shift
  have shiftDen : Syn.shift (B*unit p*unit q) = Syn.shift B*unit (Syn.shift p)*unit (Syn.shift q) := by
    simp only [Syn.shift, PTm.subst_mul, GaussianCoefficientNameBounds.subst_unit]
  have hd : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] le one (Syn.shift (B*unit p*unit q)) :=
    (Order.shift_one_le hD).wk
  rw [shiftDen] at hd
  have hx := sample_ordinate_error (Syn.shift p) (Syn.shift q) (succ (var 0)) (Syn.shift N)
    (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den) (Syn.shift spos) (Syn.shift sneg) (Syn.shift sden)
    (Syn.shift R) (Syn.shift A) (Syn.shift B) (Common.one_le_succ _) Prf.hyp0
    (Order.shift_one_le hden).wk (Order.shift_one_le hB).wk cut.wk Rs.wk gap.wk
  have sumstep := GaussianRationalRoundedPower.multiply_distance_bound _ _ _ _ _ hd
    (weighted_class_bound (Syn.shift K) (Syn.shift a) (Syn.shift b) (succ (var 0)) hms.wk) hx
  have shiftBudget : Syn.shift (phaseBudget N p q A B) =
      phaseBudget (Syn.shift N) (Syn.shift p) (Syn.shift q) (Syn.shift A) (Syn.shift B) := by
    simp only [Syn.shift, subst_phaseBudget]
  simp only [ComplexQuarticEvaluator.shift_data, shiftBudget, shiftDen]
  exact distance_congr (ComplexQuarticEvaluator.body_at _ _ _ _ _ _ _ _ _).eqSymm
    (ComplexQuarticEvaluator.body_at _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _) sumstep

/-- A distance error of `1/D` spends at most half of a center lower margin `2/D`. -/
theorem lower_across_margin (center point D : PTm k) (hD : Γ ⊢[PRAAx] le one D)
    (hcenter : Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower center two D)
    (hclose : Γ ⊢[PRAAx] distanceBounded center point one D) :
    Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower point one D := by
  let c := GaussianRationalL1.rawDen center
  let d := GaussianRationalL1.rawDen point
  let E := c*d
  let u := ComplexLogarithmRemainder.scale d (GaussianRationalL1.rawGaussian center)
  let v := ComplexLogarithmRemainder.scale c (GaussianRationalL1.rawGaussian point)
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ (GaussianRationalL1.raw_den_positive center)
    (GaussianRationalL1.raw_den_positive point)
  have cu := GaussianRationalHorner.represents_rescale center (GaussianRationalL1.rawGaussian center) c d
    (GaussianRationalL1.raw_represents (Γ := Γ) center)
  have pv := GaussianRationalSyntheticDivision.rescale_to point (GaussianRationalL1.rawGaussian point) d c E
    (GaussianRationalL1.raw_represents (Γ := Γ) point) (mul_comm _ _)
  have low := GaussianRationalLowerBounds.lower_to_cleared center u E two D hE hD cu hcenter
  have close := (GaussianRationalMetric.bounded_difference_iff center point u v E one D hE hD cu pv).iffMp hclose
  exact GaussianRationalLowerBounds.lower_from_representation point v E one D hE hD pv
    (le_congr (by ipra_ring) (.eqRefl _) (GaussianGeneralCoefficientNames.native_apart_tail u v E D low
      (le_congr (.eqRefl _) (by ipra_ring) close)))

/-- A checked center lower margin of `2/D` gives a lower margin of `1/D` for
an ordinate displacement whose compiled prefix budget is at most `1/D`. -/
theorem prefix_ordinate_margin (N K p q m a b tpos tneg spos sneg den R D : PTm k)
    (hm : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hden : Γ ⊢[PRAAx] le one den) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] le (Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT k)) (R*den))
    (hcut : Γ ⊢[PRAAx] le (N*ordinateGap tpos tneg spos sneg) den)
    (hpay : Γ ⊢[PRAAx] le (N*phaseBudget N p q (ordinateGap tpos tneg spos sneg) den*D) (den*unit p*unit q))
    (hcenter : Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower (finiteValue N K p m a b tpos tneg den) two D) :
    Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower (finiteValue N K q m a b spos sneg den) one D := by
  have raw := prefix_ordinate_error N K p q m a b tpos tneg den spos sneg den R (ordinateGap tpos tneg spos sneg) den
    hm hden hden hcut (ComplexPhaseVariation.coefficient_bound _ _ _ _ hden hR)
    (coefficient_ordinate_gap _ _ _ _ _ hden)
  have hP := positive_product _ _ (positive_product _ _ hden (unit_positive p)) (unit_positive q)
  exact lower_across_margin _ _ D hD hcenter (distance_radius_mono _ _ _ _ one D hP hD
    (le_congr (.eqRefl _) (one_mul _).eqSymm hpay) raw)

/-- The independent-precision finite prefix comparison is a closed iPRA sentence. -/
theorem prefix_ordinate_error_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 16
    ((Primes.prime (qchP (var 4)) ⋏ (le one (var 12) ⋏ (le one (var 15) ⋏
      (le (var 0*var 14) (var 15) ⋏ (bounded (coefficient (var 7) (var 8) (var 9)) (var 13) one ⋏
        distanceBounded (coefficient (var 7) (var 8) (var 9)) (coefficient (var 10) (var 11) (var 12))
          (var 14) (var 15)))))) ⟶
      distanceBounded (finiteValue (var 0) (var 1) (var 2) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9))
        (finiteValue (var 0) (var 1) (var 3) (var 4) (var 5) (var 6) (var 10) (var 11) (var 12))
        (var 0*phaseBudget (var 0) (var 2) (var 3) (var 14) (var 15)) (var 15*unit (var 2)*unit (var 3))) := by
  refine closeUniv 16 (.impI ?_)
  exact prefix_ordinate_error _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂

/-- The literal signed-numerator margin transfer is a closed iPRA sentence. -/
theorem prefix_ordinate_margin_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 14
    (let gap := ordinateGap (var 7) (var 8) (var 9) (var 10)
    let center := finiteValue (var 0) (var 1) (var 2) (var 4) (var 5) (var 6) (var 7) (var 8) (var 11)
    let point := finiteValue (var 0) (var 1) (var 3) (var 4) (var 5) (var 6) (var 9) (var 10) (var 11)
    (Primes.prime (qchP (var 4)) ⋏ (le one (var 11) ⋏ (le one (var 13) ⋏
      (le (Foundations.GapDecision.zabs (⟨var 7,var 8⟩ : ZT 14)) (var 12*var 11) ⋏
        (le (var 0*gap) (var 11) ⋏
          (le (var 0*phaseBudget (var 0) (var 2) (var 3) gap (var 11)*var 13) (var 11*unit (var 2)*unit (var 3)) ⋏
            GaussianRationalLowerBounds.lower center two (var 13))))))) ⟶
      GaussianRationalLowerBounds.lower point one (var 13)) := by
  refine closeUniv 14 (.impI ?_)
  exact prefix_ordinate_margin _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticOrdinate
