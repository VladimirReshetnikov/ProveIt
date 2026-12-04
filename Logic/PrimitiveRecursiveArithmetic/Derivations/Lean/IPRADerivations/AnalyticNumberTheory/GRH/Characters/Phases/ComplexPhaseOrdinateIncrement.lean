import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalHarmonicLogDyadicBound
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhaseMagnitude
import IPRADerivations.Analysis.Exponential.Names.Derivatives.GaussianNamedExponentialTaylorTransport

/-! A first-order estimate for the original Dirichlet phase across one ordinate mesh step. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexPhaseOrdinateIncrement

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexPhase (numerator coefficient coefficient_represents exponentF exponentData exponent_regular
  exponent_input exponent_at logClock nameF data name_regular)
open ComplexLogarithmRemainder (add eval_re_code eval_im_code normSq normSq_code normSq_neg)
open GaussianCoefficientNameBounds (unit)
open GaussianEuclideanDistanceName (pointCN)
open GaussianFastValueCut (recode recode_bound_iff recode_canonical)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaFiniteApproximantName (logF log_regular)
open GaussianGammaEulerShift (constant_sum_cross)
open GaussianNameArithmetic (addF addData multiplyF multiplyData add_fast multiply_fast)
open GaussianNameBounds (U U_positive)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans cross_data_congr)
open GaussianNamedDifferenceQuotientProperness (difference_proper)
open GaussianNamedInverseRate (independentRate)
open GaussianNamedExponentialLinearRate (smallSamples)
open GaussianRationalHorner (qadd qmul qadd_canonical qadd_represents canonical_unique represents_congr)
open GaussianRationalMetric (bounded bounded_of_same_denominator qnegative_canonical)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRootAlgebra (equal_of_values re_add im_add re_neg im_neg)
open NonprincipalHarmonicLogDyadicBound (log_sample_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coefficient_succ (tpos tneg D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qadd (coefficient tpos tneg D) (coefficient one zero D) ≐ coefficient (succ tpos) tneg D := by
  let a := ComplexLogarithmRemainder.neg (numerator tpos tneg)
  let b : PTm n := ComplexLogarithmRemainder.neg (numerator one zero)
  let c := ComplexLogarithmRemainder.neg (numerator (succ tpos) tneg)
  have eq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.add a b) c := by
    apply equal_of_values
    · simp only [a,b,c,numerator,re_add,re_neg,eval_re_code]
      simp [ZT.toZ_ofNat,Q.mk_zero]
    · rw [GaussianRootAlgebra.im_add (Γ := Γ)]
      simp only [a,b,c,numerator,im_neg,eval_im_code]
      simp [ZT.toZ]; ring
  have sum := qadd_represents _ _ _ _ D hD
    (coefficient_represents tpos tneg D hD) (coefficient_represents one zero D hD)
  exact canonical_unique _ _ c D (qadd_canonical _ _) (qnegative_canonical _) hD
    (represents_congr (.eqRefl _) eq (.eqRefl _) sum) (coefficient_represents (succ tpos) tneg D hD)

theorem step_coefficient_bound (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] bounded (coefficient one zero D) one D := by
  have size : Γ ⊢[PRAAx] normSq (ComplexLogarithmRemainder.neg (numerator (one : PTm n) zero)) ≐ one := by
    refine (normSq_neg (Γ := Γ) _).eqTrans ?_
    apply deriveNat
    rw [numerator,normSq_code (Γ := Γ)]
    simp [ZT.toZ,ZT.ofNat]
  exact bounded_of_same_denominator hD (coefficient_represents one zero D hD)
    (le_congr size.eqSymm (by ipra_ring) (le_refl one))

/-- All observations of the actual adjacent-step exponent are bounded
by the same log cap divided by the literal ordinate denominator. -/
theorem step_sample (N D B p : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le N (unit B)) :
    Γ ⊢[PRAAx] bounded (ap2 exponentF p (exponentData N one zero D)) B D ⋏
      GaussianRationalHorner.canonical (ap2 exponentF p (exponentData N one zero D)) := by
  let z := qmul (ComplexPhase.logSample (logClock p N one zero D) N) (coefficient one zero D)
  have b := bounded_product (ComplexPhase.logSample (logClock p N one zero D) N)
    (coefficient one zero D) B one one D (le_refl one) hD
    (log_sample_bounded (logClock p N one zero D) N B hN hB) (step_coefficient_bound D hD)
  have read : Γ ⊢[PRAAx] ap2 exponentF p (exponentData N one zero D) ≐ recode z := exponent_at p N one zero D
  have cap : Γ ⊢[PRAAx] bounded z B D :=
    bound_congr (.eqRefl _) (by ipra_ring) (by ipra_ring) b
  exact .andI (bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) ((recode_bound_iff z B D hD).iffMpr cap))
    (GaussianRationalHorner.canonical_congr read (recode_canonical z))

theorem step_source (N D B : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le N (unit B)) (hBD : Γ ⊢[PRAAx] le B D) :
    Γ ⊢[PRAAx] GaussianNamedExponentialLinearRate.source exponentF (exponentData N one zero D) B D := by
  refine .andI hD (.andI hBD (.andI (exponent_regular N one zero D hN) (.allI ?_)))
  let s (t : PTm n) := Syn.shift t
  have upper : Γ.map Fm.shift ⊢[PRAAx] le (s N) (unit (s B)) := by
    simpa only [s,Fm.shift,Syn.shift,subst_le,GaussianCoefficientNameBounds.subst_unit] using hB.shift
  have cap := step_sample (s N) (s D) (s B) (var 0) (Order.shift_one_le hN) (Order.shift_one_le hD) upper
  simpa only [smallSamples,s,Syn.shift,ComplexPhase.subst_exponentData,one,PTm.subst_succ,PTm.subst_zero] using cap

/-- The original sampled exponent at the next ordinate is the sum of
the original base exponent and the same literal harmonic-log step. -/
theorem exponent_succ (N tpos tneg D : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] crossEquivalent (addF exponentF exponentF) exponentF
      (addData (exponentData N tpos tneg D) (exponentData N one zero D)) (exponentData N (succ tpos) tneg D) := by
  let a := coefficient tpos tneg D
  let b := coefficient one zero D
  let c := coefficient (succ tpos) tneg D
  let x := multiplyData logF constantF N (qadd a b)
  let y := exponentData N (succ tpos) tneg D
  have h := log_regular N hN
  have ha := constant_regular (Γ := Γ) a
  have hb := constant_regular (Γ := Γ) b
  have distribution := GaussianNameRingLaws.distributive logF constantF constantF N a b h ha hb
  have aSum := GaussianGammaAdjacentCutoff.multiply_cross logF logF (addF constantF constantF) constantF
    N N (addData a b) (qadd a b) h h (add_fast constantF constantF a b ha hb)
    (constant_regular (qadd a b)) (cross_refl logF N h) (constant_sum_cross a b)
  have moved : Γ ⊢[PRAAx] x ≐ y := by
    change Γ ⊢[PRAAx] x ≐ multiplyData logF constantF N c
    ipra_congr (multiplyData logF constantF (var 0) (var 1) : PTm 2)
      with [.eqRefl N,coefficient_succ tpos tneg D hD]
  exact cross_data_congr _ _ _ _ _ _ (.eqRefl _) moved
    (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ distribution) aSum)

/-- The first-order phase increment uses the original two phase names
and the actual exponent step, with a squared mesh-denominator rate. -/
theorem phase_succ_rate (N tpos tneg D B : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le N (unit B)) (hBD : Γ ⊢[PRAAx] le B D) :
    let z := data N tpos tneg D
    let z' := data N (succ tpos) tneg D
    let v := exponentData N one zero D
    Γ ⊢[PRAAx] independentRate (GaussianNamedDifference.nameF nameF nameF) (multiplyF nameF exponentF)
      (GaussianNamedDifference.data z' z) (multiplyData nameF exponentF z v) (num 8*(B*B)) (D*D) := by
  intro z z' v
  let f := exponentF
  let x := exponentData N tpos tneg D
  let R := ComplexPhase.radius N tpos tneg D
  let R' := ComplexPhase.radius N (succ tpos) tneg D
  let E := nameF
  let S := GaussianExponentialAddition.sumF f f
  let y := GaussianExponentialAddition.sumData R x v
  let W := multiplyF E f
  let d := multiplyData E f z v
  let DD := D*D
  let A := GaussianNamedExponentialShiftDerivative.coefficient f R x B
  have hR := U_positive (Γ := Γ) f x
  have hDD := GaussianRationalHorner.positive_product D D hD hD
  have hx := exponent_input N tpos tneg D hN
  have hx' := exponent_input N (succ tpos) tneg D hN
  have hv := step_source N D B hN hD hB hBD
  have hg := GaussianNamedExponentialLinearRate.unit_input f v B D hv
  have hvR := GaussianExponentialRadiusIndependence.input_widen f one R v hg hR
  have sumInput := GaussianExponentialReference.add_input f f R x v hx hvR
  have added := exponent_succ N tpos tneg D hN hD
  have e : Γ ⊢[PRAAx] crossEquivalent S E y z' :=
    GaussianExponentialRadiusIndependence.independent_radii_proper (addF f f) f (R+R) R'
      (addData x v) (exponentData N (succ tpos) tneg D) sumInput hx' added
  have hS : Γ ⊢[PRAAx] pointCN S y :=
    GaussianRadiusExponentialName.name_regular (addF f f) (R+R) (addData x v) sumInput
  have hz := name_regular N tpos tneg D hN
  have hz' := name_regular N (succ tpos) tneg D hN
  let F := GaussianNamedExponentialShiftDerivative.incrementF f f
  let V := GaussianNamedDifference.nameF E E
  let u := GaussianNamedExponentialShiftDerivative.incrementData R x v
  let u' := GaussianNamedDifference.data z' z
  have moved : Γ ⊢[PRAAx] crossEquivalent V F u' u :=
    cross_symm _ _ _ _ (difference_proper S E E E y z' z z hS hz' hz hz e (cross_refl E z hz))
  have target : Γ ⊢[PRAAx] pointCN W d := multiply_fast E f z v hz hg.andE₁
  have raw := GaussianNamedExponentialShiftDerivative.independent_rate f f R x v B D hR hx hv
  have small := ComplexPhaseMagnitude.sample_bound_three zero N tpos tneg D (.andI hN hD)
  have cap : Γ ⊢[PRAAx] le (U E z) (num 8) :=
    le_congr (.eqRefl _) (by ipra_ring) (GaussianNamedExponentialTaylorTransport.radius_from_sample E z (num 3) small)
  have pay : Γ ⊢[PRAAx] le (A*DD) ((num 8*(B*B))*DD) :=
    mul_le_mul_right DD (mul_le_mul_right (B*B) cap)
  have full := GaussianNamedRateRadius.weaken F W u d A DD (num 8*(B*B)) DD hDD hDD pay raw
  exact GaussianNamedRateTransport.transport F W V W u d u' d (num 8*(B*B)) DD hDD full moved (cross_refl W d target)

/-- The linear term uses the original harmonic logarithm and the exact
signed imaginary inverse mesh factor. -/
theorem step_linear_term (N tpos tneg D : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let z := data N tpos tneg D
    let c := coefficient one zero D
    let v := exponentData N one zero D
    let d := multiplyData nameF logF z N
    Γ ⊢[PRAAx] crossEquivalent (multiplyF nameF exponentF) (multiplyF (multiplyF nameF logF) constantF)
      (multiplyData nameF exponentF z v) (multiplyData (multiplyF nameF logF) constantF d c) := by
  intro z c v d
  exact cross_symm _ _ _ _ (GaussianNameRingLaws.multiply_associative nameF logF constantF z N c
    (name_regular N tpos tneg D hN) (log_regular N hN) (constant_regular c))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexPhaseOrdinateIncrement
