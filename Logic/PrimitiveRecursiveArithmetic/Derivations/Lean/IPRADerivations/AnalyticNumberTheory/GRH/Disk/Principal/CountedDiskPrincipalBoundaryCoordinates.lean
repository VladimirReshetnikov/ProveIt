import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalBoundaryGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalBoundaryObservation
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawWeightDefect

/-! Read the computed Gaussian chart point into the real and imaginary
parameters of the literal principal raw evaluator. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalBoundaryCoordinates

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open ComplexLogarithmRemainder (re im normSq eval_re_code eval_im_code scale)
open CountedDiskPrincipalBoundaryGeometry (chart_query_radius pole_multiplier_bound)
open CountedDiskPrincipalBoundaryObservation (from_paid_raw)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianDominantPairAlgebra (radius_represents radiusNumerator)
open GaussianRationalHorner
  (canonical canonical_unique qadd_canonical qadd_represents ofGaussian_represents represents_congr represents_rescale)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalMetric (bounded bounded_iff distanceBounded qsub_canonical qsub_represents)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRootAlgebra (equal_of_values equal_refl re_add im_add re_sub im_sub re_scale im_scale)
open PrincipalMeanFreeTable (natural_radius)
open GeneratedVertexNormSamples (principalValue)
open PrincipalRawWeightDefect (chart_coordinate)
open PrincipalTaylorPrescribedAgreement (sample)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RawCharacterNamedRationalPower (weightCoordinate)
open RawCharacterWeightedPhaseAgreement (coordinate displacement ordinate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def realNumerator (A z : PTm n) : PTm n :=
  monus (A*rawDen z+(re (rawGaussian z)).pos) (re (rawGaussian z)).neg

def imaginaryPositive (z : PTm n) : PTm n := (im (rawGaussian z)).pos
def imaginaryNegative (z : PTm n) : PTm n := (im (rawGaussian z)).neg

/-- Recover the nonnegative physical real numerator from a centered
radius at most A - 1/d, at the original raw denominator. -/
theorem real_from_radius (A d z : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hd : Γ ⊢[PRAAx] le one d)
    (hz : Γ ⊢[PRAAx] bounded z (monus (d*A) one) d) :
    let E := rawDen z
    let a := realNumerator A z
    let x := re (rawGaussian z)
    Γ ⊢[PRAAx] le one E ⋏ le E (d*a) ⋏ (A*E+x.pos ≐ x.neg+a) := by
  intro E a
  let G := rawGaussian z
  let R := monus (d*A) one
  let P := (re G).pos
  let N := (re G).neg
  let x := ad P N
  have hE : Γ ⊢[PRAAx] le one E := raw_den_positive z
  have raw := (bounded_iff z G E R d hE hd (raw_represents z)).iffMp hz
  have hx : Γ ⊢[PRAAx] le (d*x) (R*E) := by
    apply Common.le_of_sq_le
    have norm : Γ ⊢[PRAAx] le (x*x) (normSq G) := le_add_right _ _
    exact le_congr (by ipra_ring) (by ipra_ring)
      (le_trans (mul_le_mul_left (d*d) norm) raw)
  have hR : Γ ⊢[PRAAx] d*A ≐ one+R :=
    eq_add_of_le (Common.one_le_mul _ _ hd hA)
  have hsum : Γ ⊢[PRAAx] le (d*x+E) (d*(A*E)) := by
    have e := natEq hR
    ipra_le sl hx using
      linear_combination 𝔞 E*e
  have hn : Γ ⊢[PRAAx] le N (P+x) :=
    le_trans (Common.le_add_monus N P) (add_le_add_left P (le_add_left _ _))
  have htotal : Γ ⊢[PRAAx] le (d*N+E) (d*(A*E+P)) := by
    ipra_le 𝔞 d*sl hn + sl hsum
  have hnp : Γ ⊢[PRAAx] le N (A*E+P) :=
    le_of_lt (Order.lt_of_mul_add_le_mul hE htotal)
  have haEq : Γ ⊢[PRAAx] A*E+P ≐ N+a := eq_add_of_le hnp
  have ha : Γ ⊢[PRAAx] le E (d*a) := by
    have e := natEq haEq
    ipra_le sl htotal using
      linear_combination -𝔞 d*e
  exact .andI hE (.andI ha haEq)

/-- An exact rational code at the centered radius (A-1/16) gives
a positive real raw numerator at least one sixteenth of its denominator. -/
theorem read_from_radius (A z : PTm n) (hA : Γ ⊢[PRAAx] le one A) (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (monus (num 16*A) one) (num 16)) :
    let E := rawDen z
    let a := realNumerator A z
    Γ ⊢[PRAAx] le one E ⋏ le E (num 16*a) ⋏
      displacement A a E (imaginaryPositive z) (imaginaryNegative z) E ≐ z := by
  intro E a
  let G := rawGaussian z
  let tpos := imaginaryPositive z
  let tneg := imaginaryNegative z
  have read := real_from_radius A (num 16) z hA (Common.one_le_succ (num 15)) hz
  have hE := read.andE₁
  have ha := read.andE₂.andE₁
  have haEq := read.andE₂.andE₂
  let C := coordinate a E tpos tneg E
  let D := ComplexLogarithmRemainder.add (radiusNumerator a) (ComplexPhase.numerator tpos tneg)
  let U := scale E (radiusNumerator A)
  have hC := qadd_represents (weightCoordinate a E) (ordinate tpos tneg E) _ _ E hE
    (radius_represents a E hE) (ofGaussian_represents (ComplexPhase.numerator tpos tneg) E hE)
  have hU : Γ ⊢[PRAAx] GaussianRationalHorner.represents (naturalPoint A) U E :=
    represents_congr (natural_radius A).eqSymm (equal_refl _) (one_mul _)
      (represents_rescale _ _ _ _ (radius_represents A one (le_refl one)))
  have hread : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (GaussianRootAlgebra.sub D U) G := by
    apply equal_of_values
    · rw [re_sub,re_add,re_scale]
      dsimp only [D,U,radiusNumerator,ComplexPhase.numerator]
      rw [eval_re_code,eval_re_code,eval_re_code]
      have e := natEq haEq
      simp only [ZT.toZ,ZT.ofNat]
      ipra_simps
      linear_combination -e
    · rw [im_sub,im_add,im_scale]
      dsimp only [D,U,radiusNumerator,ComplexPhase.numerator]
      rw [eval_im_code,eval_im_code,eval_im_code]
      simp only [tpos,tneg,imaginaryPositive,imaginaryNegative,G,ZT.toZ,ZT.ofNat]
      ipra_simps
      ring
  exact .andI hE (.andI ha (canonical_unique _ _ G E (qsub_canonical C _) hc hE
    (represents_congr (.eqRefl _) hread (.eqRefl _) (qsub_represents C (naturalPoint A) D U E hE hC hU))
    (raw_represents z)))

/-- The actual Gaussian report circle reads into the positive real and
signed imaginary arguments of the raw principal observation. -/
theorem chart_readback (J S H j w : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one) :
    let z := chartPoint (vertexCenter J S H j) w
    let E := rawDen z
    let a := realNumerator (anchor J) z
    Γ ⊢[PRAAx] le one E ⋏ le E (num 16*a) ⋏
      centeredQuery J a E (imaginaryPositive z) (imaginaryNegative z) E ≐ z :=
  read_from_radius (anchor J) _ (QuarticTaylorBudgets.anchor_positive J)
    (qadd_canonical _ _) (chart_query_radius J S H j w hS hH hj hw)

/-- The extracted arguments read the raw observation at the actual
Gaussian report circle, with its original paid cutoff and clock. -/
theorem chart_observation (q J L S H j w : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one) :
    let z := chartPoint (vertexCenter J S H j) w
    let E := rawDen z
    let a := realNumerator (anchor J) z
    let tpos := imaginaryPositive z
    let tneg := imaginaryNegative z
    Γ ⊢[PRAAx] distanceBounded (sample q J L zero a E tpos tneg E (centeredQuery J a E tpos tneg E))
      (principalValue q J (prescribedStage q J L) z) one one := by
  intro z E a tpos tneg
  have read := chart_readback J S H j w hS hH hj hw
  exact from_paid_raw q J L S H j w a E tpos tneg E hq hL hS hH hj hw
    read.andE₁ read.andE₁ read.andE₂.andE₂

/-- The same extracted physical argument is bounded in report height. -/
theorem coordinate_bound (J S H j w : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one) :
    let z := chartPoint (vertexCenter J S H j) w
    let E := rawDen z
    let a := realNumerator (anchor J) z
    Γ ⊢[PRAAx] bounded (coordinate a E (imaginaryPositive z) (imaginaryNegative z) E) (H+num 4) one := by
  intro z E a
  have read := chart_readback J S H j w hS hH hj hw
  have e := chart_coordinate (anchor J) a E (imaginaryPositive z) (imaginaryNegative z) E z
    (QuarticTaylorBudgets.anchor_positive J) read.andE₂.andE₂.eqSymm
  exact bound_congr e (by ipra_ring) (.eqRefl _)
    (bounded_sum_one (pole_multiplier_bound J S H j w hS hj hw)
      GaussianRationalReciprocal.qone_bounded)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalBoundaryCoordinates
