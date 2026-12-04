import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedKernelPolynomialBuffer
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourRootSum

/-! # The original right-edge kernel uses the same finite polynomial -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightKernelAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code oneCode scale eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_scale im_scale)
open GaussianRationalHorner (qmul ofGaussian_canonical ofGaussian_represents canonical_unique represents_congr)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalReciprocal (reciprocal qone_represents_scaled)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_one natScale natScale_congr)
open GaussianCoefficientNameBounds (unit unit_positive)
open ComplexQuarticVariation (weightedPhase weight subst_weight)
open RetainedHorizontalContourGeometry (point kernelDenominator)
open RetainedHorizontalContourKernel (powerSample kernel)
open RetainedKernelDividedDifference (point_plus_one)
open RetainedKernelNumeratorPolynomial (requiredClock)
open RetainedKernelPolynomialBuffer (buffer kernel_against_buffer)
open RetainedRightContourKernelError (phaseBudget)
open LeanProofs.IPRA.Probability.Variance (ad)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem natural_at_one (h : PTm n) :
    Γ ⊢[PRAAx] naturalPoint h ≐ point h one zero zero := by
  let A := scale h oneCode
  let B := code (ZT.ofNat h) (⟨zero,zero⟩ : ZT n)
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal A B := by
    apply equal_of_values
    · rw [re_scale]
      dsimp only [A,B,oneCode]
      rw [eval_re_code,eval_re_code]
      simp only [ZT.toZ_ofNat]
      ipra_simps
      ring
    · rw [im_scale]
      dsimp only [A,B,oneCode]
      rw [eval_im_code,eval_im_code]
      simp only [ZT.toZ,ZT.ofNat]
      ipra_simps
      ring
  exact canonical_unique _ _ B one (ofGaussian_canonical A one (le_refl one)) (ofGaussian_canonical B one (le_refl one))
    (le_refl one) (represents_congr (.eqRefl _) e (.eqRefl _) (ofGaussian_represents A one (le_refl one)))
    (ofGaussian_represents B one (le_refl one))

private theorem exact_root_weight (p S N : PTm n) :
    Γ ⊢[PRAAx] rootWeight p zero S N ≐ unit p := by
  refine rw_unique p zero S N (le_refl _) ?_ (.impI (lt_irrefl _ _ Prf.hyp0))
  have e := (congrMul (.eqRefl (pw (pw two p) S)) (pw_zero (Γ := Γ) N)).eqTrans
    ((Common.mul_one_right _).eqTrans (pw_pow two p S))
  exact le_congr e.eqSymm (.eqRefl _) (le_refl _)

theorem unit_weight_at_right (p S N : PTm n) :
    Γ ⊢[PRAAx] weight p (monus (two*S) (two*S)) S N ≐ qone := by
  let D := unit p
  let t := rootWeight p zero S N
  have flat : Γ ⊢[PRAAx] weight p (monus (two*S) (two*S)) S N ≐ weight p zero S N := by
    ipra_congr (weight (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl p,monus_self (two*S),.eqRefl S,.eqRefl N]
  have equalNum : Γ ⊢[PRAAx] scale t oneCode ≐ scale D oneCode := by
    ipra_congr (scale (var 0) oneCode : PTm 1) with [exact_root_weight p S N]
      using [ComplexLogarithmRemainder.scale,ComplexLogarithmRemainder.oneCode]
  have rep := ofGaussian_represents (Γ := Γ) (scale t oneCode) D (unit_positive p)
  exact flat.eqTrans (canonical_unique _ _ (scale D oneCode) D (ofGaussian_canonical _ _ (unit_positive p))
    qone_canonical (unit_positive p) (represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_of_code equalNum) (.eqRefl _) rep)
    (qone_represents_scaled D))

theorem power_at_right (p S H j N : PTm n) :
    Γ ⊢[PRAAx] powerSample p N (two*S) S j (S*H) ≐
      natScale (pw N (num 3)) (ComplexPhase.sample p N (S*H) j S) := by
  let z := ComplexPhase.sample p N (S*H) j S
  exact natScale_congr (.eqRefl _) ((qmul_congr (unit_weight_at_right p S N) (.eqRefl z)).eqTrans
    ((qmul_commutative qone z).eqTrans (qmul_one_right z (ComplexPhase.sample_canonical _ _ _ _ _))))

/-- On the actual Re = 2 rows the original special right sampler
agrees literally with the horizontal-style polynomial input. -/
theorem kernel_at_right (p y h S H j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] RetainedRightContourRootSum.kernel p y h S H j ≐ kernel p y h (two*S) S j (S*H) := by
  let z := point (two*S) S j (S*H)
  have e : Γ ⊢[PRAAx] RetainedRightContourRootSum.kernelDenominator h S H j ≐ kernelDenominator h (two*S) S j (S*H) :=
    qmul_congr (qmul_congr (natural_at_one h) (.eqRefl z))
      ((qadd_congr (.eqRefl z) (natural_point_one (Γ := Γ))).eqTrans (point_plus_one (two*S) S j (S*H) hS).eqSymm)
  have g : Γ ⊢[PRAAx] reciprocal (RetainedRightContourRootSum.kernelDenominator h S H j) ≐
      reciprocal (kernelDenominator h (two*S) S j (S*H)) := by
    ipra_congr (reciprocal (var 0) : PTm 1) with [e]
  exact qmul_congr (qsub_congr (power_at_right p S H j (y+h)).eqSymm (power_at_right p S H j y).eqSymm) g

/-- Fixed polynomial readback for a literal right-edge kernel row
with the original denominator and signed-height coding. -/
theorem right_against_buffer (p K B V G y h S H j : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hB : Γ ⊢[PRAAx] le (y+h) (unit B)) (hS : Γ ⊢[PRAAx] le one S)
    (hG : Γ ⊢[PRAAx] le (num 3) G)
    (him : Γ ⊢[PRAAx] le (ad (S*H) j) (G*S))
    (hz : Γ ⊢[PRAAx] bounded (point (two*S) S j (S*H)) V one)
    (hK : Γ ⊢[PRAAx] le (requiredClock p B V S) K) :
    Γ ⊢[PRAAx] distanceBounded (RetainedRightContourRootSum.kernel K y h S H j)
      (GaussianRationalHorner.evaluate (buffer p B V G y h) (point (two*S) S j (S*H)))
      (num 83*phaseBudget y h) (unit p) := by
  have low : Γ ⊢[PRAAx] le S (num 4*(two*S)) :=
    le_of_eq_add (d := num 7*S) (by ipra_ring)
  have cap : Γ ⊢[PRAAx] le (two*S+S) (G*S) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right S hG)
  exact distance_congr (kernel_at_right K y h S H j hS).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (kernel_against_buffer p K B V G y h (two*S) S j (S*H) hy hh hB hS low (le_refl _) cap him hz hK)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightKernelAgreement
