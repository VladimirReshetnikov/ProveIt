import IPRADerivations.Analysis.Trigonometry.Arctangent.PartialSums.GaussianArctangentFinitePrefix
import IPRADerivations.Analysis.Trigonometry.Arctangent.Cayley.FiniteTelescopes.GaussianArctangentCayleyStep
import IPRADerivations.Analysis.Gamma.HalfInteger.SquareRoots.GaussianGammaHalfPiName

/-!
# Exact prefixes of the original arctangent quadrature

The prefix is formed from the original factorial-cleared Basel quadrature.
Its increment is the term used in the conjugate Cayley step. Its full
value at the original mesh is the original π observation times (i/2).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianArctangentExponentialPrefix

open_ipra
open BaselQuadrature (Qb uq inst_Qb)
open GaussianRationalPolynomialExponential (factorial_positive)
open Products (fact)
open GaussianArctangentCayleyStep (increment incrementCode)
open GaussianArctangentCayleyValues (denominator denominator_positive imaginaryCode)
open GaussianGammaHalfPiName (meshAt clearing)
open ComplexLogarithmRemainder (scale zeroCode oneCode normSq normSq_eval eval_re_code eval_im_code)
open GaussianRationalHorner (qzero qadd qmul ofGaussian ofGaussian_canonical ofGaussian_represents
  canonical_unique qadd_canonical qadd_represents qmul_canonical qmul_represents represents_congr
  represents_rescale positive_product)
open GaussianRationalMetric (bounded bounded_of_cleared)
open GaussianRootAlgebra (equal equal_of_values equal_refl re_add im_add re_mul im_mul
  re_scale im_scale re_zero im_zero re_one im_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Foundations.FiniteHausdorff (sum_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem original_mesh_source (p : PTm n) : Γ ⊢[PRAAx] source (meshAt p) (clearing p) :=
  .andI (zero_lt_succ _) (le_refl _)

theorem at_pi_observation (p x : PTm n) : Γ ⊢[PRAAx]
    prefixValue (meshAt p) (meshAt p) (clearing p) ≐ qmul halfI (ap2 GaussianGammaHalfPiName.nameF p x) := by
  let M := meshAt p
  let L := clearing p
  let a := scale (two*total M M L) imaginaryCode
  let b := scale (num 4*total M M L) oneCode
  let pi := GaussianGammaHalfPiName.observation p
  have hF := factorial_positive (Γ := Γ) L
  have ht : Γ ⊢[PRAAx] le one two := zero_lt_succ one
  have hD := positive_product two (fact L) ht hF
  have lhs := represents_rescale (prefixValue M M L) a (fact L) two (ofGaussian_represents _ _ hF)
  have rhs := qmul_represents halfI pi imaginaryCode b two (fact L) ht hF
    (ofGaussian_represents _ _ ht) (ofGaussian_represents _ _ hF)
  have eq : Γ ⊢[PRAAx] equal (scale two a) (ComplexLogarithmRemainder.mul imaginaryCode b) := by
    apply equal_of_values <;>
      simp only [a,b,re_scale,im_scale,re_mul,im_mul,imaginaryCode,eval_re_code,eval_im_code,
        ZT.toZ_ofNat,re_one,im_one] <;> ipra_simps <;> ring
  exact (canonical_unique _ (qmul halfI pi) _ (two*fact L) (ofGaussian_canonical _ _ hF)
    (qmul_canonical _ _) hD (represents_congr (.eqRefl _) eq (mul_comm _ _) lhs) rhs).eqTrans
    (qmul_congr (.eqRefl _) (GaussianGammaHalfPiName.sample_at p x).eqSymm)

theorem actual_original_arctangent_exponential_mesh_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
      (prefixValue (meshAt (var 0)) (meshAt (var 0)) (clearing (var 0)) ≐
        qmul halfI (ap2 GaussianGammaHalfPiName.nameF (var 0) (var 1))) :=
  closeUniv 2 (at_pi_observation _ _)

end LeanProofs.IPRA.Analysis.GaussianArctangentExponentialPrefix
