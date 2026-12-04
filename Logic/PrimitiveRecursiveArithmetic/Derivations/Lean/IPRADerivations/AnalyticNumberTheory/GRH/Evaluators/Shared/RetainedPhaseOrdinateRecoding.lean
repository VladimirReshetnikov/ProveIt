import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhase
import IPRADerivations.Analysis.Polynomials.Translation.GaussianInverseBinomialRows

/-! Proportional ordinate recoding leaves the exact canonical phase
input and all of its primitive-recursive observations unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPhaseOrdinateRecoding

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (scale eval_re_code eval_im_code)
open GaussianRootAlgebra (equal equal_of_values re_scale im_scale)
open GaussianRationalHorner (ofGaussian ofGaussian_represents ofGaussian_canonical represents_congr
  canonical_unique positive_product)
open GaussianRationalSyntheticDivision (rescale_to)
open GaussianInverseBinomialRows (negative_congr)
open GaussianNameArithmetic (multiplyData subst_multiplyData)
open GaussianGammaCanonicalExponent (constantF)
open GaussianGammaFiniteApproximantName (logF logExponentData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem numerator_scaled (tpos tneg m : PTm n) :
    Γ ⊢[PRAAx] equal (scale m (ComplexPhase.numerator tpos tneg))
      (ComplexPhase.numerator (tpos*m) (tneg*m)) := by
  apply equal_of_values
  · rw [re_scale]
    simp [ComplexPhase.numerator,eval_re_code,ZT.toZ_ofNat,IPRA.Q.mk_zero]
  · rw [im_scale]
    simp only [ComplexPhase.numerator,eval_im_code]
    simp only [ZT.toZ,IPRA.Q.mk_mul,map_mul]
    ring

/-- The two proportional ordinate codes give the same canonical
Gaussian coefficient, not merely the same standard readback. -/
theorem coefficient_scaled (tpos tneg D m : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] ComplexPhase.coefficient tpos tneg D ≐
      ComplexPhase.coefficient (tpos*m) (tneg*m) (D*m) := by
  let a := ComplexPhase.numerator tpos tneg
  let b := ComplexPhase.numerator (tpos*m) (tneg*m)
  let E := D*m
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ hD hm
  have source : Γ ⊢[PRAAx] GaussianRationalHorner.represents (ofGaussian a D) b E :=
    represents_congr (.eqRefl _) (numerator_scaled tpos tneg m) (.eqRefl _)
      (rescale_to (ofGaussian a D) a D m E (ofGaussian_represents a D hD) (.eqRefl _))
  exact negative_congr (canonical_unique (ofGaussian a D) (ofGaussian b E) b E
    (ofGaussian_canonical _ _ hD) (ofGaussian_canonical _ _ hE) hE source (ofGaussian_represents b E hE))

theorem exponent_data_scaled (N tpos tneg D m : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] ComplexPhase.exponentData N tpos tneg D ≐
      ComplexPhase.exponentData N (tpos*m) (tneg*m) (D*m) := by
  change Γ ⊢[PRAAx] multiplyData logF constantF N (ComplexPhase.coefficient tpos tneg D) ≐
    multiplyData logF constantF N (ComplexPhase.coefficient (tpos*m) (tneg*m) (D*m))
  ipra_congr (multiplyData logF constantF (var 0) (var 1) : PTm 2)
    with [.eqRefl _,coefficient_scaled tpos tneg D m hD hm] using [subst_multiplyData]

/-- Both the chosen radius and the exponent program data agree exactly
after the proportional recoding. -/
theorem data_scaled (N tpos tneg D m : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] ComplexPhase.data N tpos tneg D ≐
      ComplexPhase.data N (tpos*m) (tneg*m) (D*m) := by
  have input := exponent_data_scaled N tpos tneg D m hD hm
  have radius : Γ ⊢[PRAAx] ComplexPhase.radius N tpos tneg D ≐
      ComplexPhase.radius N (tpos*m) (tneg*m) (D*m) := by
    unfold ComplexPhase.radius
    ipra_congr (GaussianNameBounds.U ComplexPhase.exponentF (var 0) : PTm 1) with [input]
  exact congrPairT radius input

/-- Proportional ordinate recoding preserves the exact phase sample at
the same original precision. -/
theorem sample_scaled (p N tpos tneg D m : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] ComplexPhase.sample p N tpos tneg D ≐
      ComplexPhase.sample p N (tpos*m) (tneg*m) (D*m) :=
  congrAp2 ComplexPhase.nameF (.eqRefl _) (data_scaled N tpos tneg D m hD hm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPhaseOrdinateRecoding
