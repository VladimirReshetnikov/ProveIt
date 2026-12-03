import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialAddition
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameConjugation
import IPRADerivations.Analysis.Gamma.EulerProducts.CanonicalProducts.GaussianGammaCanonicalExponent
import IPRADerivations.Analysis.Trigonometry.Arctangent.Cayley.Coordinates.GaussianArctangentCayleyValues

/-!
# Exact constants under named exponentiation and doubling

The named exponential of a doubled argument is the square of its
original exponential. The proof specializes to exact Gaussian
rational constants with no dependence on an arctangent name.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.GaussianExponentialConstantPowers

open_ipra
open ComplexLogarithmRemainder (code eval_re_code eval_im_code)
open GaussianArctangentCayleyValues (imaginaryCode imaginaryPoint)
open GaussianExponentialAddition (exponential_add_cross)
open GaussianExponentialReference (add_input recode_fixed)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNameArithmetic (addF addData multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm cross_to_diagonal)
open GaussianRationalHorner (ofGaussian ofGaussian_represents qmul qmul_canonical qmul_represents represents_congr)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRadiusExponentialName (input nameF data name_regular)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def minusOneCode : PTm n := code (ZT.ofNat zero-ZT.ofNat one) (ZT.ofNat zero)
def minusOne : PTm n := ofGaussian minusOneCode one

theorem square_gaussian_point (a b : PTm n)
    (he : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.mul a a) b) :
    Γ ⊢[PRAAx] qmul (ofGaussian a one) (ofGaussian a one) ≐ ofGaussian b one := by
  have hr := ofGaussian_represents (Γ := Γ) a one (le_refl one)
  have hs := qmul_represents _ _ a a one one (le_refl _) (le_refl _) hr hr
  exact GaussianRationalHorner.cleared_input_exact _ _ one (qmul_canonical _ _) (le_refl one)
    (represents_congr (.eqRefl _) he (one_mul one) hs)

theorem imaginary_square : Γ ⊢[PRAAx] qmul (imaginaryPoint : PTm n) imaginaryPoint ≐ minusOne := by
  apply square_gaussian_point
  apply GaussianRootAlgebra.equal_of_values <;>
    simp only [imaginaryCode,minusOneCode,GaussianRootAlgebra.re_mul,GaussianRootAlgebra.im_mul,
      eval_re_code,eval_im_code,ZT.toZ_sub,ZT.toZ_ofNat] <;>
    ipra_simps <;> ring

theorem negative_one_square : Γ ⊢[PRAAx] qmul (minusOne : PTm n) minusOne ≐ qone := by
  apply square_gaussian_point
  apply GaussianRootAlgebra.equal_of_values <;>
    simp only [minusOneCode,GaussianRootAlgebra.re_mul,GaussianRootAlgebra.im_mul,GaussianRootAlgebra.re_one,
      GaussianRootAlgebra.im_one,eval_re_code,eval_im_code,ZT.toZ_sub,ZT.toZ_ofNat] <;>
    ipra_simps <;> ring

theorem constant_product (a b : PTm n) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF constantF constantF) constantF
      (multiplyData constantF constantF a b) (qmul a b) := by
  have ha := constant_regular (Γ := Γ) a
  have hb := constant_regular (Γ := Γ) b
  apply GaussianNameConjugation.equal_samples_cross _ _ _ _
    (GaussianNameArithmetic.multiply_fast _ _ _ _ ha hb) (constant_regular _)
  refine .allI ?_
  let x := Syn.shift a
  let y := Syn.shift b
  let p : PTm (n+1) := var 0
  have e : Γ.map Fm.shift ⊢[PRAAx]
      ap2 (multiplyF constantF constantF) p (multiplyData constantF constantF x y) ≐ qmul x y :=
    (GaussianNameArithmetic.multiply_at _ _ _ _ _).eqTrans
      ((GaussianNameArithmetic.recode_congr (qmul_congr (constant_at _ _) (constant_at _ _))).eqTrans
        (recode_fixed _ (qmul_canonical _ _)))
  simpa only [GaussianNameConjugation.pointwiseEqual,Syn.shift,
    GaussianNameArithmetic.subst_multiplyData,GaussianRationalHorner.subst_qmul,x,y,p] using
    e.eqTrans (constant_at p (qmul x y)).eqSymm

theorem constant_cross_congr (a b : PTm n) (he : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] crossEquivalent constantF constantF a b := by
  apply GaussianNameConjugation.equal_samples_cross _ _ _ _ (constant_regular _) (constant_regular _)
  refine .allI ?_
  have hs : Γ.map Fm.shift ⊢[PRAAx] Syn.shift a ≐ Syn.shift b := by
    simpa only [Fm.shift,Fm.subst_eq,Syn.shift] using he.shift
  exact (constant_at _ _).eqTrans (hs.eqTrans (constant_at _ _).eqSymm)

theorem double_exponential_constant (f : PR 2) (R z a b : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hf : Γ ⊢[PRAAx] input f R z)
    (he : Γ ⊢[PRAAx] crossEquivalent (nameF f) constantF (data R z) a)
    (hs : Γ ⊢[PRAAx] qmul a a ≐ b) :
    Γ ⊢[PRAAx] crossEquivalent (nameF (addF f f)) constantF (data (R+R) (addData z z)) b := by
  have hr := name_regular f R z hf
  have ha := constant_regular (Γ := Γ) a
  have hd := cross_to_diagonal _ _ _ _ he
  have prod := GaussianNameArithmetic.multiply_equivalent _ _ _ _ _ _ _ _ hr ha hr ha hd hd
  have exp := cross_symm _ _ _ _ (exponential_add_cross f f R z z hR hf hf)
  have joined := cross_trans _ _ _ _ _ _ exp prod
  have c := cross_trans _ _ _ _ _ _ joined (constant_product a a)
  exact cross_trans _ _ _ _ _ _ c (constant_cross_congr _ _ hs)

end LeanProofs.IPRA.Analysis.GaussianExponentialConstantPowers
