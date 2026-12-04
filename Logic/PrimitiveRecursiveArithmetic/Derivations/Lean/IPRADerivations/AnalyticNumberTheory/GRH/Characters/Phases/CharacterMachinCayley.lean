import IPRADerivations.Analysis.Trigonometry.Arctangent.Cayley.Coordinates.GaussianArctangentCayleyValues

/-!
# The exact Cayley identity for the Machin formula

Four Cayley factors at 1/5 equal the factor at 1/239 times the positive
imaginary unit. The calculation uses the Gaussian rational numerators
of the original arctangent Cayley samples.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.CharacterMachinCayley

open_ipra
open ComplexLogarithmRemainder (mul scale eval_re_code eval_im_code)
open GaussianArctangentCayleyValues (value numerator denominator imaginaryPoint imaginaryCode
  denominator_positive right_endpoint)
open GaussianRationalHorner (qmul qmul_canonical qmul_represents ofGaussian_represents positive_product
  canonical_unique represents_rescale represents_congr)
open GaussianRootAlgebra (equal equal_of_values re_mul im_mul re_scale im_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem one_le_five : Γ ⊢[PRAAx] le one (num 5) := by ipra_le 4
private theorem one_le_239 : Γ ⊢[PRAAx] le one (num 239) := by ipra_le 238

/-- The object-level identity uses the literal rational Cayley value at every endpoint. -/
theorem machin_cayley :
    Γ ⊢[PRAAx]
      qmul (qmul (value (num 5 : PTm n) one) (value (num 5) one))
        (qmul (value (num 5) one) (value (num 5) one)) ≐
      qmul (value (num 239) one) (value one one) := by
  let a := numerator (num 5 : PTm n) one
  let b := numerator (num 239 : PTm n) one
  let d := denominator (num 5 : PTm n) one
  let e := denominator (num 239 : PTm n) one
  let u := value (num 5 : PTm n) one
  let v := value (num 239 : PTm n) one
  let u2 := qmul u u
  have hd := denominator_positive (num 5) one (Γ := Γ) one_le_five
  have he := denominator_positive (num 239) one (Γ := Γ) one_le_239
  have hd2 : Γ ⊢[PRAAx] le one (d*d) := positive_product d d hd hd
  have hd4 := positive_product (d*d) (d*d) hd2 hd2
  have hu := ofGaussian_represents a d hd
  have hv := ofGaussian_represents b e he
  have hu2 := qmul_represents u u a a d d hd hd hu hu
  have hu4 := qmul_represents u2 u2 (mul a a) (mul a a) (d*d) (d*d) hd2 hd2 hu2 hu2
  have hvi := qmul_represents v imaginaryPoint b imaginaryCode e one he (le_refl one)
    hv (ofGaussian_represents imaginaryCode one (le_refl one))
  have hscale : Γ ⊢[PRAAx] equal (scale (num 8) (mul b imaginaryCode)) (mul (mul a a) (mul a a)) := by
    dsimp only [a,b]
    apply equal_of_values <;>
      simp only [numerator,imaginaryCode,eval_re_code,eval_im_code,ZT.toZ_sub,ZT.toZ_ofNat,
        re_mul,im_mul,re_scale,im_scale] <;>
      ipra_simps <;> ring
  have hden : Γ ⊢[PRAAx] (e*one)*num 8 ≐ (d*d)*(d*d) := by
    dsimp only [d,e,denominator]
    ipra_ring
  refine (canonical_unique _ _ _ _ (qmul_canonical _ _) (qmul_canonical _ _) hd4 hu4
    (represents_congr (.eqRefl _) hscale hden (represents_rescale _ _ _ (num 8) hvi))).eqTrans ?_
  ipra_congr (qmul (var 0) (var 1) : PTm 2) with
    [.eqRefl _, (right_endpoint one (le_refl one)).eqSymm]

end LeanProofs.IPRA.Analysis.CharacterMachinCayley
