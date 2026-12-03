import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameRingLaws
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameConjugation
import IPRADerivations.Analysis.Gamma.EulerProducts.CanonicalProducts.GaussianGammaCanonicalExponent

/-! # Exact named halving and doubling -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianNamedHalfCore

open_ipra
open ComplexLogarithmRemainder (scale oneCode)
open GaussianRootAlgebra (equal equal_of_values re_add im_add re_scale im_scale re_one im_one)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNameArithmetic (addF addData add_fast multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianNameRingLaws (oneF one_at one_fast right_distributive)
open GaussianRationalHorner (qadd ofGaussian ofGaussian_represents qadd_represents qadd_canonical
  canonical_unique represents_congr)
open GaussianRationalReciprocal (qone qone_represents_scaled)
open GaussianRationalSyntheticDivision (qadd_congr qone_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def half : PTm n := ofGaussian (scale one oneCode) two

def nameF (f : PR 2) : PR 2 := multiplyF constantF f
def data (f : PR 2) (x : PTm n) : PTm n := multiplyData constantF f half x

ipra_subst half
ipra_subst data

theorem regular (f : PR 2) (x : PTm n) (hf : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] pointCN (nameF f) (data f x) :=
  multiply_fast constantF f half x (constant_regular _) hf

theorem half_sum :
    Γ ⊢[PRAAx] qadd (half : PTm n) half ≐ qone := by
  let G := scale (one : PTm n) oneCode
  have h₂ : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_two
  have p := ofGaussian_represents G two h₂
  have e : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.add G G) (scale two oneCode) := by
    apply equal_of_values <;>
      simp only [G,re_add,im_add,re_scale,im_scale,re_one,im_one] <;> ipra_simps <;> ring
  exact canonical_unique _ _ _ two (qadd_canonical _ _) qone_canonical h₂
    (represents_congr (.eqRefl _) e (.eqRefl _) (qadd_represents _ _ G G two h₂ p p)) (qone_represents_scaled two)

private theorem half_sum_cross (x : PTm n) :
    Γ ⊢[PRAAx] crossEquivalent (addF constantF constantF) oneF (addData half half) x := by
  let h : PTm n := half
  have reg : Γ ⊢[PRAAx] pointCN constantF h := constant_regular _
  apply GaussianNameConjugation.equal_samples_cross _ _ _ _ (add_fast _ _ _ _ reg reg) (one_fast x)
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  let p : PTm (n+1) := var 0
  let q := GaussianFastValueCut.exponent two p
  have a := constant_at (Γ := Δ) q (half : PTm (n+1))
  have c := (qadd_congr a a).eqTrans (half_sum (Γ := Δ))
  have e := (GaussianNameArithmetic.add_at (Γ := Δ) constantF constantF half half p).eqTrans
    ((GaussianNameArithmetic.recode_congr c).eqTrans
      ((GaussianExponentialReference.recode_fixed _ qone_canonical).eqTrans (one_at p (Syn.shift x)).eqSymm))
  simpa only [h,GaussianNameConjugation.pointwiseEqual,GaussianNameArithmetic.subst_addData,subst_half,Syn.shift,p,Δ] using e

/-- Two copies of the original half-scaled name equal the original name. -/
theorem double (f : PR 2) (x : PTm n) (hf : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] crossEquivalent (addF (nameF f) (nameF f)) f (addData (data f x) (data f x)) x := by
  have hh := constant_regular (Γ := Γ) (half : PTm n)
  have split := right_distributive constantF constantF f half half x hh hh hf
  have shrink := GaussianNameRingLaws.multiply_unit_left (addF constantF constantF) f (addData half half) x x
    (add_fast _ _ _ _ hh hh) hf (half_sum_cross x)
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ split) shrink

end LeanProofs.IPRA.Analysis.GaussianNamedHalfCore
