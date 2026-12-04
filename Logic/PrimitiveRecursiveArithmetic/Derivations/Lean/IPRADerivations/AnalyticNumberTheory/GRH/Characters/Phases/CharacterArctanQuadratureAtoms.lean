import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterArctanMonomialIntegral
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterArctanQuadratureBridge
import IPRADerivations.Analysis.Logarithm.Robin.GaussianRobinLogarithmParity

/-!
# Machin signs and monomials in the geometric quadrature array

Each weighted power of the grid ratio is exactly (2I) times one signed
monomial sample, with the sign code of the original Machin summand.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterArctanQuadratureAtoms

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code scale oneCode)
open GaussianArctangentCayleyStep (incrementCode)
open GaussianRationalHorner (canonical_unique ofGaussian ofGaussian_canonical ofGaussian_represents
  positive_product qmul qmul_canonical qmul_represents represents represents_congr represents_rescale)
open GaussianRationalMetric (qnegative_canonical qnegative_represents)
open GaussianRationalReciprocal (power powerF)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRootAlgebra (equal equal_of_values equal_re equal_im equal_refl
  re_mul im_mul re_scale im_scale re_neg im_neg re_one im_one)
open CharacterPiObservation (arctanNumerator)
open CharacterArctanQuadratureBridge (abscissa ratio gridWeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def doubleImaginary : PTm n := ofGaussian (incrementCode one) one

def monomialAtom (M i j : PTm n) : PTm n :=
  ofGaussian (scale (pw i (two*j)) (arctanNumerator j)) (pw M (succ (two*j)))

theorem subst_arctanNumerator {m : ℕ} (σ : Fin n → PTm m) (j : PTm n) :
    Syn.subst σ (arctanNumerator j) = arctanNumerator (Syn.subst σ j) := by
  unfold arctanNumerator
  rw [ComplexLogarithmRemainder.subst_code, CharacterPiObservation.subst_sign]
  simp only [ZT.subst, ZT.ofNat, ConciseIPRA.PTm.subst_zero]

ipra_subst doubleImaginary [incrementCode, ComplexLogarithmRemainder.subst_code, ZT.subst, ZT.ofNat]

ipra_subst monomialAtom [subst_arctanNumerator, two]

private theorem parity_numerator (j : PTm n) :
    Γ ⊢[PRAAx] equal (GaussianIntegerFractionPowers.parityScalar j) (arctanNumerator j) := by
  let t := rem j two
  have ht : Γ ⊢[PRAAx] le t one :=
    LeanProofs.IPRA.Order.le_of_lt_succ (div_mod_at (x := j) (Prf.eqRefl (succ one))).andE₂
  refine .orE (zero_or_succ t) ?_ ?_
  · have h : (t ≐ zero) :: Γ ⊢[PRAAx] t ≐ zero := Prf.hyp0
    have he : (t ≐ zero) :: Γ ⊢[PRAAx] eqb t zero ≐ one := eqb_of_eq h
    have hn : (t ≐ zero) :: Γ ⊢[PRAAx] eqb t one ≐ zero :=
      eqb_of_ne (.impI (succ_ne_zero' _ (h.wk.eqSymm.eqTrans Prf.hyp0).eqSymm))
    have hp := (congrMonus (Prf.eqRefl one) h).eqTrans (monus_zero one)
    apply equal_of_values
    · change ZT.toZ _ (ComplexLogarithmRemainder.re (code ⟨eqb t zero, eqb t one⟩ (ZT.ofNat zero))) =
        ZT.toZ _ (ComplexLogarithmRemainder.re (code ⟨monus one t,t⟩ (ZT.ofNat zero)))
      rw [ComplexLogarithmRemainder.eval_re_code, ComplexLogarithmRemainder.eval_re_code]
      simp only [ZT.toZ, natEq he, natEq hn, natEq hp, natEq h]
    · simp only [GaussianIntegerFractionPowers.parityScalar, arctanNumerator,
        ComplexLogarithmRemainder.eval_im_code]
  · have hpos : (t ≐ succ (pred t)) :: Γ ⊢[PRAAx] t ≐ succ (pred t) := Prf.hyp0
    have h := le_antisymm ht.wk (Common.one_le_of_pos hpos)
    have he : (t ≐ succ (pred t)) :: Γ ⊢[PRAAx] eqb t zero ≐ zero :=
      eqb_of_ne (.impI (succ_ne_zero' _ (h.wk.eqSymm.eqTrans Prf.hyp0)))
    have hn := eqb_of_eq h
    have hp := (congrMonus (Prf.eqRefl one) h).eqTrans (monus_self one)
    apply equal_of_values
    · change ZT.toZ _ (ComplexLogarithmRemainder.re (code ⟨eqb t zero, eqb t one⟩ (ZT.ofNat zero))) =
        ZT.toZ _ (ComplexLogarithmRemainder.re (code ⟨monus one t,t⟩ (ZT.ofNat zero)))
      rw [ComplexLogarithmRemainder.eval_re_code, ComplexLogarithmRemainder.eval_re_code]
      simp only [ZT.toZ, natEq he, natEq hn, natEq hp, natEq h]
    · simp only [GaussianIntegerFractionPowers.parityScalar, arctanNumerator,
        ComplexLogarithmRemainder.eval_im_code]

private theorem even_power (a j : PTm n) : Γ ⊢[PRAAx] pw (a*a) j ≐ pw a (two*j) :=
  (congrAp2 powF (.eqRefl _) (Common.pw_two a).eqSymm).eqTrans (pw_pow a two j)

private theorem ratio_power_represents (M i j : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] represents (power (ratio M i) j)
      (scale (pw i (two*j)) (arctanNumerator j)) (pw M (two*j)) := by
  let u := code (ZT.ofNat i) (ZT.ofNat zero)
  let v := GaussianRobinLogarithmParity.native (i*i)
  let nv := ComplexLogarithmRemainder.neg v
  have hm := positive_product M M hM hM
  have hu : Γ ⊢[PRAAx] represents (abscissa M i) u M := ofGaussian_represents _ _ hM
  have hprod := qmul_represents (abscissa M i) (abscissa M i) u u M M hM hM hu hu
  have hratio := qnegative_represents _ _ _ hprod
  have hn : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.neg (ComplexLogarithmRemainder.mul u u)) nv := by
    apply equal_of_values <;>
      simp only [nv, v, u, GaussianRobinLogarithmParity.native, re_neg, im_neg, re_mul, im_mul,
        re_scale, im_scale, re_one, im_one, ComplexLogarithmRemainder.eval_re_code,
        ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat] <;> ipra_simps <;> ring
  have he : Γ ⊢[PRAAx] ratio M i ≐ ofGaussian nv (M*M) :=
    canonical_unique _ _ _ _ (qnegative_canonical _) (ofGaussian_canonical _ _ hm) hm
      (represents_congr (.eqRefl _) hn (.eqRefl _) hratio) (ofGaussian_represents _ _ hm)
  have hnw := GaussianIntegerFractionPowers.negative_power (Γ := Γ) v j
  have hreal := GaussianRobinLogarithmParity.real_power (Γ := Γ) (i*i) j
  have hsign := parity_numerator (Γ := Γ) j
  have hscale : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.power nv j)
      (scale (pw i (two*j)) (arctanNumerator j)) := by
    have hpow := natEq (even_power (Γ := Γ) i j)
    apply equal_of_values
    · rw [equal_re hnw, re_mul, equal_re hreal, equal_im hreal, equal_re hsign, equal_im hsign]
      simp only [GaussianRobinLogarithmParity.native, re_scale, im_scale, re_one, im_one, hpow]
      ring
    · rw [equal_im hnw, im_mul, equal_re hreal, equal_im hreal, equal_re hsign, equal_im hsign]
      simp only [GaussianRobinLogarithmParity.native, re_scale, im_scale, re_one, im_one, hpow]
      ring
  exact represents_congr (congrAp2 powerF (.eqRefl j) he.eqSymm) hscale (even_power M j)
    (GaussianIntegerFractionPowers.power_represents nv (M*M) j hm)

private theorem weight_split (M : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] gridWeight M ≐ qmul doubleImaginary (ofGaussian oneCode M) := by
  let a : PTm n := incrementCode one
  have hm := positive_product M M hM hM
  have hp := qmul_represents doubleImaginary (ofGaussian oneCode M) a oneCode one M
    (le_refl one) hM (ofGaussian_represents _ _ (le_refl one)) (ofGaussian_represents _ _ hM)
  have hscale := represents_rescale _ _ _ M hp
  have he : Γ ⊢[PRAAx] equal (scale M (ComplexLogarithmRemainder.mul a oneCode)) (incrementCode M) := by
    apply equal_of_values <;>
      simp only [a, incrementCode, re_scale, im_scale, re_mul, im_mul, re_one, im_one,
        ComplexLogarithmRemainder.eval_re_code, ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat] <;>
      ipra_simps <;> ring
  exact canonical_unique _ _ _ _ (ofGaussian_canonical _ _ hm) (qmul_canonical _ _) hm
    (ofGaussian_represents _ _ hm) (represents_congr (.eqRefl _) he (by ipra_ring) hscale)

theorem exact_atom (M i j : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] qmul (gridWeight M) (power (ratio M i) j) ≐
      qmul doubleImaginary (monomialAtom M i j) := by
  let v := scale (pw i (two*j)) (arctanNumerator j)
  let d := pw M (two*j)
  let D := pw M (succ (two*j))
  have hd := GaussianFactorBudget.power_positive M (two*j) hM
  have hD := GaussianFactorBudget.power_positive M (succ (two*j)) hM
  have hp := qmul_represents (ofGaussian oneCode M) (power (ratio M i) j) oneCode v M d
    hM hd (ofGaussian_represents _ _ hM) (ratio_power_represents M i j hM)
  have hv : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.mul oneCode v) v := by
    apply equal_of_values <;> simp only [re_mul, im_mul, re_one, im_one] <;> ring
  have he : Γ ⊢[PRAAx] M*d ≐ D :=
    (mul_comm _ _).eqTrans (pw_succ _ _).eqSymm
  have hm : Γ ⊢[PRAAx] qmul (ofGaussian oneCode M) (power (ratio M i) j) ≐ monomialAtom M i j :=
    canonical_unique _ _ _ _ (qmul_canonical _ _) (ofGaussian_canonical _ _ hD) hD
      (represents_congr (.eqRefl _) hv he hp) (ofGaussian_represents _ _ hD)
  exact (qmul_congr (weight_split M hM) (.eqRefl _)).eqTrans
    ((GaussianReciprocalHorner.qmul_associative _ _ _).eqTrans (qmul_congr (.eqRefl _) hm))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterArctanQuadratureAtoms
