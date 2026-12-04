import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd

/-!
# Congruence of prime-integral rational codes

The modulus divides the absolute signed difference of the two cross
products. This bounded test operates on the decoded numerator and
denominator and respects normalization and the actual rational arithmetic.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.RationalPrimeCongruence

open_ipra
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArithmetic (represents add multiply addNumerator productDenominator
  add_value multiply_value)
open RationalArgmin (rationalEq)
open RationalGaussianEmbedding (rational_cross scalarOne)
open RationalIntegerNormalization (normalize_preserves_value normalize_unit_denominator)
open RationalNormalForm (denominator_positive absolute_scale_right)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_zero_of_not_dvd not_dvd_one)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale zabs_neg zabs_ofNat)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (dvd_of_eq' eq_of_dvd' dvd_mul' dvd_trans' gauss coprime_mul gcd_comm_one)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val pw_pos' val_dvd val_not_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationAdd (le_val_of_dvd dvd_of_le_val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_congr val_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def multiple (p : PTm n) (u : ZT n) : Fm PTm n := dvd p (zabs u)

private theorem multiple_congr (p : PTm n) {u v : ZT n}
    (e : ZT.toZ Γ u = ZT.toZ Γ v) (h : Γ ⊢[PRAAx] multiple p u) :
    Γ ⊢[PRAAx] multiple p v :=
  dvd_congr (zabs_congr e) h

private theorem multiple_of_mul (p : PTm n) (u q : ZT n)
    (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (h : ZT.toZ Γ u = ZT.toZ Γ (ZT.ofNat p * q)) :
    Γ ⊢[PRAAx] multiple p u :=
  dvd_of_eq' hp ((zabs_congr h).eqTrans (zabs_scale p q))

private def signedQuotient (p : PTm n) (u : ZT n) : ZT n :=
  ⟨quo (monus u.pos u.neg) p, quo (monus u.neg u.pos) p⟩

private theorem signedQuotient_spec (p : PTm n) (u : ZT n)
    (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (h : Γ ⊢[PRAAx] multiple p u) :
    Γ ⊢[PRAAx] ZT.eq u (ZT.ofNat p * signedQuotient p u) := by
  refine .orE (le_total u.pos u.neg) ?_ ?_
  · let Δ := le u.pos u.neg :: Γ
    have leu : Δ ⊢[PRAAx] le u.pos u.neg := Prf.hyp0
    have ab : Δ ⊢[PRAAx] zabs u ≐ monus u.neg u.pos :=
      (congrAdd (leu) (.eqRefl _)).eqTrans (zero_add _)
    have q : Δ ⊢[PRAAx] monus u.neg u.pos ≐ p * quo (monus u.neg u.pos) p :=
      eq_of_dvd' hp.wk (dvd_congr ab h.wk)
    have e : Δ ⊢[PRAAx] u.pos + monus u.neg u.pos ≐ u.neg := (eq_add_of_le leu).eqSymm
    have z : Δ ⊢[PRAAx] quo (monus u.pos u.neg) p ≐ zero :=
      (congrAp2 quoF (leu) (.eqRefl _)).eqTrans (quo_zero _)
    apply ZT.derive
    change Groth.ι (Q.mk Δ u.pos) - Groth.ι (Q.mk Δ u.neg) =
      ZT.toZ Δ (ZT.ofNat p * signedQuotient p u)
    rw [ZT.toZ_mul, ZT.toZ_ofNat]
    simp only [signedQuotient, ZT.toZ, natEq z, Q.mk_zero,
      map_zero, zero_sub]
    rw [mul_neg, ← map_mul, ← Q.mk_mul, ← natEq q]
    have e' : Groth.ι (Q.mk Δ (u.pos + monus u.neg u.pos)) = Groth.ι (Q.mk Δ u.neg) :=
      natEq e
    simp only [Q.mk_add, map_add] at e'
    linear_combination e'
  · let Δ := le u.neg u.pos :: Γ
    have leu : Δ ⊢[PRAAx] le u.neg u.pos := Prf.hyp0
    have ab : Δ ⊢[PRAAx] zabs u ≐ monus u.pos u.neg :=
      (congrAdd (.eqRefl _) (leu)).eqTrans (add_zero _)
    have q : Δ ⊢[PRAAx] monus u.pos u.neg ≐ p * quo (monus u.pos u.neg) p :=
      eq_of_dvd' hp.wk (dvd_congr ab h.wk)
    have e : Δ ⊢[PRAAx] u.neg + monus u.pos u.neg ≐ u.pos := (eq_add_of_le leu).eqSymm
    have z : Δ ⊢[PRAAx] quo (monus u.neg u.pos) p ≐ zero :=
      (congrAp2 quoF (leu) (.eqRefl _)).eqTrans (quo_zero _)
    apply ZT.derive
    change Groth.ι (Q.mk Δ u.pos) - Groth.ι (Q.mk Δ u.neg) =
      ZT.toZ Δ (ZT.ofNat p * signedQuotient p u)
    rw [ZT.toZ_mul, ZT.toZ_ofNat]
    simp only [signedQuotient, ZT.toZ, natEq z, Q.mk_zero,
      map_zero, sub_zero]
    rw [← map_mul, ← Q.mk_mul, ← natEq q]
    have e' : Groth.ι (Q.mk Δ (u.neg + monus u.pos u.neg)) = Groth.ι (Q.mk Δ u.pos) :=
      natEq e
    simp only [Q.mk_add, map_add] at e'
    linear_combination -e'

private theorem multiple_add (p : PTm n) (u v : ZT n)
    (hp : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (hu : Γ ⊢[PRAAx] multiple p u) (hv : Γ ⊢[PRAAx] multiple p v) :
    Γ ⊢[PRAAx] multiple p (u + v) :=
  multiple_of_mul p _ (signedQuotient p u + signedQuotient p v) hp (by
    rw [ZT.toZ_add, ZT.toZ_eq (signedQuotient_spec p u hp hu),
      ZT.toZ_eq (signedQuotient_spec p v hp hv)]
    simp only [ZT.toZ_mul, ZT.toZ_add]
    ring)

private theorem multiple_mul (p : PTm n) (u v : ZT n)
    (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (h : Γ ⊢[PRAAx] multiple p u) :
    Γ ⊢[PRAAx] multiple p (u * v) :=
  dvd_congr (Foundations.GapDecision.zabs_mul u v).eqSymm (dvd_mul' hp (zabs v) h)

private def cross (a b : ZT n) (A B : PTm n) : ZT n :=
  a * ZT.ofNat B - b * ZT.ofNat A

def absoluteCrossDifference (x y : PTm n) : PTm n :=
  zabs (cross (numeratorOf x) (numeratorOf y) (denominatorOf x) (denominatorOf y))

def congruent (p x y : PTm n) : Fm PTm n := dvd p (absoluteCrossDifference x y)
@[simp] private theorem subst_cross {k : ℕ} (σ : Fin n → PTm k) (a b : ZT n) (A B : PTm n) :
    (cross a b A B).subst σ = cross (a.subst σ) (b.subst σ) (Syn.subst σ A) (Syn.subst σ B) := by
  simp only [cross, ZT.subst_sub, ZT.subst_mul, ZT.subst_ofNat]
@[simp] theorem subst_absoluteCrossDifference {k : ℕ} (σ : Fin n → PTm k) (x y : PTm n) :
    Syn.subst σ (absoluteCrossDifference x y) = absoluteCrossDifference (Syn.subst σ x) (Syn.subst σ y) := by
  simp only [absoluteCrossDifference, Foundations.GapDecision.subst_zabs, subst_cross,
    RationalSupMetric.subst_numeratorOf, RationalSupMetric.subst_denominatorOf]

@[simp] theorem subst_congruent {k : ℕ} (σ : Fin n → PTm k) (p x y : PTm n) :
    (congruent p x y).subst σ = congruent (Syn.subst σ p) (Syn.subst σ x) (Syn.subst σ y) := by
  simp only [congruent, AnalyticNumberTheory.FactorVector.subst_dvd, subst_absoluteCrossDifference]

theorem congruent_QF (p x y : PTm n) : (congruent p x y).QF := by
  simp only [congruent, dvd, Fm.QF]

private theorem prime_positive {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] p ≐ succ (pred p) :=
  Common.pos_of_two_le hp.andE₁

theorem of_rationalEq_modulus (M x y : PTm n) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (h : Γ ⊢[PRAAx] rationalEq x y) : Γ ⊢[PRAAx] congruent M x y := by
  apply multiple_of_mul M _ (ZT.ofNat zero) hM
  simp only [cross, ZT.toZ_sub, ZT.toZ_eq (rational_cross x y h), sub_self,
    ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, map_zero]
  ring

theorem of_rationalEq (p x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] rationalEq x y) : Γ ⊢[PRAAx] congruent p x y :=
  of_rationalEq_modulus p x y (prime_positive hp) h

theorem of_code_eq_modulus (M : PTm n) {x y : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (h : Γ ⊢[PRAAx] x ≐ y) : Γ ⊢[PRAAx] congruent M x y := by
  have e : Γ ⊢[PRAAx] rationalEq x y := by
    unfold rationalEq
    ipra_congr (RationalArgmin.left (var 0) (var 1) : PTm 2) with [h, h.eqSymm]
  exact of_rationalEq_modulus M x y hM e

private theorem multiple_cancel_right (p D : PTm n) (u : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] neg (dvd p D))
    (h : Γ ⊢[PRAAx] multiple p (u * ZT.ofNat D)) :
    Γ ⊢[PRAAx] multiple p u := by
  have e := (Foundations.GapDecision.zabs_mul (Γ := Γ) u (ZT.ofNat D)).eqTrans
    (congrMul (.eqRefl _) (zabs_ofNat D))
  exact .orE (euclid_lemma_at hp (dvd_congr e h)) Prf.hyp0
    (.botE _ (.impE hD.wk Prf.hyp0))

private theorem denominator_units (p A B : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] neg (dvd p A)) (hB : Γ ⊢[PRAAx] neg (dvd p B)) :
    Γ ⊢[PRAAx] neg (dvd p (A * B)) :=
  .impI (.orE (euclid_lemma_at hp.wk Prf.hyp0) (.impE hA.wk.wk Prf.hyp0)
    (.impE hB.wk.wk Prf.hyp0))

private theorem represented_congruence (M x y A B : PTm n) (a b : ZT n)
    (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hA : Γ ⊢[PRAAx] gcd M A ≐ one) (hB : Γ ⊢[PRAAx] gcd M B ≐ one)
    (ha : Γ ⊢[PRAAx] represents x a A) (hb : Γ ⊢[PRAAx] represents y b B)
    (h : Γ ⊢[PRAAx] multiple M (cross a b A B)) :
    Γ ⊢[PRAAx] congruent M x y := by
  let X := denominatorOf x
  let Y := denominatorOf y
  let u := cross (numeratorOf x) (numeratorOf y) X Y
  have e := (Foundations.GapDecision.zabs_mul (Γ := Γ) u (ZT.ofNat (A * B))).eqTrans
    ((congrMul (.eqRefl _) (zabs_ofNat (A * B))).eqTrans (mul_comm _ _))
  apply gauss hM (coprime_mul hM hA hB)
  refine dvd_congr e (multiple_congr M ?_ (multiple_mul M (cross a b A B) (ZT.ofNat (X * Y)) hM h))
  have ea := ZT.toZ_eq ha
  have eb := ZT.toZ_eq hb
  simp only [represents, ZT.toZ_mul, ZT.toZ_ofNat] at ea eb
  simp only [u, cross, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
  linear_combination (Groth.ι (Q.mk Γ B) * Groth.ι (Q.mk Γ Y)) * ea -
    (Groth.ι (Q.mk Γ A) * Groth.ι (Q.mk Γ X)) * eb

theorem add_congruent_modulus (M x x' y y' : PTm n) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (ix : Γ ⊢[PRAAx] gcd M (denominatorOf x) ≐ one) (ix' : Γ ⊢[PRAAx] gcd M (denominatorOf x') ≐ one)
    (iy : Γ ⊢[PRAAx] gcd M (denominatorOf y) ≐ one) (iy' : Γ ⊢[PRAAx] gcd M (denominatorOf y') ≐ one)
    (hx : Γ ⊢[PRAAx] congruent M x x') (hy : Γ ⊢[PRAAx] congruent M y y') :
    Γ ⊢[PRAAx] congruent M (add x y) (add x' y') := by
  apply represented_congruence M _ _ _ _ _ _ hM
    (coprime_mul hM ix iy) (coprime_mul hM ix' iy')
    (add_value x y) (add_value x' y')
  let u := cross (numeratorOf x) (numeratorOf x') (denominatorOf x) (denominatorOf x')
  let v := cross (numeratorOf y) (numeratorOf y') (denominatorOf y) (denominatorOf y')
  let A := ZT.ofNat (denominatorOf y * denominatorOf y')
  let B := ZT.ofNat (denominatorOf x * denominatorOf x')
  have hA := multiple_mul M u A hM hx
  have hB := multiple_mul M v B hM hy
  refine multiple_congr M ?_ (multiple_add M _ _ hM hA hB)
  simp only [u, v, A, B, cross, addNumerator, productDenominator, ZT.toZ_sub, ZT.toZ_add,
    ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
  ring

theorem multiply_congruent_modulus (M x x' y y' : PTm n) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (ix : Γ ⊢[PRAAx] gcd M (denominatorOf x) ≐ one) (ix' : Γ ⊢[PRAAx] gcd M (denominatorOf x') ≐ one)
    (iy : Γ ⊢[PRAAx] gcd M (denominatorOf y) ≐ one) (iy' : Γ ⊢[PRAAx] gcd M (denominatorOf y') ≐ one)
    (hx : Γ ⊢[PRAAx] congruent M x x') (hy : Γ ⊢[PRAAx] congruent M y y') :
    Γ ⊢[PRAAx] congruent M (multiply x y) (multiply x' y') := by
  apply represented_congruence M _ _ _ _ _ _ hM
    (coprime_mul hM ix iy) (coprime_mul hM ix' iy')
    (multiply_value x y) (multiply_value x' y')
  let u := cross (numeratorOf x) (numeratorOf x') (denominatorOf x) (denominatorOf x')
  let v := cross (numeratorOf y) (numeratorOf y') (denominatorOf y) (denominatorOf y')
  let A := numeratorOf y * ZT.ofNat (denominatorOf y')
  let B := numeratorOf x' * ZT.ofNat (denominatorOf x)
  have hA := multiple_mul M u A hM hx
  have hB := multiple_mul M v B hM hy
  refine multiple_congr M ?_ (multiple_add M _ _ hM hA hB)
  simp only [u, v, A, B, cross, productDenominator, ZT.toZ_sub, ZT.toZ_add,
    ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
  ring

theorem modulus_coprime_of_prime_power (p M k D : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hM : Γ ⊢[PRAAx] M ≐ pw p k) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] neg (dvd p D)) : Γ ⊢[PRAAx] gcd M D ≐ one := by
  have d := Common.pos_of_one_le hD
  have e := gcd_comm_one (pw_pos' (prime_positive hp) k)
    (AnalyticNumberTheory.Totient.coprime_pow d (gcd_comm_one d (gcd_prime hp h)) k)
  have a : Γ ⊢[PRAAx] gcd M D ≐ gcd (pw p k) D := by
    exact DiophantineNumberTheory.QuarticStep.congrGcd hM (Prf.eqRefl D)
  exact a.eqTrans e

theorem add_congruent (p x x' y y' : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ix : Γ ⊢[PRAAx] neg (dvd p (denominatorOf x))) (ix' : Γ ⊢[PRAAx] neg (dvd p (denominatorOf x')))
    (iy : Γ ⊢[PRAAx] neg (dvd p (denominatorOf y))) (iy' : Γ ⊢[PRAAx] neg (dvd p (denominatorOf y')))
    (hx : Γ ⊢[PRAAx] congruent p x x') (hy : Γ ⊢[PRAAx] congruent p y y') :
    Γ ⊢[PRAAx] congruent p (add x y) (add x' y') :=
  add_congruent_modulus p x x' y y' (prime_positive hp) (gcd_prime hp ix) (gcd_prime hp ix')
    (gcd_prime hp iy) (gcd_prime hp iy') hx hy

theorem multiply_congruent (p x x' y y' : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ix : Γ ⊢[PRAAx] neg (dvd p (denominatorOf x))) (ix' : Γ ⊢[PRAAx] neg (dvd p (denominatorOf x')))
    (iy : Γ ⊢[PRAAx] neg (dvd p (denominatorOf y))) (iy' : Γ ⊢[PRAAx] neg (dvd p (denominatorOf y')))
    (hx : Γ ⊢[PRAAx] congruent p x x') (hy : Γ ⊢[PRAAx] congruent p y y') :
    Γ ⊢[PRAAx] congruent p (multiply x y) (multiply x' y') :=
  multiply_congruent_modulus p x x' y y' (prime_positive hp) (gcd_prime hp ix) (gcd_prime hp ix')
    (gcd_prime hp iy) (gcd_prime hp iy') hx hy

private theorem multiple_sub (p : PTm n) (u v : ZT n)
    (hp : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (hu : Γ ⊢[PRAAx] multiple p u) (hv : Γ ⊢[PRAAx] multiple p v) :
    Γ ⊢[PRAAx] multiple p (u - v) :=
  multiple_add p u (-v) hp hu (dvd_congr (zabs_neg v).eqSymm hv)

/-- A prime-integral rational congruent to a rational with prime-unit
numerator also has prime-unit numerator. -/
theorem numerator_unit_of_congruent (p x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (dx : Γ ⊢[PRAAx] neg (dvd p (denominatorOf x))) (h : Γ ⊢[PRAAx] congruent p x y)
    (ny : Γ ⊢[PRAAx] neg (dvd p (zabs (numeratorOf y)))) :
    Γ ⊢[PRAAx] neg (dvd p (zabs (numeratorOf x))) := by
  refine .impI (.impE ny.wk ?_)
  let Δ := dvd p (zabs (numeratorOf x)) :: Γ
  let a := numeratorOf x * ZT.ofNat (denominatorOf y)
  let b := numeratorOf y * ZT.ofNat (denominatorOf x)
  have ha : Δ ⊢[PRAAx] multiple p a :=
    multiple_mul p _ _ (prime_positive hp.wk) Prf.hyp0
  have hab : Δ ⊢[PRAAx] multiple p (a - b) := h.wk
  apply multiple_cancel_right p (denominatorOf x) _ hp.wk dx.wk
  exact multiple_congr p (by simp only [ZT.toZ_sub]; ring)
    (multiple_sub p a (a - b) (prime_positive hp.wk) ha hab)

/-- The actual scalar-one numerator is prime-unit. -/
theorem one_numerator_unit (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] neg (dvd p (zabs (numeratorOf scalarOne))) := by
  have e := ZT.toZ_eq (normalize_preserves_value (Γ := Γ) (ZT.ofNat one) one (le_refl one))
  have d : Γ ⊢[PRAAx] denominatorOf scalarOne ≐ one := normalize_unit_denominator _
  change ZT.toZ Γ (ZT.ofNat one * ZT.ofNat (denominatorOf scalarOne)) =
    ZT.toZ Γ (numeratorOf scalarOne * ZT.ofNat one) at e
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, natEq d, Q.mk_succ, Q.mk_zero, map_add, map_zero, map_one] at e
  have z : Γ ⊢[PRAAx] zabs (numeratorOf scalarOne) ≐ one := by
    refine (zabs_congr (v := ZT.ofNat one) ?_).eqTrans (zabs_ofNat one)
    simp only [ZT.toZ_ofNat, Q.mk_succ, Q.mk_zero, map_add, map_zero, map_one]
    linear_combination -e
  exact .impI (.impE (not_dvd_one hp.andE₁).wk (dvd_congr z.wk Prf.hyp0))

/-- A unit numerator of the actual product certifies both input numerators.
The proof uses the literal numerator representation of rational multiplication. -/
theorem left_numerator_unit_of_product (p x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (dx : Γ ⊢[PRAAx] neg (dvd p (denominatorOf x))) (dy : Γ ⊢[PRAAx] neg (dvd p (denominatorOf y)))
    (h : Γ ⊢[PRAAx] neg (dvd p (zabs (numeratorOf (multiply x y))))) :
    Γ ⊢[PRAAx] neg (dvd p (zabs (numeratorOf x))) := by
  refine .impI (.impE h.wk ?_)
  let Δ := dvd p (zabs (numeratorOf x)) :: Γ
  let A := productDenominator x y
  let D := denominatorOf (multiply x y)
  have raw : Δ ⊢[PRAAx] multiple p (numeratorOf x * numeratorOf y * ZT.ofNat D) :=
    multiple_mul p _ _ (prime_positive hp.wk) (multiple_mul p _ _ (prime_positive hp.wk) Prf.hyp0)
  exact multiple_cancel_right p A _ hp.wk (denominator_units p _ _ hp.wk dx.wk dy.wk)
    (multiple_congr p (ZT.toZ_eq (multiply_value (Γ := Δ) x y)) raw)

/-- A prime-integral rational with prime-unit numerator is nonzero with
signed prime valuation zero, for the actual normalized scalar code. -/
theorem unit_value (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (dx : Γ ⊢[PRAAx] neg (dvd p (denominatorOf x)))
    (nx : Γ ⊢[PRAAx] neg (dvd p (zabs (numeratorOf x)))) :
    Γ ⊢[PRAAx] RationalPrimeValuation.nonzero x ⋏
      ZT.eq (RationalPrimeValuation.value p x) (ZT.ofNat zero) := by
  let X := zabs (numeratorOf x)
  have pos : Γ ⊢[PRAAx] le one X := by
    refine .orE (zero_or_succ X) ?_ (Order.zero_lt_of_eq_succ Prf.hyp0)
    have z : (X ≐ zero) :: Γ ⊢[PRAAx] X ≐ p * zero := Prf.hyp0.eqTrans (mul_zero p).eqSymm
    exact .botE _ (.impE nx.wk (dvd_of_eq' (prime_positive hp.wk) z))
  have vn := val_zero_of_not_dvd hp.andE₁ (Common.pos_of_one_le pos) nx
  have vd := val_zero_of_not_dvd hp.andE₁ (Common.pos_of_one_le (denominator_positive x)) dx
  exact .andI pos ((congrAdd vn (.eqRefl zero)).eqTrans (congrAdd (.eqRefl zero) vd.eqSymm))

private theorem absolute_valuation_of_difference (p k : PTm n) (a b : ZT n)
    (hp : Γ ⊢[PRAAx] le two p) (hb : Γ ⊢[PRAAx] zabs b ≐ succ (pred (zabs b)))
    (hk : Γ ⊢[PRAAx] lt (val p (zabs b)) k)
    (h : Γ ⊢[PRAAx] multiple (pw p k) (a - b)) :
    Γ ⊢[PRAAx] (zabs a ≐ succ (pred (zabs a))) ⋏ (val p (zabs a) ≐ val p (zabs b)) := by
  let j := val p (zabs b)
  let D := pw p j
  let E := pw p (succ j)
  let M := pw p k
  have pd : Γ ⊢[PRAAx] D ≐ succ (pred D) := pw_pos' (Common.pos_of_two_le hp) _
  have pe : Γ ⊢[PRAAx] E ≐ succ (pred E) := pw_pos' (Common.pos_of_two_le hp) _
  have pm : Γ ⊢[PRAAx] M ≐ succ (pred M) := pw_pos' (Common.pos_of_two_le hp) _
  have eM := AnalyticNumberTheory.WeightedMangoldt.pw_dvd_pw hp hk
  have e : Γ ⊢[PRAAx] multiple E (a - b) := dvd_trans' pe pm eM h
  have nb : Γ ⊢[PRAAx] neg (multiple E b) := val_not_dvd hp hb
  have na : Γ ⊢[PRAAx] neg (multiple E a) := by
    refine .impI (.impE nb.wk ?_)
    exact multiple_congr E (by simp only [ZT.toZ_sub]; ring)
      (multiple_sub E a (a - b) pe.wk Prf.hyp0 e.wk)
  have ha : Γ ⊢[PRAAx] zabs a ≐ succ (pred (zabs a)) := by
    refine .orE (zero_or_succ (zabs a)) ?_ Prf.hyp0
    have z : (zabs a ≐ zero) :: Γ ⊢[PRAAx] zabs a ≐ E * zero :=
      Prf.hyp0.eqTrans (mul_zero E).eqSymm
    exact .botE _ (.impE na.wk (dvd_of_eq' pe.wk z))
  have dE := AnalyticNumberTheory.WeightedMangoldt.pw_dvd_pw hp (le_succ_self j)
  have d : Γ ⊢[PRAAx] multiple D (a - b) := dvd_trans' pd pe dE e
  have da : Γ ⊢[PRAAx] multiple D a := multiple_congr D (by simp only [ZT.toZ_add,ZT.toZ_sub]; ring)
    (multiple_add D (a - b) b pd d (val_dvd (p := p) (m := zabs b)))
  have lo := le_val_of_dvd hp ha da
  have hi : Γ ⊢[PRAAx] le (val p (zabs a)) j :=
    .orE (lt_or_le j (val p (zabs a))) (.botE _ (.impE na.wk (dvd_of_le_val hp.wk Prf.hyp0))) Prf.hyp0
  exact .andI ha (le_antisymm hi lo)

/-- A precision exceeding the reference numerator valuation transfers the
exact signed valuation, when both actual rational denominators are prime-unit. -/
theorem value_of_prime_power_congruence (p k x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (dx : Γ ⊢[PRAAx] neg (dvd p (denominatorOf x))) (dy : Γ ⊢[PRAAx] neg (dvd p (denominatorOf y)))
    (ny : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero y)
    (hk : Γ ⊢[PRAAx] lt (val p (zabs (numeratorOf y))) k)
    (h : Γ ⊢[PRAAx] congruent (pw p k) x y) :
    Γ ⊢[PRAAx] RationalPrimeValuation.nonzero x ⋏
      ZT.eq (RationalPrimeValuation.value p x) (RationalPrimeValuation.value p y) := by
  let X := zabs (numeratorOf x)
  let Y := zabs (numeratorOf y)
  let D := denominatorOf x
  let E := denominatorOf y
  let a := numeratorOf x * ZT.ofNat E
  let b := numeratorOf y * ZT.ofNat D
  have hD := Common.pos_of_one_le (denominator_positive (Γ := Γ) x)
  have hE := Common.pos_of_one_le (denominator_positive (Γ := Γ) y)
  have d := val_zero_of_not_dvd hp.andE₁ hD dx
  have e := val_zero_of_not_dvd hp.andE₁ hE dy
  have fa : Γ ⊢[PRAAx] zabs a ≐ X * E := absolute_scale_right (numeratorOf x) E
  have fb : Γ ⊢[PRAAx] zabs b ≐ Y * D := absolute_scale_right (numeratorOf y) D
  have hY := Common.pos_of_one_le ny
  have pb : Γ ⊢[PRAAx] zabs b ≐ succ (pred (zabs b)) :=
    Common.pos_of_one_le (le_congr (.eqRefl _) fb.eqSymm
      (Common.one_le_of_pos (Common.pos_mul hY hD)))
  have vb : Γ ⊢[PRAAx] val p (zabs b) ≐ val p Y :=
    (val_congr p fb).eqTrans ((val_mul hp hY hD).eqTrans ((congrAdd (.eqRefl _) d).eqTrans (add_zero _)))
  have prec := le_congr (congrSucc vb.eqSymm) (.eqRefl k) hk
  have result := absolute_valuation_of_difference p k a b hp.andE₁ pb prec h
  have hx : Γ ⊢[PRAAx] le one X := by
    refine .orE (zero_or_succ X) ?_ (Order.zero_lt_of_eq_succ Prf.hyp0)
    have z : (X ≐ zero) :: Γ ⊢[PRAAx] zabs a ≐ zero :=
      fa.wk.eqTrans ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul E))
    exact .botE _ (succ_ne_zero' _ (result.andE₁.wk.eqSymm.eqTrans z))
  have va : Γ ⊢[PRAAx] val p (zabs a) ≐ val p X :=
    (val_congr p fa).eqTrans
      ((val_mul hp (Common.pos_of_one_le hx) hE).eqTrans ((congrAdd (.eqRefl _) e).eqTrans (add_zero _)))
  have eq := va.eqSymm.eqTrans (result.andE₂.eqTrans vb)
  exact .andI hx ((congrAdd eq (e.eqTrans d.eqSymm)))

end LeanProofs.IPRA.Analysis.RationalPrimeCongruence
