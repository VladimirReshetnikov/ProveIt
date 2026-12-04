import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationCongruence
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInertPrimeNorm

/-!
# Split Gaussian norm charges from one checked local root

Use precision p^(v_p(a²+b²)+1) for the cleared coordinate norm. A
root r of minus one at that precision makes the product of the two
linear factors congruent to the norm. Both factors are positive and
their valuations add exactly to the valuation of the norm. Thus each
signed local charge is computed from a linear factor and the actual
common denominator. The hypothesis is a finite root certificate.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalSplitPrimeNorm

open_ipra
open GaussianRationalMetric (qnormSq qnormSq_represents)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalReciprocal (normNumerator)
open GaussianRationalHorner (canonical qzero)
open ComplexLogarithmRemainder (re im normSq normSq_eval)
open RationalPrimeValuation (value nonzero value_of_representation)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationCongruence (cutoff cutoff_positive valuation_from_remainder)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_congr val_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (pos_of_eq_mul eq_of_dvd')
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat zabs_sq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Positive representative of the first linear factor modulo the
cutoff, without choosing a sign convention for the original numerator. -/
def leftFactor (a b r : PTm n) : PTm n := a+b*r

/-- Positive representative of the other factor. For M>0, pred M is
minus one modulo M. -/
def rightFactor (a b r M : PTm n) : PTm n := a+b*r*pred M

private theorem split_product_remainder (a b r M t : PTm n)
    (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) (ht : Γ ⊢[PRAAx] a*a+b*b ≐ t)
    (hroot : Γ ⊢[PRAAx] dvd M (r*r+one)) :
    Γ ⊢[PRAAx] rem (leftFactor a b r * rightFactor a b r M) M ≐ rem t M := by
  let u := leftFactor a b r * rightFactor a b r M
  let x := b*b*quo (r*r+one) M
  let y := a*b*r + b*b*(r*r)
  have e : Γ ⊢[PRAAx] u+M*x ≐ t+M*y := by
    have hd := natEq (eq_of_dvd' hM hroot)
    have h := natEq ht
    have s := natEq hM
    apply deriveNat
    simp only [u,x,y,leftFactor,rightFactor,Q.mk_mul,Q.mk_add,map_mul,map_add,Q.mk_succ,Q.mk_zero,map_one,map_zero] at hd h s ⊢
    linear_combination h - (𝔞 b)^2 * hd -
      (𝔞 a * 𝔞 b * 𝔞 r + (𝔞 b)^2 * (𝔞 r)^2) * s
  exact (Division.div_mod_add_mul (x := u) (k := x) hM).andE₂.eqSymm.eqTrans
    ((congrAp2 remF e (.eqRefl M)).eqTrans (Division.div_mod_add_mul (x := t) (k := y) hM).andE₂)

theorem integral_split_valuation (p a b r t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] a*a+b*b ≐ t)
    (hn : Γ ⊢[PRAAx] t ≐ succ (pred t)) (hr : Γ ⊢[PRAAx] dvd (cutoff p t) (r*r+one)) :
    Γ ⊢[PRAAx] val p t ≐ val p (leftFactor a b r) + val p (rightFactor a b r (cutoff p t)) := by
  let u := leftFactor a b r
  let v := rightFactor a b r (cutoff p t)
  have same := valuation_from_remainder p t (u*v) hp.andE₁ hn
    (split_product_remainder a b r (cutoff p t) t (cutoff_positive _ _ hp.andE₁) ht hr)
  have vp := pos_of_eq_mul same.andE₁ (.eqRefl (u*v))
  have up := pos_of_eq_mul same.andE₁ (mul_comm u v)
  exact same.andE₂.eqSymm.eqTrans (val_mul hp up vp)

def precision (p q : PTm n) : PTm n := cutoff p (normNumerator q)

def leftValuation (p q r : PTm n) : ZT n :=
  let z := rawGaussian q
  ⟨val p (leftFactor (zabs (re z)) (zabs (im z)) r),val p (rawDen q)⟩

def rightValuation (p q r : PTm n) : ZT n :=
  let z := rawGaussian q
  ⟨val p (rightFactor (zabs (re z)) (zabs (im z)) r (precision p q)),val p (rawDen q)⟩

/-- The two charges use the cleared pair's linear factors, with a
shared denominator. Replacing an unsigned coordinate by its opposite
exchanges the corresponding root labels without changing their sum. -/
theorem squared_norm_valuation (p q r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] canonical q)
    (hn : Γ ⊢[PRAAx] neg (q ≐ qzero)) (hr : Γ ⊢[PRAAx] dvd (precision p q) (r*r+one)) :
    Γ ⊢[PRAAx] nonzero (qnormSq q) ⋏
      ZT.eq (value p (qnormSq q)) (leftValuation p q r + rightValuation p q r) := by
  let z := rawGaussian q
  let D := rawDen q
  let A := zabs (re z)
  let B := zabs (im z)
  let t := normNumerator q
  have hD : Γ ⊢[PRAAx] le one D := raw_den_positive q
  have ht : Γ ⊢[PRAAx] le one t := GaussianRationalFiniteRoots.norm_positive_of_nonzero q hc hn
  have eq : Γ ⊢[PRAAx] A*A+B*B ≐ t := by
    apply deriveNat
    rw [Q.mk_add,map_add,zabs_sq,zabs_sq]
    simpa only [pow_two,t,z,normNumerator] using (normSq_eval (Γ := Γ) z).symm
  have base := value_of_representation p (qnormSq q) (D*D) (ZT.ofNat t) hp
    (le_congr (.eqRefl _) (zabs_ofNat t).eqSymm ht)
    (RationalAlgebra.positive_product hD hD) (qnormSq_represents q z D hD (raw_represents q))
  have num := (val_congr p (zabs_ofNat t)).eqTrans
    (integral_split_valuation p A B r t hp eq (Common.pos_of_one_le ht) hr)
  have den := val_mul hp (Common.pos_of_one_le hD) (Common.pos_of_one_le hD)
  refine .andI base.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq base.andE₂,ZT.toZ_add]
  simp only [leftValuation,rightValuation,ZT.toZ]
  rw [natEq num,natEq den]
  simp only [A,B,z,D,t,precision,Q.mk_add,map_add]
  ring

theorem squared_norm_valuation_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (prime (var 0) ⟶ canonical (var 1) ⟶ neg (var 1 ≐ qzero) ⟶
      dvd (precision (var 0) (var 1)) (var 2 * var 2 + one) ⟶
      nonzero (qnormSq (var 1)) ⋏ ZT.eq (value (var 0) (qnormSq (var 1)))
        (leftValuation (var 0) (var 1) (var 2) + rightValuation (var 0) (var 1) (var 2))) :=
  closeUniv 3 (.impI (.impI (.impI (.impI
    (squared_norm_valuation _ _ _ Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.GaussianRationalSplitPrimeNorm
