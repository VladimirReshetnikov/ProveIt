import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RationalPrimeProductFormula
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalScalarPowerGaussianEmbedding

/-!
# The signed prime valuation of a rational code

Take the difference of the natural valuations of the absolute numerator
and the positive denominator. Cross multiplication makes this signed
exponent independent of the rational representation, and the actual
rational multiplication program adds the exponents of nonzero operands.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuation

open_ipra
open RationalSupMetric (numeratorOf denominatorOf)
open RationalNormalForm (denominator_positive absolute_scale_right)
open RationalIntegerNormalization (normalize normalize_preserves_value positivePart_congr negativePart_congr)
open RationalScalarPowerGaussianEmbedding (power power_zero power_succ subst_power)
open RationalGaussianEmbedding (scalarOne)
open RationalArithmetic (represents multiply multiply_value)
open RationalArgmin (rationalEq)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_mul zabs_ofNat)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_congr val_mul val_unique not_dvd_one val_one)
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductFormula (placeFactor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nonzero (x : PTm n) : Fm PTm n := le one (zabs (numeratorOf x))

def value (p x : PTm n) : ZT n :=
  ⟨val p (zabs (numeratorOf x)), val p (denominatorOf x)⟩

@[simp] theorem subst_nonzero {l : ℕ} (σ : Fin n → PTm l) (x : PTm n) :
    Fm.subst (nonzero x) σ = nonzero (Syn.subst σ x) := by
  simp only [nonzero, subst_le, PTm.subst_succ, PTm.subst_zero, Foundations.GapDecision.subst_zabs, RationalSupMetric.subst_numeratorOf]

@[simp] theorem subst_value {l : ℕ} (σ : Fin n → PTm l) (p x : PTm n) :
    ZT.subst σ (value p x) = value (Syn.subst σ p) (Syn.subst σ x) := by
  change (⟨Syn.subst σ (value p x).pos, Syn.subst σ (value p x).neg⟩ : ZT l) = _
  simp only [value, AnalyticNumberTheory.FactorVector.subst_val,
    Foundations.GapDecision.subst_zabs, RationalSupMetric.subst_numeratorOf, RationalSupMetric.subst_denominatorOf]

/-- Two positive-denominator presentations give the same signed exponent.
The nonzero guard transfers to the computed numerator. -/
theorem value_of_representation (p x D : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] le one (zabs a))
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] represents x a D) :
    Γ ⊢[PRAAx] nonzero x ⋏ ZT.eq (value p x) ⟨val p (zabs a), val p D⟩ := by
  let A := zabs a
  let X := zabs (numeratorOf x)
  let E := denominatorOf x
  have hE : Γ ⊢[PRAAx] le one E := denominator_positive x
  have cross : Γ ⊢[PRAAx] A * E ≐ X * D :=
    (absolute_scale_right a E).eqSymm.eqTrans
      ((zabs_congr (ZT.toZ_eq h)).eqTrans (absolute_scale_right (numeratorOf x) D))
  have hX : Γ ⊢[PRAAx] le one X := by
    refine .orE (zero_or_succ X) ?_ (Order.zero_lt_of_eq_succ Prf.hyp0)
    have e : (X ≐ zero) :: Γ ⊢[PRAAx] A * E ≐ zero :=
      cross.wk.eqTrans ((congrMul Prf.hyp0 (.eqRefl D)).eqTrans (zero_mul D))
    exact lt_irrefl zero _ (le_congr (.eqRefl _) e (RationalAlgebra.positive_product ha.wk hE.wk))
  have eq : Γ ⊢[PRAAx] val p A + val p E ≐ val p X + val p D :=
    (val_mul hp (Common.pos_of_one_le ha) (Common.pos_of_one_le hE)).eqSymm.eqTrans
      ((val_congr p cross).eqTrans (val_mul hp (Common.pos_of_one_le hX) (Common.pos_of_one_le hD)))
  exact .andI hX eq.eqSymm

/-- Rational equality transports the signed exponent and the nonzero guard. -/
theorem congr_value (p x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hy : Γ ⊢[PRAAx] nonzero y) (h : Γ ⊢[PRAAx] rationalEq x y) :
    Γ ⊢[PRAAx] nonzero x ⋏ ZT.eq (value p x) (value p y) :=
  value_of_representation p x _ _ hp hy (denominator_positive y)
    (ZT.derive (ZT.toZ_eq (RationalGaussianEmbedding.rational_cross x y h)).symm)

/-- The valuation of the actual normalized rational product is the sum
of the original signed exponents. -/
theorem value_multiply (p x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] nonzero x) (hy : Γ ⊢[PRAAx] nonzero y) :
    Γ ⊢[PRAAx] nonzero (multiply x y) ⋏
      ZT.eq (value p (multiply x y)) (value p x + value p y) := by
  have hn := zabs_mul (Γ := Γ) (numeratorOf x) (numeratorOf y)
  have h := value_of_representation p (multiply x y) _ _ hp
    (le_congr (.eqRefl _) hn.eqSymm (RationalAlgebra.positive_product hx hy))
    (RationalArithmetic.product_denominator_positive x y) (multiply_value x y)
  have num := (val_congr p hn).eqTrans
    (val_mul hp (Common.pos_of_one_le hx) (Common.pos_of_one_le hy))
  have den := val_mul hp (Common.pos_of_one_le (denominator_positive x))
    (Common.pos_of_one_le (denominator_positive y))
  have combined : Γ ⊢[PRAAx]
      ZT.eq (⟨val p (zabs (numeratorOf x * numeratorOf y)),
        val p (RationalArithmetic.productDenominator x y)⟩ : ZT n) (value p x + value p y) :=
    (congrAdd num (.eqRefl _)).eqTrans (congrAdd (.eqRefl _) den.eqSymm)
  exact .andI h.andE₁ (ZT.derive ((ZT.toZ_eq h.andE₂).trans (ZT.toZ_eq combined)))

/-- The positive half in the finite rational prime product is the
positive part of the same signed exponent. -/
theorem place_factor_value (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] placeFactor p (zabs (numeratorOf x)) (denominatorOf x) ≐
      pw p (monus (value p x).pos (value p x).neg) :=
  congrAp2 powF
    ((congrMul (LeanProofs.IPRA.AnalyticNumberTheory.Valuation.isP_of_prime hp) (.eqRefl _)).eqTrans
      (one_mul _)) (.eqRefl _)

/-- A rational formed from two powers of the same prime has the exact
difference of their exponents as its signed valuation. -/
def ratio (p a b : PTm n) : PTm n := normalize (ZT.ofNat (pw p a)) (pw p b)
ipra_subst ratio

theorem val_prime_power (p a : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] val p (pw p a) ≐ a :=
  val_unique hp.andE₁ (AnalyticNumberTheory.Valuation.pw_pos' (Common.pos_of_two_le hp.andE₁) a)
    ((mul_comm (pw p a) one).eqTrans (one_mul (pw p a))).eqSymm (not_dvd_one hp.andE₁)

theorem value_ratio (p a b : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero (ratio p a b) ⋏ ZT.eq (value p (ratio p a b)) (⟨a,b⟩ : ZT n) := by
  have hp1 := le_trans (le_succ_self one) hp.andE₁
  have hb := pw_one_le hp1 b
  have h := value_of_representation p (ratio p a b) _ _ hp
    (le_congr (.eqRefl _) (zabs_ofNat _).eqSymm (pw_one_le hp1 a)) hb
    (normalize_preserves_value _ _ hb)
  have num := (val_congr p (zabs_ofNat (pw p a))).eqTrans (val_prime_power p a hp)
  have den := val_prime_power p b hp
  exact .andI h.andE₁ (ZT.derive ((ZT.toZ_eq h.andE₂).trans
    (ZT.toZ_eq (congrAdd num (.eqRefl b) |>.eqTrans (congrAdd (.eqRefl a) den.eqSymm)) :
      ZT.toZ Γ (⟨val p (zabs (ZT.ofNat (pw p a))), val p (pw p b)⟩ : ZT n) =
        ZT.toZ Γ (⟨a,b⟩ : ZT n))))

private theorem one_value (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero scalarOne ⋏ ZT.eq (value p scalarOne) (ZT.ofNat zero) := by
  have h := value_of_representation p (scalarOne : PTm n) one (ZT.ofNat one) hp
    (le_congr (.eqRefl _) (zabs_ofNat one).eqSymm (le_refl one)) (le_refl one)
    (normalize_preserves_value _ _ (le_refl one))
  have v := (val_congr p (zabs_ofNat one)).eqTrans (val_one hp.andE₁)
  have e : Γ ⊢[PRAAx] ZT.eq (⟨val p (zabs (ZT.ofNat one)), val p one⟩ : ZT n) (ZT.ofNat zero) :=
    (congrAdd v (.eqRefl zero)).eqTrans (congrAdd (.eqRefl zero) (val_one hp.andE₁).eqSymm)
  exact .andI h.andE₁ (ZT.derive ((ZT.toZ_eq h.andE₂).trans (ZT.toZ_eq e)))

def powerLaw (p x k : PTm n) : Fm PTm n :=
  nonzero (power x k) ⋏ ZT.eq (value p (power x k)) (ZT.ofNat k * value p x)
ipra_subst powerLaw

private theorem value_of_code_eq {p x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] ZT.eq (value p x) (value p y) := by
  have v := Prf.eqSubst (Γ := Γ) (Ax := PRAAx) (ZT.eq (value (var 0) (var 1)) (value (var 0) (var 2)) : Fm PTm 3)
    ![p,x,x] ![p,x,y] (fun i => by fin_cases i <;> first | exact h | exact .eqRefl _)
    (by simpa only [ZT.subst_eq, subst_value, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using (ZT.derive (Γ := Γ) (rfl :
        ZT.toZ Γ (value p x) = ZT.toZ Γ (value p x))))
  simpa only [ZT.subst_eq, subst_value, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using v

private theorem nonzero_of_code_eq {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y)
    (hy : Γ ⊢[PRAAx] nonzero y) : Γ ⊢[PRAAx] nonzero x := by
  simpa only [subst_nonzero, Syn.subst_var, Matrix.cons_val_zero] using
    Prf.eqSubst (nonzero (var 0) : Fm PTm 1) ![y] ![x] (fun i => by fin_cases i; exact h.eqSymm)
      (by simpa only [subst_nonzero, Syn.subst_var, Matrix.cons_val_zero] using hy)

/-- Arbitrarily many copies of a nonzero rational contribute its
valuation with their numerical multiplicity. -/
theorem value_power (p x k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] nonzero x) :
    Γ ⊢[PRAAx] powerLaw p x k := by
  have all : Γ ⊢[PRAAx] .all (powerLaw (Syn.shift p) (Syn.shift x) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,trivial⟩) [subst_powerLaw]
    · have h := one_value p hp
      have e := power_zero (Γ := Γ) x
      refine .andI (nonzero_of_code_eq e h.andE₁) (ZT.derive ?_)
      have a := ZT.toZ_eq (value_of_code_eq (p := p) e)
      have b := ZT.toZ_eq h.andE₂
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, map_zero] at b ⊢
      rw [a, b]; ring
    · let p' := Syn.shift p
      let x' := Syn.shift x
      let j : PTm (n+1) := var 0
      let Δ := powerLaw p' x' j :: Γ.map Fm.shift
      have hs : Δ ⊢[PRAAx] prime p' := by
        simpa only [Δ,p',Fm.shift,AnalyticNumberTheory.Fermat.subst_prime,Syn.shift] using hp.shift.wk
      have hn : Δ ⊢[PRAAx] nonzero x' := by
        simpa only [Δ,x',Fm.shift,subst_nonzero,Syn.shift] using hx.shift.wk
      have ih : Δ ⊢[PRAAx] powerLaw p' x' j := Prf.hyp0
      have h := value_multiply _ _ _ hs ih.andE₁ hn
      have e := power_succ (Γ := Δ) x' j
      refine .andI (nonzero_of_code_eq e h.andE₁) (ZT.derive ?_)
      rw [ZT.toZ_eq (value_of_code_eq (p := p') e), ZT.toZ_eq h.andE₂, ZT.toZ_add,
        ZT.toZ_eq ih.andE₂]
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_succ, map_add, map_one]
      ring
  simpa only [subst_powerLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE k

/-- The negative half is carried separately, preserving cancellation
between local factors above the same rational prime. -/
theorem place_factor_of_value (p x : PTm n) (v : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] ZT.eq (value p x) v) :
    Γ ⊢[PRAAx] placeFactor p (zabs (numeratorOf x)) (denominatorOf x) ≐
      pw p (monus v.pos v.neg) :=
  (place_factor_value p x hp).eqTrans (congrAp2 powF (positivePart_congr h) (.eqRefl _))

theorem inverse_place_factor_of_value (p x : PTm n) (v : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] ZT.eq (value p x) v) :
    Γ ⊢[PRAAx] placeFactor p (denominatorOf x) (zabs (numeratorOf x)) ≐
      pw p (monus v.neg v.pos) := by
  have e := (congrMul (AnalyticNumberTheory.Valuation.isP_of_prime hp) (.eqRefl _)).eqTrans
    (one_mul (monus (value p x).neg (value p x).pos))
  exact congrAp2 powF (e.eqTrans (negativePart_congr h)) (.eqRefl _)

theorem value_ratio_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (prime (var 0) ⟶ nonzero (ratio (var 0) (var 1) (var 2)) ⋏
      ZT.eq (value (var 0) (ratio (var 0) (var 1) (var 2))) (⟨var 1,var 2⟩ : ZT 3)) :=
  closeUniv 3 (.impI (value_ratio _ _ _ Prf.hyp0))

theorem value_power_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (prime (var 0) ⟶ nonzero (var 1) ⟶ powerLaw (var 0) (var 1) (var 2)) :=
  closeUniv 3 (.impI (.impI (value_power _ _ _ Prf.hyp1 Prf.hyp0)))

theorem value_multiply_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (prime (var 0) ⟶ nonzero (var 1) ⟶ nonzero (var 2) ⟶
      nonzero (multiply (var 1) (var 2)) ⋏
        ZT.eq (value (var 0) (multiply (var 1) (var 2))) (value (var 0) (var 1) + value (var 0) (var 2))) :=
  closeUniv 3 (.impI (.impI (.impI (value_multiply _ _ _ Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.Analysis.RationalPrimeValuation
