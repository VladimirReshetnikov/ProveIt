import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInertPrimeNorm

/-!
# The ramified Gaussian valuation from the two cleared coordinates

Remove their common power of two. At least one resulting coordinate
is odd. The sum of their squares has valuation one if both are odd,
and valuation zero if only one is odd. The signed common-denominator
correction gives the valuation normalized by the uniformizer 1+i.
The squared rational norm carries this valuation with residue degree
one, so no presented local matrix profile is needed at two.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalRamifiedPrimeNorm

open_ipra
open GaussianRationalInertPrimeNorm (coordinateExponent reducedCoordinate primitive_coordinates)
open GaussianRationalMetric (qnormSq qnormSq_represents)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalReciprocal (normNumerator)
open GaussianRationalHorner (canonical qzero)
open ComplexLogarithmRemainder (re im normSq normSq_eval)
open RationalPrimeValuation (value nonzero value_of_representation val_prime_power)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_congr val_mul val_unique)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (pos_of_eq_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.TwoSquaresValuation (decomp_alg dbl)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat zabs_sq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem odd_form_is_unit {x k : PTm n} (h : Γ ⊢[PRAAx] x ≐ two*k+one) :
    Γ ⊢[PRAAx] neg (dvd two x) :=
  .impI (even_ne_odd _ ((eq_of_dvd Prf.hyp0).eqSymm.eqTrans h.wk))

private theorem parity_of_unit {x : PTm n} (h : Γ ⊢[PRAAx] neg (dvd two x)) :
    Γ ⊢[PRAAx] par x ≐ one := by
  refine .orE (par_cases x) ?_ Prf.hyp0
  have e : (par x ≐ zero) :: Γ ⊢[PRAAx] x ≐ two * half x := (half_par x).eqTrans ((congrAdd (.eqRefl _) Prf.hyp0).eqTrans (add_zero _))
  exact .botE _ (.impE h.wk (dvd_of_eq e))

private theorem primitive_norm_odd_first (a b t : PTm n)
    (ha : Γ ⊢[PRAAx] par a ≐ one) (he : Γ ⊢[PRAAx] a*a+b*b ≐ t)
    (ht : Γ ⊢[PRAAx] t ≐ succ (pred t)) : Γ ⊢[PRAAx] val two t ≐ par a * par b := by
  let u := half a
  let v := half b
  have hA : Γ ⊢[PRAAx] a ≐ two*u+one :=
    (half_par a).eqTrans (congrAdd (.eqRefl _) ha)
  refine .orE (par_cases b) ?_ ?_
  · let Δ := (par b ≐ zero) :: Γ
    have hB : Δ ⊢[PRAAx] b ≐ two*v :=
      (half_par b).eqTrans ((congrAdd (.eqRefl _) Prf.hyp0).eqTrans (add_zero _))
    have sum : Δ ⊢[PRAAx] t ≐ two*(two*(u*u+u+v*v))+one := by
      have a' := natEq (hA.wk : Δ ⊢[PRAAx] a ≐ two*u+one)
      have b' := natEq hB
      have h' := natEq (he.wk : Δ ⊢[PRAAx] a*a+b*b ≐ t)
      apply deriveNat
      have t₂ := natEq (succ_eq_add_one (Γ := Δ) one)
      simp only [Q.mk_mul,Q.mk_add,map_mul,map_add,Q.mk_one,map_one] at a' b' h' t₂ ⊢
      rw [← h',a',b',t₂]
      ring
    have h₀ := val_unique (le_refl (Γ := Δ) two) ht.wk
      ((one_mul t).eqSymm.eqTrans (congrMul (pw_zero two).eqSymm (.eqRefl t))) (odd_form_is_unit sum)
    exact h₀.eqTrans (mul_eq_zero_of_right (a := par a) Prf.hyp0).eqSymm
  · let Δ := (par b ≐ one) :: Γ
    let C := two*(u*u+u+v*v+v)+one
    have hB : Δ ⊢[PRAAx] b ≐ two*v+one := (half_par b).eqTrans (congrAdd (.eqRefl _) Prf.hyp0)
    have sum : Δ ⊢[PRAAx] t ≐ two*C := by
      have a' := natEq (hA.wk : Δ ⊢[PRAAx] a ≐ two*u+one)
      have b' := natEq hB
      have h' := natEq (he.wk : Δ ⊢[PRAAx] a*a+b*b ≐ t)
      apply deriveNat
      have t₂ := natEq (succ_eq_add_one (Γ := Δ) one)
      simp only [C,Q.mk_mul,Q.mk_add,map_mul,map_add,Q.mk_one,map_one] at a' b' h' t₂ ⊢
      rw [← h',a',b',t₂]
      ring
    have h₁ := val_unique (le_refl (Γ := Δ) two) ht.wk
      (sum.eqTrans (congrMul (pw_one two).eqSymm (.eqRefl C))) (odd_form_is_unit (.eqRefl C))
    exact h₁.eqTrans ((congrMul ha.wk Prf.hyp0).eqTrans (one_mul one)).eqSymm

/-- The computed exponent of two in the norm of an integral pair. -/
def integralNormExponent (a b : PTm n) : PTm n :=
  two * coordinateExponent two a b +
    par (reducedCoordinate two a b a) * par (reducedCoordinate two a b b)

theorem sum_of_squares_valuation (a b t : PTm n) (he : Γ ⊢[PRAAx] a*a+b*b ≐ t)
    (ht : Γ ⊢[PRAAx] t ≐ succ (pred t)) : Γ ⊢[PRAAx] val two t ≐ integralNormExponent a b := by
  let k := coordinateExponent two a b
  let u := reducedCoordinate two a b a
  let v := reducedCoordinate two a b b
  let w := u*u+v*v
  have factors := primitive_coordinates two a b t (le_refl two) he ht
  have e : Γ ⊢[PRAAx] t ≐ pw two (two*k) * w :=
    decomp_alg he factors.andE₁ factors.andE₂.andE₁ (Common.pw_double two k)
  have pwpos := pw_pos' (Common.pos_of_two_le (Γ := Γ) (le_refl two)) (two*k)
  have hw := pos_of_eq_mul ht e
  have prim : Γ ⊢[PRAAx] val two w ≐ par u * par v := by
    refine .orE factors.andE₂.andE₂ ?_ ?_
    · exact primitive_norm_odd_first u v w (parity_of_unit Prf.hyp0) (.eqRefl w) hw.wk
    · exact (primitive_norm_odd_first v u w (parity_of_unit Prf.hyp0) (add_comm _ _) hw.wk).eqTrans (mul_comm _ _)
  exact (val_congr two e).eqTrans ((val_mul prime_two pwpos hw).eqTrans
    (congrAdd (val_prime_power two (two*k) prime_two) prim))

/-- Valuation normalized by 1+i on the original Gaussian rational. -/
def coefficientValuation (q : PTm n) : ZT n :=
  let z := rawGaussian q
  ⟨integralNormExponent (zabs (re z)) (zabs (im z)), two * val two (rawDen q)⟩

theorem squared_norm_valuation (q : PTm n) (hc : Γ ⊢[PRAAx] canonical q)
    (hn : Γ ⊢[PRAAx] neg (q ≐ qzero)) :
    Γ ⊢[PRAAx] nonzero (qnormSq q) ⋏ ZT.eq (value two (qnormSq q)) (coefficientValuation q) := by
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
  have base := value_of_representation two (qnormSq q) (D*D) (ZT.ofNat t) prime_two
    (le_congr (.eqRefl _) (zabs_ofNat t).eqSymm ht)
    (RationalAlgebra.positive_product hD hD) (qnormSq_represents q z D hD (raw_represents q))
  have num := (val_congr two (zabs_ofNat t)).eqTrans
    (sum_of_squares_valuation A B t eq (Common.pos_of_one_le ht))
  have den := (val_mul prime_two (Common.pos_of_one_le hD) (Common.pos_of_one_le hD)).eqTrans
    (dbl (val two D)).eqSymm
  refine .andI base.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq base.andE₂]
  simp only [coefficientValuation,ZT.toZ]
  rw [natEq num,natEq den]

theorem squared_norm_valuation_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
    (canonical (var 0) ⟶ neg (var 0 ≐ qzero) ⟶ nonzero (qnormSq (var 0)) ⋏
      ZT.eq (value two (qnormSq (var 0))) (coefficientValuation (var 0))) :=
  closeUniv 1 (.impI (.impI (squared_norm_valuation _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.Analysis.GaussianRationalRamifiedPrimeNorm
