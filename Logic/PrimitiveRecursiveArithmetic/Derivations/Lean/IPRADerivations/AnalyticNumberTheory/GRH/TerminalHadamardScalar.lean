import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalScalarPowerGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic

/-!
# The scalar inequality in the Hadamard induction

Use the original rational multiplication and power programs. A
positive rational is canceled by multiplying by its actual positive
reciprocal fraction, with both numerator and denominator witnesses
carried inside arithmetic.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHadamardScalar

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArgmin (rationalLE rationalEq rationalLE_congr denominator_positive eq_le transitive)
open RationalArithmetic (multiply multiply_guard multiply_monotone represents)
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr multiply_monotone_right positive_product)
open RationalRepresentations (represents_multiply)
open RationalGaussianEmbedding
  (scalarZero scalarOne scalar_zero_represents embed embed_multiply embed_one embed_canonical
    rational_equal_of_embed scalar_recode_equal)
open RationalScalarPowerGaussianEmbedding (power powerF power_zero power_succ power_canonical power_embedding)
open GaussianPositiveRealArithmetic (sign numerator natural_representation)
open GaussianRationalL1 (nonnegative_of_representation nonnegative_of_lower)
open GaussianRationalHorner (scalar_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open RationalNormalForm (wellFormed normalize_fixed_point normalize_well_formed)
open RationalIntegerNormalization (normalize normalize_preserves_value)

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scalar_one_rep : Γ ⊢[PRAAx] represents (scalarOne : PTm n) (ZT.ofNat one) one :=
  normalize_preserves_value _ _ (le_refl one)

private theorem scalar_one_mul (a : PTm n) : Γ ⊢[PRAAx] rationalEq (multiply scalarOne a) a :=
  rational_equal_of_embed _ _ ((embed_multiply _ _).eqTrans
    ((qmul_congr embed_one (.eqRefl _)).eqTrans (one_mul_canonical _ (embed_canonical _))))

/-- Positive-factor cancellation for the original rational order.
The two compared operands may be signed and need no canonicality guard. -/
theorem cancel_positive_rational_factor (c a b N E : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hE : Γ ⊢[PRAAx] le one E)
    (hc : Γ ⊢[PRAAx] represents c (ZT.ofNat N) E)
    (h : Γ ⊢[PRAAx] rationalLE (multiply c a) (multiply c b)) : Γ ⊢[PRAAx] rationalLE a b := by
  let inv := normalize (ZT.ofNat E) N
  have invRead : Γ ⊢[PRAAx] represents inv (ZT.ofNat E) N := normalize_preserves_value _ _ hN
  have unit : Γ ⊢[PRAAx] multiply inv c ≐ scalarOne := by
    have rep := represents_multiply _ _ _ _ _ _ invRead hc
    apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (multiply_guard inv c)
      (normalize_well_formed _ _ (le_refl one)) rep scalar_one_rep
      (positive_product hN hE) (le_refl one)
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, Q.mk_one, map_mul, map_one]
    ring
  have invSign : Γ ⊢[PRAAx] sign inv := nonnegative_of_representation _ _ _ hN invRead
  have lower := multiply_monotone inv _ _ invSign h
  have twice (x : PTm n) : Γ ⊢[PRAAx] multiply inv (multiply c x) ≐ multiply scalarOne x :=
    (multiply_associative _ _ _).eqSymm.eqTrans (multiply_congr unit (.eqRefl _))
  exact transitive (eq_le (scalar_one_mul a).eqSymm)
    (transitive (rationalLE_congr (twice a) (twice b) lower) (eq_le (scalar_one_mul b)))

private def powerRepresentation (q A B k : PTm n) : Fm PTm n :=
  represents (power q k) (ZT.ofNat (pw A k)) (pw B k)

ipra_subst powerRepresentation [ZT.subst_ofNat, pw]

private theorem power_representation_step (q A B k : PTm n)
    (hq : Γ ⊢[PRAAx] represents q (ZT.ofNat A) B) (ih : Γ ⊢[PRAAx] powerRepresentation q A B k) :
    Γ ⊢[PRAAx] powerRepresentation q A B (succ k) := by
  have rep := represents_multiply _ _ _ _ _ _ ih hq
  apply scalar_congr (power_succ q k).eqSymm (h := rep)
  · apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul, natEq (pw_succ (Γ := Γ) A k)]
  · exact (pw_succ B k).eqSymm

/-- A natural raw fraction supplies the exact numerator and denominator
powers of the original rational power program. -/
theorem rational_power_representation (q A B k : PTm n)
    (hq : Γ ⊢[PRAAx] represents q (ZT.ofNat A) B) :
    Γ ⊢[PRAAx] represents (power q k) (ZT.ofNat (pw A k)) (pw B k) := by
  change Γ ⊢[PRAAx] powerRepresentation q A B k
  have hs : Γ.map Fm.shift ⊢[PRAAx]
      represents (Syn.shift q) (ZT.ofNat (Syn.shift A)) (Syn.shift B) := by
    simpa only [Fm.shift, Syn.shift, RationalArithmetic.subst_represents, ZT.subst_ofNat] using hq.shift
  have all : Γ ⊢[PRAAx] .all (powerRepresentation (Syn.shift q) (Syn.shift A) (Syn.shift B) (var 0)) := by
    ipra_qfind [subst_powerRepresentation]
    · apply scalar_congr (power_zero q).eqSymm (h := scalar_one_rep)
      · apply ZT.derive
        simp only [ZT.toZ_ofNat, natEq (pw_zero (Γ := Γ) A)]
      · exact (pw_zero B).eqSymm
    · exact power_representation_step _ _ _ _ hs.wk Prf.hyp0
  simpa only [subst_powerRepresentation, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE k

/-- A nonnegative numerator stays nonnegative under the original
rational power program. -/
theorem power_sign (q k : PTm n) (hq : Γ ⊢[PRAAx] sign q) : Γ ⊢[PRAAx] sign (power q k) :=
  nonnegative_of_representation _ _ _ (pw_one_le (denominator_positive q) k)
    (rational_power_representation q _ _ _ (natural_representation q hq))

/-- The same power code preserves a nonnegative lower bound, also
for a zero base or a zero exponent. -/
theorem power_nonnegative (q k : PTm n) (hq : Γ ⊢[PRAAx] rationalLE scalarZero q) :
    Γ ⊢[PRAAx] rationalLE scalarZero (power q k) := by
  have hz : Γ ⊢[PRAAx] sign (scalarZero : PTm n) :=
    nonnegative_of_representation _ zero one (le_refl one) (scalar_zero_represents one)
  have hSign := nonnegative_of_lower scalarZero q hz hq
  have rep := rational_power_representation q _ _ k (natural_representation q hSign)
  exact GaussianRationalMetric.comparison_of_cleared _ _ zero _ one _ (le_refl one)
    (pw_one_le (denominator_positive q) k) (scalar_zero_represents one) rep
    (le_congr (mul_zero _).eqSymm (Common.mul_one_right _).eqSymm (zero_le _))

private theorem canonical_equal_of_embed (a b : PTm n)
    (ha : Γ ⊢[PRAAx] wellFormed a) (hb : Γ ⊢[PRAAx] wellFormed b)
    (h : Γ ⊢[PRAAx] embed a ≐ embed b) : Γ ⊢[PRAAx] a ≐ b :=
  (normalize_fixed_point a ha).eqSymm.eqTrans
    ((scalar_recode_equal a b (rational_equal_of_embed a b h)).eqTrans (normalize_fixed_point b hb))

/-- Multiplicativity for the original rational power output codes. -/
theorem rational_power_product (a b k : PTm n) : Γ ⊢[PRAAx]
    power (multiply a b) k ≐ multiply (power a k) (power b k) := by
  apply canonical_equal_of_embed _ _ (power_canonical _ _) (multiply_guard _ _)
  exact (power_embedding _ _).eqTrans
    ((congrAp2 GaussianRationalReciprocal.powerF (.eqRefl k) (embed_multiply a b)).eqTrans
      ((GaussianRationalPowerAlgebra.power_product _ _ _).eqTrans
        ((qmul_congr (power_embedding a k).eqSymm (power_embedding b k).eqSymm).eqTrans
          (embed_multiply (power a k) (power b k)).eqSymm)))

/-- Adding exponents for the original rational power output codes. -/
theorem rational_power_add (a i j : PTm n) : Γ ⊢[PRAAx]
    power a (i+j) ≐ multiply (power a i) (power a j) := by
  apply canonical_equal_of_embed _ _ (power_canonical _ _) (multiply_guard _ _)
  exact (power_embedding _ _).eqTrans ((GaussianRationalPowerAlgebra.power_add _ _ _).eqTrans
    ((qmul_congr (power_embedding a i).eqSymm (power_embedding a j).eqSymm).eqTrans (embed_multiply _ _).eqSymm))

theorem rational_power_square (a k : PTm n) : Γ ⊢[PRAAx] power (multiply a a) k ≐ power a (two*k) :=
  (rational_power_product a a k).eqTrans ((rational_power_add a k k).eqSymm.eqTrans
    (congrAp2 powerF (by ipra_ring) (.eqRefl a)))

/-- The induction bound with the same rational powers as the
coefficient and determinant identities. Every numerical exponent
and every rational input remain open in the iPRA derivation. -/
theorem hadamard_scalar_step (d L D R k : PTm n)
    (hd : Γ ⊢[PRAAx] lt (numeratorOf d).neg (numeratorOf d).pos)
    (hcap : Γ ⊢[PRAAx] rationalLE d L)
    (heq : Γ ⊢[PRAAx] rationalEq (multiply (power d (two*k)) D) (multiply d R))
    (hR : Γ ⊢[PRAAx] rationalLE R (power (multiply (multiply d d) L) k)) :
    Γ ⊢[PRAAx] rationalLE D (power L (succ k)) := by
  let c := power d (two*k)
  let p := power L k
  have hdSign : Γ ⊢[PRAAx] sign d := le_of_lt hd
  have hLSign := nonnegative_of_lower d L hdSign hcap
  have product : Γ ⊢[PRAAx] power (multiply (multiply d d) L) k ≐ multiply c p :=
    (rational_power_product (multiply d d) L k).eqTrans
      (multiply_congr (rational_power_square d k) (.eqRefl p))
  have reordered : Γ ⊢[PRAAx] multiply d (power (multiply (multiply d d) L) k) ≐ multiply c (multiply d p) :=
    (multiply_congr (.eqRefl d) product).eqTrans ((multiply_associative d c p).eqSymm.eqTrans
      ((multiply_congr (multiply_commutative d c) (.eqRefl p)).eqTrans (multiply_associative c d p)))
  have scaled := transitive (eq_le heq) (rationalLE_congr (.eqRefl _) reordered (multiply_monotone d _ _ hdSign hR))
  have hNum : Γ ⊢[PRAAx] le one (numerator d) := Common.one_le_monus_of_lt _ _ hd
  have canceled := cancel_positive_rational_factor c D (multiply d p)
    (pw (numerator d) (two*k)) (pw (denominatorOf d) (two*k))
    (pw_one_le hNum _) (pw_one_le (denominator_positive d) _)
    (rational_power_representation d _ _ _ (natural_representation d hdSign)) scaled
  have hP : Γ ⊢[PRAAx] sign p := power_sign L k hLSign
  exact transitive canceled (rationalLE_congr (.eqRefl _)
    ((multiply_commutative L p).eqTrans (power_succ L k).eqSymm)
    (multiply_monotone_right d L p hP hcap))

theorem actual_hadamard_scalar_step_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (lt (numeratorOf (var 0)).neg (numeratorOf (var 0)).pos ⟶ rationalLE (var 0) (var 1) ⟶
      rationalEq (multiply (power (var 0) (two*var 4)) (var 2)) (multiply (var 0) (var 3)) ⟶
      rationalLE (var 3) (power (multiply (multiply (var 0) (var 0)) (var 1)) (var 4)) ⟶
      rationalLE (var 2) (power (var 1) (succ (var 4)))) :=
  closeUniv 5 (.impI (.impI (.impI (.impI (hadamard_scalar_step _ _ _ _ _
    Prf.hyp0.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHadamardScalar
