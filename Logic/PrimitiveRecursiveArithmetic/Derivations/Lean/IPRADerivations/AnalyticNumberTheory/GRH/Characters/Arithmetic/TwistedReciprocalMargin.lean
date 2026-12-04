import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticSmoothingReciprocal
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.MeanZeroBridge
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order
import IPRADerivations.Foundations.EmptyWindow

/-!
# The literal twisted quadratic character has a finite reciprocal margin

The already-computed negative mass is the product of half the odd prime
and the totient of the principal modulus. Its positivity makes the bounded
search return an actual negative residue. The unit-factor law and the joint
bit bound give the required unit and sign, so the finite reciprocal margin
needs no separately supplied negative residue.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (eq_of_eqb_ne)
open LeanProofs.IPRA.Foundations.BoundedReflection (exB ex_cases ex_elim ex_none wit one_ne_zero)

set_option autoImplicit false

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem half_odd_prime_positive {d : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) : Γ ⊢[PRAAx] le one (half d) := by
  refine .orE (zero_or_succ (half d)) ?_ (Common.one_le_of_pos Prf.hyp0)
  have e := (odd_of ho.wk).eqTrans
    ((congrAdd (mul_eq_zero_of_right Prf.hyp0) (.eqRefl one)).eqTrans (zero_add one))
  exact le_lt_absurd _ hp.andE₁.wk (lt_congr e.eqSymm (.eqRefl _) (le_refl two))

/-- Search the actual negative table of the twisted character below its modulus. -/
def twistedNegativeUnit (d Q : PTm k) : PTm k := wit quadTwistM (d * Q) (quadTwistPar d Q)

/-- For an odd prime coprime to the principal modulus, the bounded search returns a negative unit. -/
theorem twisted_negative_unit {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hQ : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    let u := twistedNegativeUnit d Q
    let q := d * Q
    let t := quadTwistPar d Q
    Γ ⊢[PRAAx] lt u q ⋏ (gcd u q ≐ one) ⋏
      (inst2 quadTwistP u t ≐ zero) ⋏ (inst2 quadTwistM u t ≐ one) := by
  let q := d * Q
  let t := quadTwistPar d Q
  let u := twistedNegativeUnit d Q
  have count := (twist_sumM hp hQ hc).eqTrans
    (congrMul (quad_orth_neg hp ho) (ga_unit_mass Q))
  have countPos := le_congr (.eqRefl _) count.eqSymm
    (Common.one_le_mul _ _ (half_odd_prime_positive hp ho)
      (Common.one_le_of_pos (AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hQ))))
  have some : Γ ⊢[PRAAx] exB quadTwistM q t ≐ one := by
    refine .orE (ex_cases quadTwistM q t) ?_ Prf.hyp0
    have no : (exB quadTwistM q t ≐ zero) :: Γ ⊢[PRAAx] exB quadTwistM q t ≐ zero := Prf.hyp0
    have z : (exB quadTwistM q t ≐ zero) :: Γ ⊢[PRAAx] ap2 (sumF quadTwistM) q t ≐ zero := by
      refine sum_zero_of_bounded quadTwistM t q (.allI (.impI ?_))
      have no' : ((exB quadTwistM q t ≐ zero) :: Γ).map Fm.shift ⊢[PRAAx]
          exB quadTwistM (Syn.shift q) (Syn.shift t) ≐ zero := by
        simpa [Fm.shift, Syn.shift, exB, Foundations.BoundedReflection.allB] using no.shift
      exact ex_none quadTwistM no'.wk Prf.hyp0
    exact lt_zero_absurd _ (le_congr (.eqRefl _) z countPos.wk)
  have found := ex_elim quadTwistM some
  have hu : Γ ⊢[PRAAx] lt u q := found.andE₁
  have b := Prf.allE u (twist_bound hp hQ)
  have f := Prf.allE u (twist_unit_factorM hp hQ)
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, PTm.subst_add, PTm.subst_mul,
    subst_inst2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at b f
  have bits := Prf.impE b hu
  have factor := Prf.impE f hu
  have minusOne := le_antisymm (le_trans (le_add_left _ _) bits)
    (Foundations.EmptyWindow.pos_of_ne found.andE₂)
  have plusZero := le_antisymm
    (le_of_add_le_add_right (le_congr (congrAdd (.eqRefl _) minusOne) (zero_add one).eqSymm bits))
    (zero_le _)
  have unit : Γ ⊢[PRAAx] gcd u q ≐ one := by
    refine eq_of_eqb_ne (.impI ?_)
    have z : (eqb (gcd u q) one ≐ zero) :: Γ ⊢[PRAAx] inst2 gaUnitB u q ≐ zero := by
      rw [inst2_gaUnitB]
      exact Prf.hyp0
    exact one_ne_zero _ (minusOne.wk.eqSymm.eqTrans (factor.wk.eqTrans (mul_eq_zero_of_left z)))
  exact .andI hu (.andI unit (.andI plusZero minusOne))

/-- The factorial-cleared margin for the actual principal-twisted quadratic row. -/
theorem twisted_finite_reciprocal_margin {d Q Y : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hQ : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one)
    (hY : Γ ⊢[PRAAx] le (num 4 * ((d * Q) * (d * Q))) Y) :
    let q := d * Q
    let t := quadTwistPar d Q
    let T := (reciprocalCharacter quadTwistP quadTwistM).sum Y (pairT Y (pairT q t))
    Γ ⊢[PRAAx] le (num 3 * fact Y + num 8 * q * T.neg) (num 8 * q * T.pos) := by
  obtain ⟨hP, hM, hb, h1P, h1M⟩ := twist_char hp ho hQ
  have q := le_trans hp.andE₁ (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left d hQ))
  have u := twisted_negative_unit hp ho hQ hc
  exact real_char_finite_reciprocal_margin quadTwistP quadTwistM q hP hM hb h1P h1M
    u.andE₂.andE₁ u.andE₁ u.andE₂.andE₂.andE₁ u.andE₂.andE₂.andE₂ hY

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
