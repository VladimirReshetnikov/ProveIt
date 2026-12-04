import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation
import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.Foundations.GuardedTotalization
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.ModArith

/-! Compute the scaled reciprocal of the original pairing
denominator at any prime-power precision. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthDiagonalWeights

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val cof_eq cof_not_dvd cof_eq_succ_pred pw_pos')
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq rem_mul_congr_both rem_mul_right_congr
  bezout_reduced₁ bezout_reduced₂)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)

set_option autoImplicit false
set_option maxHeartbeats 430000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def inverseCoefficient (u q : PTm k) : PTm k :=
  let U := Bezout.cur one zero (succ q) u q
  let V := Bezout.cur zero one (succ q) u q
  sel (eqb (one + V*q) (U*u)) U (U*pred q)
private theorem subst_inverseCoefficient {n : ℕ} (σ : Fin k → PTm n) (u q : PTm k) :
    Syn.subst σ (inverseCoefficient u q) = inverseCoefficient (Syn.subst σ u) (Syn.subst σ q) := by
  simp only [inverseCoefficient, sel, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, subst_eqb,
    Bezout.subst_cur, PTm.subst_pred, one, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ]

/-- The unsigned inverse coefficient from the exact Bézout computation,
reduced at the prescribed modulus. -/
def inverseResidue (u q : PTm k) : PTm k := rem (inverseCoefficient u q) q
ipra_subst inverseResidue [rem, subst_ap2, subst_inverseCoefficient]

private theorem inverse_coefficient_mul (u q : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hg : Γ ⊢[PRAAx] gcd u q ≐ one) :
    Γ ⊢[PRAAx] rem (inverseCoefficient u q * u) q ≐ rem one q := by
  let U := Bezout.cur one zero (succ q) u q
  let V := Bezout.cur zero one (succ q) u q
  let f := one + V*q
  let g := U*u
  refine .orE (eq_or_ne f g) ?_ ?_
  · let Δ := (f ≐ g) :: Γ
    have test : Δ ⊢[PRAAx] f ≐ g := Prf.hyp0
    have read : Δ ⊢[PRAAx] inverseCoefficient u q ≐ U := sel_one (eqb_of_eq test)
    refine (congrAp2 remF (congrMul read (.eqRefl u)) (.eqRefl q)).eqTrans ?_
    dsimp only [f, g] at test
    exact rem_eq_of_eq hq.wk (k₁ := zero) (k₂ := V) (by ipra_lc -natEq test)
  · let Δ := neg (f ≐ g) :: Γ
    have off : Δ ⊢[PRAAx] neg (f ≐ g) := Prf.hyp0
    have read : Δ ⊢[PRAAx] inverseCoefficient u q ≐ U*pred q := sel_zero (eqb_of_ne off)
    refine (congrAp2 remF (congrMul read (.eqRefl u)) (.eqRefl q)).eqTrans ?_
    refine .orE (bezout_at (Γ := Δ) u q) ?_ ?_
    · have test : (gcd u q + V*q ≐ U*u) :: Δ ⊢[PRAAx] f ≐ g :=
        (congrAdd hg.wk.wk (.eqRefl (V*q))).eqSymm.eqTrans Prf.hyp0
      exact .botE _ (off.wk.impE test)
    · have key := bezout_reduced₂ (Common.succ_pos (Γ := (gcd u q + U*u ≐ V*q) :: Δ) zero)
        Prf.hyp0 hg.wk.wk (one_mul u).eqSymm (one_mul q).eqSymm hq.wk.wk
      exact rem_eq_of_eq hq.wk.wk (k₁ := one) (k₂ := V*pred q)
        (key.eqTrans (congrAdd (.eqRefl one) (mul_comm (V*pred q) q)))

/-- The computed inverse pays exactly one in the prescribed modulus. -/
theorem inverse_residue_mul (u q : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hg : Γ ⊢[PRAAx] gcd u q ≐ one) :
    Γ ⊢[PRAAx] rem (inverseResidue u q * u) q ≐ rem one q :=
  (rem_mul_right_congr u hq (rem_rem' _ hq)).eqTrans (inverse_coefficient_mul u q hq hg)

private theorem cofactor_coprime_at_precision (p b h : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] gcd (quo b (pw p (val p b))) (pw p h) ≐ one := by
  let u := quo b (pw p (val p b))
  have h₂ := hp.andE₁
  have hu : Γ ⊢[PRAAx] u ≐ succ (pred u) := cof_eq_succ_pred h₂ hb
  exact AnalyticNumberTheory.Totient.coprime_pow hu (gcd_comm_one hu (gcd_prime hp (cof_not_dvd h₂ hb))) h

/-- The finite scaled reciprocal of the pairing denominator b'.
The valuation is removed before inversion in the original modulus. -/
def pairingWeight (p h R b : PTm k) : PTm k :=
  let t := val p b
  let u := quo b (pw p t)
  let q := pw p h
  rem (pw p (monus R t) * inverseResidue u q) q
ipra_subst pairingWeight [val, Search.mu, rem, quo, pw, subst_ap2, subst_pairT, subst_inverseResidue,
  PTm.subst_mul, PTm.subst_monus]

/-- At the actual original valuation budget, the diagonal factor and
its original denominator multiply to the prescribed scalar. -/
theorem pairing_weight_mul_denominator (p h R b : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (budget : Γ ⊢[PRAAx] le (val p b) R) :
    Γ ⊢[PRAAx] rem (pairingWeight p h R b * b) (pw p h) ≐ rem (pw p R) (pw p h) := by
  let t := val p b
  let u := quo b (pw p t)
  let q := pw p h
  let inv := inverseResidue u q
  let s := pw p (monus R t)
  let z := s * pw p t
  have h₂ := hp.andE₁
  have hq := pw_pos' (prime_eq_succ_pred hp) h
  have weight := inverse_residue_mul u q hq (cofactor_coprime_at_precision p b h hp hb)
  have eqB : Γ ⊢[PRAAx] b ≐ pw p t * u := cof_eq h₂
  have join : Γ ⊢[PRAAx] (s * inv) * b ≐ (inv*u) * z := by
    refine (congrMul (.eqRefl (s*inv)) eqB).eqTrans ?_
    dsimp [z]
    ipra_ring
  have exp : Γ ⊢[PRAAx] z ≐ pw p R := by
    have add : Γ ⊢[PRAAx] monus R t + t ≐ R :=
      (add_comm _ _).eqTrans (eq_add_of_le budget).eqSymm
    exact (pw_add p (monus R t) t).eqSymm.eqTrans (congrAp2 powF add (.eqRefl p))
  exact (rem_mul_right_congr b hq (rem_rem' _ hq)).eqTrans
    ((congrAp2 remF join (.eqRefl q)).eqTrans
      ((rem_mul_right_congr z hq weight).eqTrans
        (congrAp2 remF ((one_mul z).eqTrans exp) (.eqRefl q))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthDiagonalWeights
