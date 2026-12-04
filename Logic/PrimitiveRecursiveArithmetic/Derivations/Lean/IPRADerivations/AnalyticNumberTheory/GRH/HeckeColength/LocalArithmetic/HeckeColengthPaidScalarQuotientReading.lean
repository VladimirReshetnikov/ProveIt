import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthPaidScalarQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardArithmetic
import Mathlib.Data.ZMod.Basic

/-! Read the actual paid scalar quotient at the source residue precision. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPaidScalarQuotientReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val cof_eq cof_not_dvd)
open HeckeColengthPaidScalarQuotient (paidScalarQuotient paid_scalar_quotient_cofactor)
open StandardArithmetic (eval_pw eval_mul eval_rem eval_quo holds_prime_of_prime)

set_option autoImplicit false
set_option maxHeartbeats 400000

variable {k : ℕ}

/-- Read the actual quotient's cofactor congruence in the signed
integers used by the original native source. -/
theorem paid_scalar_quotient_matches_cofactor (p h d Y : PTm k) (e : Fin k → ℕ)
    (hp : Nat.Prime (termValue p e)) (hd : 0 < termValue d e) :
    let p' := termValue p e
    let v := termValue (val p d) e
    let u := termValue (quo d (pw p (val p d))) e
    let X := termValue (paidScalarQuotient p h d Y) e
    termValue d e = p'^v*u ∧ Nat.Coprime p' u ∧
      (p' : ℤ)^(termValue h e) ∣ (u : ℤ)*(X : ℤ) - ((termValue Y e / p'^v : ℕ) : ℤ) := by
  intro p' v u X
  let a := pw p (val p d)
  let U := quo d a
  let Q := pw p h
  let q := p'^(termValue h e)
  let Δ := [d ≐ succ (pred d), prime p]
  have possible := naturalTerms_sound (zero_or_succ (Γ := []) d) e (by simp)
  have dp : naturalTerms.Holds (d ≐ succ (pred d)) e := possible.resolve_left (Nat.ne_of_gt hd)
  have p'prime := holds_prime_of_prime p e hp
  have ctx : ∀ A ∈ Δ, naturalTerms.Holds A e := by simp [Δ, dp, p'prime]
  have hp' : Δ ⊢[PRAAx] prime p := Prf.hyp1
  have hd' : Δ ⊢[PRAAx] d ≐ succ (pred d) := Prf.hyp0
  have fac : termValue d e = termValue (a*U) e := naturalTerms_sound (cof_eq (m := d) hp'.andE₁) e ctx
  rw [eval_mul, eval_pw] at fac
  have hnd := naturalTerms_sound (cof_not_dvd hp'.andE₁ hd') e ctx
  change termValue (rem U p) e ≠ termValue (zero : PTm k) e at hnd
  rw [eval_rem _ _ e hp.pos, show termValue (zero : PTm k) e = 0 from rfl] at hnd
  have cop : Nat.Coprime p' u := hp.coprime_iff_not_dvd.mpr (fun div => hnd (Nat.mod_eq_zero_of_dvd div))
  have pay : termValue (rem (paidScalarQuotient p h d Y * U) Q) e = termValue (rem (quo Y a) Q) e :=
    naturalTerms_sound (paid_scalar_quotient_cofactor p h d Y hp' hd') e ctx
  have ha : 0 < termValue a e := by rw [eval_pw]; exact Nat.pow_pos hp.pos
  have hq : 0 < termValue Q e := by rw [eval_pw]; exact Nat.pow_pos hp.pos
  simp only [eval_rem _ _ e hq, eval_mul, eval_quo _ _ e ha] at pay
  rw [show termValue a e = p'^v from eval_pw _ _ e, show termValue Q e = q from eval_pw _ _ e] at pay
  change (X*u) % q = (termValue Y e / p'^v) % q at pay
  have m := congrArg (fun n : ℕ => (n : ZMod q)) pay
  rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul] at m
  refine ⟨fac, cop, ?_⟩
  have qCast : (q : ℤ) = (p' : ℤ)^(termValue h e) := Nat.cast_pow _ _
  rw [← qCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, _root_.mul_comm (u : ZMod q), m, sub_self]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPaidScalarQuotientReading
