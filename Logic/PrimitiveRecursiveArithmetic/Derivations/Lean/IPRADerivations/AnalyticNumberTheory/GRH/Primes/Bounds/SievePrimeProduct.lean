import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.ModulusEndpoint
import IPRADerivations.AnalyticNumberTheory.Sieve.Denominator.DenominatorBound
import IPRADerivations.Foundations.ChineseRemainder

/-!
# The GRH progression product and the finite sieve count

The progression product `apProd x r` and the finite sieve count use different
primality and congruence tests. They select the same primes. This gives
`P(x; r) ≤ 2^((1 + b(x)) · π(x; r, 1))` in the object calculus, with the
count from `DenominatorBound.finite_sieve_second` at cutoff `x + 1`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open LeanProofs.IPRA.AnalyticNumberTheory.DenominatorRange (P3 P3_L)
open LeanProofs.IPRA.AnalyticNumberTheory.SieveExpansion (cB inst2_cB)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePrimes (piB piB_at)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 isP_of_prime prime_of_isP)
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)
open scoped Fm

variable {k : Nat} {Γ : List (Fm PTm k)}

private abbrev sievePrimeParams (r z : PTm k) : PTm k :=
  pairT (succ z) (pairT (succ z) (P3 r (succ zero) z))

/-- The finite sieve's count of primes `p ≤ x` in the progression `1 mod r`. -/
abbrev sieveAPCount (x r z : PTm k) : PTm k := ap2 (sumF piB) (succ x) (sievePrimeParams r z)

private theorem packet_prime_bit (p : PTm k) : Γ ⊢[PRAAx] sg (ap1 primeCode p) ≐ isP p := by
  have isP_le : Γ ⊢[PRAAx] le (isP p) (succ zero) :=
    .orE (isP_01 p) (le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _))
      (le_congr Prf.hyp0.eqSymm (.eqRefl _) (le_refl _))
  exact bit_eq_of_imp (Common.sg_le_one _) isP_le
    (.impI (isP_of_prime (prime_of_test (one_le_of_sg Prf.hyp0))))
    (.impI (Common.sg_of_one_le (one_le_of_eq_one (test_of_prime (prime_of_isP Prf.hyp0)))))

private theorem progression_test_eq {p r : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p)
    (hr : Γ ⊢[PRAAx] r ≐ succ (pred r)) :
    Γ ⊢[PRAAx] eqb (rem p r) (rem (succ zero) r) ≐ eqb (rem (monus p (succ zero)) r) zero := by
  have split := eq_add_of_le hp
  refine AnalyticNumberTheory.GcdFiber.eqb_iff (.impI ?_) (.impI ?_)
  · have h : ((rem p r ≐ rem (succ zero) r) :: Γ) ⊢[PRAAx] rem p r ≐ rem (succ zero) r := Prf.hyp0
    have equal := (congrAp2 remF (.eqRefl (succ zero)) hr.wk).eqSymm.eqTrans
      (h.eqSymm.eqTrans (congrAp2 remF split.wk hr.wk))
    exact dvd_congr_left hr.wk.eqSymm (Foundations.ChineseRemainder.dvd_of_rem_eq equal)
  · have h : (dvd r (monus p (succ zero)) :: Γ) ⊢[PRAAx] dvd r (monus p (succ zero)) := Prf.hyp0
    have e := split.wk.eqTrans (congrAdd (.eqRefl _) (DiophantineNumberTheory.Coprime.eq_of_dvd' hr.wk h))
    exact (congrAp2 remF e (.eqRefl r)).eqTrans
      (Division.div_mod_add_mul (x := succ zero) (k := quo (monus p (succ zero)) r) hr.wk).andE₂

/-- The sieve summand agrees with the prime and progression mask in `apB`. -/
private theorem sieve_ap_indicator (p z : PTm k) {r : PTm k}
    (hr : Γ ⊢[PRAAx] r ≐ succ (pred r)) :
    Γ ⊢[PRAAx] inst2 piB p (sievePrimeParams r z) ≐
      sg (ap1 primeCode p) * eqb (rem (monus p (succ zero)) r) zero := by
  have core : Γ ⊢[PRAAx] inst2 piB p (sievePrimeParams r z) ≐
      eqb (rem p r) (rem (succ zero) r) * isP p := by
    refine (piB_at p (succ z) (P3 r (succ zero) z)).eqTrans ?_
    rw [inst2_cB]
    have r_eq : Γ ⊢[PRAAx] fstT (P3 r (succ zero) z) ≐ r := fst_pair _ _
    exact congrMul (Common.congrEqb (congrAp2 remF (.eqRefl p) r_eq)
      (congrAp2 remF (P3_L r (succ zero) z) r_eq)) (.eqRefl _)
  have code := packet_prime_bit (Γ := Γ) p
  refine core.eqTrans ((mul_comm _ _).eqTrans ((congrMul code.eqSymm (.eqRefl _)).eqTrans ?_))
  refine .orE (isP_01 p) ?_ ?_
  · have off := (code.wk (ψ := isP p ≐ zero)).eqTrans Prf.hyp0
    exact (mul_eq_zero_of_left off).eqTrans (mul_eq_zero_of_left off).eqSymm
  · have prime_bit : ((isP p ≐ succ zero) :: Γ) ⊢[PRAAx] isP p ≐ succ zero := Prf.hyp0
    have hp := le_trans le_one_two (prime_of_isP prime_bit).andE₁
    exact congrMul (.eqRefl _) (progression_test_eq hp hr.wk)

private theorem ap_factor_le_sieve_count {p r x z : PTm k}
    (hr : Γ ⊢[PRAAx] r ≐ succ (pred r)) (hp : Γ ⊢[PRAAx] le p x) :
    Γ ⊢[PRAAx] le (inst2 apB p r)
      (pw (pw (num 2) (succ (blog x))) (inst2 piB p (sievePrimeParams r z))) := by
  let bit := inst2 piB p (sievePrimeParams r z)
  let cap := pw (num 2) (succ (blog x))
  have mask := sieve_ap_indicator p z hr
  have bit_le : Γ ⊢[PRAAx] le bit (succ zero) := le_congr mask.eqSymm (one_mul _)
    (Common.mul_le_mul (Common.sg_le_one _) (Common.eqb_le_one _ _))
  rw [inst2_apB]
  refine le_congr (congrAdd (.eqRefl _) (congrMul mask (.eqRefl _))) (.eqRefl _) ?_
  change Γ ⊢[PRAAx] le (succ zero + bit * monus p (succ zero)) (pw cap bit)
  refine .orE (bit_cases bit_le) ?_ ?_
  · have h : ((bit ≐ zero) :: Γ) ⊢[PRAAx] bit ≐ zero := Prf.hyp0
    exact le_congr ((congrAdd (.eqRefl _) (mul_eq_zero_of_left h)).eqTrans (add_zero _)).eqSymm
      ((congrAp2 powF h (.eqRefl cap)).eqTrans (pw_zero cap)).eqSymm (le_refl _)
  · have h : ((bit ≐ succ zero) :: Γ) ⊢[PRAAx] bit ≐ succ zero := Prf.hyp0
    have bound := le_trans (Order.succ_le_succ hp.wk) (lt_blog_all (Γ := (bit ≐ succ zero) :: Γ) x)
    have one_add : ((bit ≐ succ zero) :: Γ) ⊢[PRAAx] succ zero + p ≐ succ p :=
      (add_comm _ _).eqTrans (succ_eq_add_one _).eqSymm
    exact le_congr (congrAdd (.eqRefl _) (mul_eq_of_left_one h)).eqSymm
      ((congrAp2 powF h (.eqRefl cap)).eqTrans (Common.pw_one cap)).eqSymm
      (le_trans (le_congr (.eqRefl _) one_add (add_le_add_left _ (Common.monus_le_self _ _))) bound)

/-- Bound the progression product by a power of `2` using the exact finite sieve count. -/
theorem ap_prod_le_sieve_count (x z : PTm k) {r : PTm k} (hr : Γ ⊢[PRAAx] le (succ zero) r) :
    Γ ⊢[PRAAx] le (apProd x r) (pw (num 2) (succ (blog x) * sieveAPCount x r z)) := by
  let cap := pw (num 2) (succ (blog x))
  have h := prod_le_prod_pw apB (succ zero) piB r zero (sievePrimeParams r z) cap (succ x) (.allI (.impI (by
    have hlt := Prf.hyp0 (Ax := PRAAx) (Γ := Γ.map Fm.shift) (φ := lt (var 0) (Syn.shift (succ x)))
    rw [show Syn.shift (succ x) = succ (Syn.shift x) by simp [Syn.shift]] at hlt
    have shift_params : Syn.shift (sievePrimeParams r z) = sievePrimeParams (Syn.shift r) (Syn.shift z) := by
      simp [sievePrimeParams, P3, Syn.shift]
    have shift_cap : Syn.shift cap = pw (num 2) (succ (blog (Syn.shift x))) := by
      simp [cap, blog, Syn.shift]
    rw [shift_params, shift_cap, show inst2 (succ zero : PTm 2) (var 0 : PTm (k + 1)) (Syn.shift (zero : PTm k)) =
      succ zero by simp [inst2]]
    exact le_congr (.eqRefl _) (one_mul _).eqSymm
      (ap_factor_le_sieve_count (Common.pos_shift (Common.pos_of_one_le hr)).wk (Order.le_of_lt_succ hlt)))))
  exact le_congr (.eqRefl _)
    ((congrMul (prod_one (succ x) zero) (.eqRefl _)).eqTrans ((one_mul _).eqTrans (pw_pow _ _ _))) h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
