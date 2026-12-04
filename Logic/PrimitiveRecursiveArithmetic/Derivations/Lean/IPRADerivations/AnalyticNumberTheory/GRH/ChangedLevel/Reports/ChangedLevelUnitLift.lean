import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CoprimeModulus
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiDivides
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.Smooth
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationMul
import IPRADerivations.DiophantineNumberTheory.ModularCertificate
import IPRADerivations.Foundations.CrtCoprime

/-!
# Unit residues lifted to a multiple modulus

The explicit lift of a unit residue `r` modulo `q` to a unit modulo a positive
multiple `Q` is `(r + q^φ(Q) * (Q + 1 - r)) mod Q`. At primes dividing `q`
it has the same remainder as `r`. At all other primes dividing `Q` it is
congruent to one by Euler's theorem and divisibility of the totients.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelUnitLift

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_mul_congr2)
open LeanProofs.IPRA.Foundations.CrtCoprime (remdvd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev liftValue (r q Q : PTm n) : PTm n :=
  r + pw q (phi Q) * monus (succ Q) r

/-- A primitive-recursive representative of the lifted residue. -/
abbrev liftUnit (r q Q : PTm n) : PTm n := rem (liftValue r q Q) Q

theorem subst_liftUnit {m : ℕ} (σ : Fin n → PTm m) (r q Q : PTm n) :
    Syn.subst σ (liftUnit r q Q) =
      liftUnit (Syn.subst σ r) (Syn.subst σ q) (Syn.subst σ Q) := by
  simp only [liftUnit, liftValue, rem, pw, phi, subst_ap2, PTm.subst_add, PTm.subst_mul,
    PTm.subst_monus, ConciseIPRA.PTm.subst_succ]

private theorem dvd_power_of_dvd {d q Q : PTm n}
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hdq : Γ ⊢[PRAAx] dvd d q) :
    Γ ⊢[PRAAx] dvd d (pw q (phi Q)) :=
  dvd_congr_left (pw_one d) (Smooth.pw_dvd_base_exp hd hq hdq
    (Common.one_le_of_pos (AnalyticNumberTheory.Order.phi_pos hQ)))

private theorem lift_remainder_of_dvd {r d q Q : PTm n}
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hdq : Γ ⊢[PRAAx] dvd d q)
    (hdQ : Γ ⊢[PRAAx] dvd d Q) :
    Γ ⊢[PRAAx] rem (liftUnit r q Q) d ≐ rem r d := by
  have hterm := dvd_mul' hd (monus (succ Q) r) (dvd_power_of_dvd hd hq hQ hdq)
  have hmod := rem_add_congr hd (Prf.eqRefl (rem r d)) (hterm.eqTrans (rem_zero d).eqSymm)
  exact (remdvd hd hQ hdQ).eqTrans
    (hmod.eqTrans (congrAp2 remF (add_zero _) (.eqRefl _)))

/-- The lift reduces to the prescribed residue below `q`. -/
theorem lift_remainder {r q Q : PTm n}
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hqQ : Γ ⊢[PRAAx] dvd q Q) (hr : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] rem (liftUnit r q Q) q ≐ r :=
  (lift_remainder_of_dvd hq hq hQ (dvd_self' hq) hqQ).eqTrans
    (Division.div_mod_of_lt hq hr).andE₂

private theorem power_remainder_one {p q Q : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hpQ : Γ ⊢[PRAAx] dvd p Q)
    (hpq : Γ ⊢[PRAAx] neg (dvd p q)) :
    Γ ⊢[PRAAx] rem (pw q (phi Q)) p ≐ rem one p := by
  have hpp := prime_eq_succ_pred hp
  have hphi := AnalyticNumberTheory.Order.phi_pos hpp
  have hfactor := eq_of_dvd' hphi (PhiDivides.phi_divides_at hpp hpQ)
  have hEuler := Euler.euler_at (CoprimeModulus.cop_symm hpp (gcd_prime hp hpq)) hpp
  have hpower := (congrAp2 powF hfactor (.eqRefl q)).eqTrans
    (pw_pow q (phi p) (quo (phi Q) (phi p))).eqSymm
  exact (congrAp2 remF hpower (.eqRefl p)).eqTrans
    ((AnalyticNumberTheory.Order.pw_rem_congr hpp hEuler _).eqTrans
      (congrAp2 remF (pw_base_one _) (.eqRefl p)))

private theorem lift_remainder_one {r p q Q : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hpQ : Γ ⊢[PRAAx] dvd p Q) (hpq : Γ ⊢[PRAAx] neg (dvd p q))
    (hr : Γ ⊢[PRAAx] le r (succ Q)) :
    Γ ⊢[PRAAx] rem (liftUnit r q Q) p ≐ rem one p := by
  have hpp := prime_eq_succ_pred hp
  have hm := rem_mul_congr2 hpp (power_remainder_one hp hpQ hpq)
    (Prf.eqRefl (rem (monus (succ Q) r) p))
  have ha := rem_add_congr hpp (Prf.eqRefl (rem r p)) hm
  have he : Γ ⊢[PRAAx] r + one * monus (succ Q) r ≐ Q + one :=
    (congrAdd (.eqRefl _) (one_mul _)).eqTrans
      ((eq_add_of_le hr).eqSymm.eqTrans (succ_eq_add_one Q))
  exact (remdvd hpp hQ hpQ).eqTrans (ha.eqTrans
    ((congrAp2 remF he (.eqRefl p)).eqTrans
      ((rem_add_congr hpp (hpQ.eqTrans (rem_zero p).eqSymm) (.eqRefl _)).eqTrans
        (congrAp2 remF (zero_add _) (.eqRefl p)))))

/-- Positive divisor maps carry the explicit lifted unit to the given unit residue. -/
theorem lift_unit {r q Q : PTm n}
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hqQ : Γ ⊢[PRAAx] dvd q Q) (hr : Γ ⊢[PRAAx] lt r q)
    (hu : Γ ⊢[PRAAx] gcd r q ≐ one) :
    Γ ⊢[PRAAx] lt (liftUnit r q Q) Q ⋏
      ((rem (liftUnit r q Q) q ≐ r) ⋏ (gcd (liftUnit r q Q) Q ≐ one)) := by
  refine .andI (div_mod_at (x := liftValue r q Q) hQ).andE₂ (.andI (lift_remainder hq hQ hqQ hr) ?_)
  let s := liftUnit r q Q
  let g := gcd s Q
  have hg := AnalyticNumberTheory.Order.gcd_pos_right (a := s) hQ
  change Γ ⊢[PRAAx] g ≐ one
  refine .orE (eq_or_ne g one) Prf.hyp0 ?_
  have hn : neg (g ≐ one) :: Γ ⊢[PRAAx] neg (g ≐ one) := Prf.hyp0
  have hg2 := CoprimeModulus.two_le_of_ne (Common.one_le_of_pos hg.wk) hn
  let p := lpf g
  have hp := (Smooth.lpf_two hg2).andE₁
  have hpg := (Smooth.lpf_two hg2).andE₂
  have hpp := prime_eq_succ_pred hp
  have hp2 : neg (g ≐ one) :: Γ ⊢[PRAAx] le two p := hp.andE₁
  have hps := dvd_trans' hpp hg.wk hpg (gcd_dvd_at hg.wk).andE₁
  have hpQ := dvd_trans' hpp hg.wk hpg (gcd_dvd_at hg.wk).andE₂
  have hbad := ValuationMul.not_dvd_one hp2
  refine .orE (eq_or_ne (rem q p) zero) ?_ ?_
  · have hpq : (dvd p q) :: neg (g ≐ one) :: Γ ⊢[PRAAx] dvd p q := Prf.hyp0
    have he := lift_remainder_of_dvd (r := r) hpp.wk hq.wk.wk hQ.wk.wk hpq hpQ.wk
    have hpr := he.eqSymm.eqTrans hps.wk
    exact .botE _ (.impE hbad.wk (dvd_congr hu.wk.wk (gcd_greatest' hpp.wk hpr hpq)))
  · have hpq : neg (dvd p q) :: neg (g ≐ one) :: Γ ⊢[PRAAx] neg (dvd p q) := Prf.hyp0
    have hrQ := le_trans (le_of_lt hr) (dvd_le' hq hqQ hQ)
    have hrs := le_trans hrQ (le_of_lt (Order.lt_succ_of_le (le_refl Q)))
    have he := lift_remainder_one hp.wk hQ.wk.wk hpQ.wk hpq hrs.wk.wk
    exact .botE _ (.impE hbad.wk (he.eqSymm.eqTrans hps.wk))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelUnitLift
