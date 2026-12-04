import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthDiagonalWeights
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthPairingMultinomial

/-! The two original Hecke diagonal weights are computed for each
literal retained exponent column at its prescribed prime precision. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPairingDiagonalProvider

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val cof_eq_succ_pred cof_not_dvd pw_pos')
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_right_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthDiagonalWeights (pairingWeight subst_pairingWeight inverseResidue inverse_residue_mul pairing_weight_mul_denominator)
open HeckeColengthExponentWords (letterCount variableCount degree exponentCount exponentWords subst_exponentWords)
open HeckeColengthPairingMultinomial (pairingDenominator retained_pairing_denominator_budget)

set_option autoImplicit false
set_option maxHeartbeats 420000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The source uses `f = T.frobExp * N` and pairing exponent
`N * k^2 * f`, retaining the original exponent exactly. -/
def pairingPower (P f : PTm k) : PTm k := letterCount P * (pw (variableCount P) two * f)
ipra_subst pairingPower [PTm.subst_mul, pw, subst_ap2, subst_fstT, subst_sndT, two,
  ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ]

/-- The exact scalar congruence before multiplying back the prime
part. This determines the residue of the original integral ratio
even if the denominator has nonzero valuation. -/
theorem pairing_weight_mul_cofactor (p h R b : PTm k) (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    let t := val p b
    let u := quo b (pw p t)
    let q := pw p h
    Γ ⊢[PRAAx] rem (pairingWeight p h R b*u) q ≐ rem (pw p (monus R t)) q := by
  intro t u q
  let s := pw p (monus R t)
  let v := inverseResidue u q
  have hq := pw_pos' (prime_eq_succ_pred hp) h
  have hu : Γ ⊢[PRAAx] u ≐ succ (pred u) := cof_eq_succ_pred hp.andE₁ hb
  have cop := AnalyticNumberTheory.Totient.coprime_pow hu (gcd_comm_one hu (gcd_prime hp (cof_not_dvd hp.andE₁ hb))) h
  have inv := inverse_residue_mul u q hq cop
  have openWeight := rem_mul_right_congr u hq (rem_rem' (s*v) hq)
  have ordered : Γ ⊢[PRAAx] (s*v)*u ≐ (v*u)*s := by ipra_ring
  exact openWeight.eqTrans ((congrAp2 remF ordered (.eqRefl q)).eqTrans
    ((rem_mul_right_congr s hq inv).eqTrans (congrAp2 remF ((mul_comm one s).eqTrans (Common.mul_one_right s)) (.eqRefl q))))

/-- The actual retained source denominator has positive value and a
valuation within the original square-in-rank payment. -/
theorem retained_pairing_power_budget (P i p f : PTm k) (hp : Γ ⊢[PRAAx] prime p)
    (rank : Γ ⊢[PRAAx] le one (variableCount P)) (hi : Γ ⊢[PRAAx] lt i (exponentCount P))
    (degreeBound : Γ ⊢[PRAAx] lt (degree P) (pw p f)) :
    let b := pairingDenominator P (entry (exponentWords P) i)
    Γ ⊢[PRAAx] (b ≐ succ (pred b)) ⋏ le (val p b) (pairingPower P f) := by
  intro b
  let K := variableCount P
  let N := letterCount P
  have linear := retained_pairing_denominator_budget P i p f hp hi degreeBound
  have square : Γ ⊢[PRAAx] le K (pw K two) :=
    le_congr (Common.mul_one_right K) (Common.pw_two K).eqSymm (mul_le_mul_left K rank)
  exact .andI linear.andE₁
    (le_trans linear.andE₂ (mul_le_mul_left N (mul_le_mul_right f square)))

/-- The two computed entries at each original retained exponent
address pay the prescribed prime power at the actual modulus. -/
theorem retained_pairing_weight_mul (P i p h f : PTm k) (hp : Γ ⊢[PRAAx] prime p)
    (rank : Γ ⊢[PRAAx] le one (variableCount P)) (hi : Γ ⊢[PRAAx] lt i (exponentCount P))
    (degreeBound : Γ ⊢[PRAAx] lt (degree P) (pw p f)) :
    let R := pairingPower P f
    let b := pairingDenominator P (entry (exponentWords P) i)
    let q := pw p h
    Γ ⊢[PRAAx] rem (pairingWeight p h R b*b) q ≐ rem (pw p R) q := by
  intro R b q
  have budget := retained_pairing_power_budget P i p f hp rank hi degreeBound
  exact pairing_weight_mul_denominator p h R b hp budget.andE₁ budget.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPairingDiagonalProvider
