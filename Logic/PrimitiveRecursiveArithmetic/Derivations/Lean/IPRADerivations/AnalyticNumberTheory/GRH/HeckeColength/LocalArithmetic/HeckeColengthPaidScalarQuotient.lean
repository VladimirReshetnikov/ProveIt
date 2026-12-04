import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthDiagonalWeights

/-! Recover a scalar from its paid product using exactly the lost prime
precision and the unit part of the determinant denominator. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPaidScalarQuotient

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val cof_eq cof_not_dvd cof_eq_succ_pred pw_pos')
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_right_congr)
open HeckeColengthDiagonalWeights (inverseResidue inverse_residue_mul)

set_option autoImplicit false
set_option maxHeartbeats 400000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem quotient_of_mixed_remainder (a q x : PTm k)
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] quo (rem x (a*q)) a ≐ rem (quo x a) q := by
  have e := (Division.div_mod_mul (x := x) ha hq).andE₂
  have live := (div_mod_at (x := x) ha).andE₂
  exact (div_mod_unique_at ha e live).andE₁

/-- Divide out the prime part and invert the remaining prime-free
cofactor at the requested destination precision. -/
def paidScalarQuotient (p h d Y : PTm k) : PTm k :=
  let a := pw p (val p d)
  let q := pw p h
  rem (quo Y a * inverseResidue (quo d a) q) q

private theorem paid_cofactor_inverse (p h d : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    let q := pw p h
    let u := quo d (pw p (val p d))
    Γ ⊢[PRAAx] rem (inverseResidue u q * u) q ≐ rem one q := by
  intro q u
  have hu : Γ ⊢[PRAAx] u ≐ succ (pred u) := cof_eq_succ_pred hp.andE₁ hd
  have cop := AnalyticNumberTheory.Totient.coprime_pow hu (gcd_comm_one hu (gcd_prime hp (cof_not_dvd hp.andE₁ hd))) h
  exact inverse_residue_mul u q (pw_pos' (prime_eq_succ_pred hp) h) cop

/-- Multiplying the quotient the program actually returns by its unit
cofactor gives the divided numerator at the destination precision. -/
theorem paid_scalar_quotient_cofactor (p h d Y : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    let q := pw p h
    let a := pw p (val p d)
    let u := quo d a
    Γ ⊢[PRAAx] rem (paidScalarQuotient p h d Y * u) q ≐ rem (quo Y a) q := by
  intro q a u
  let v := inverseResidue u q
  let x := quo Y a
  have qpos := pw_pos' (prime_eq_succ_pred hp) h
  have drop := rem_mul_right_congr u qpos (Division.rem_idempotent (x := x*v) qpos)
  have assoc : Γ ⊢[PRAAx] (x*v)*u ≐ (v*u)*x := by ipra_ring
  exact drop.eqTrans ((congrAp2 remF assoc (.eqRefl q)).eqTrans
    ((rem_mul_right_congr x qpos (paid_cofactor_inverse p h d hp hd)).eqTrans
      (congrAp2 remF (one_mul x) (.eqRefl q))))

/-- The original quotient is recovered from the product residue at
`p^(h+v_p(d))`. The numerator may be any representative at that precision. -/
theorem paid_scalar_quotient_reads (p h d Y X : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    let a := pw p (val p d)
    let q := pw p h
    (Γ ⊢[PRAAx] rem (d*X) (a*q) ≐ rem Y (a*q)) →
    (Γ ⊢[PRAAx] paidScalarQuotient p h d Y ≐ rem X q) := by
  intro a q pay
  let u := quo d a
  let v := inverseResidue u q
  have ha := pw_pos' (prime_eq_succ_pred hp) (val p d)
  have hq := pw_pos' (prime_eq_succ_pred hp) h
  have cof : Γ ⊢[PRAAx] d ≐ a*u := cof_eq hp.andE₁
  have hx : Γ ⊢[PRAAx] d*X ≐ a*(u*X)+zero := by
    exact (congrMul cof (.eqRefl X)).eqTrans ((mul_assoc a u X).eqTrans (add_zero _).eqSymm)
  have div : Γ ⊢[PRAAx] quo (d*X) a ≐ u*X :=
    (div_mod_unique_at ha hx (Order.zero_lt_of_eq_succ ha)).andE₁
  have quoEq := (quotient_of_mixed_remainder a q (d*X) ha hq).eqSymm.eqTrans
    ((congrAp2 quoF pay (.eqRefl a)).eqTrans (quotient_of_mixed_remainder a q Y ha hq))
  have residue := (congrAp2 remF div (.eqRefl q)).eqSymm.eqTrans quoEq
  have inv := paid_cofactor_inverse p h d hp hd
  have reorder : Γ ⊢[PRAAx] (u*X)*v ≐ (v*u)*X := by ipra_ring
  exact (rem_mul_right_congr v hq residue).eqSymm.eqTrans
    ((congrAp2 remF reorder (.eqRefl q)).eqTrans
      ((rem_mul_right_congr X hq inv).eqTrans (congrAp2 remF (one_mul X) (.eqRefl q))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPaidScalarQuotient
