import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.SieveWeightedCount
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.DivisorSums.TauParity

/-!
# The GRH first-layer product from the weighted sieve

For `x ≥ 16` and `m ≤ ⌊√x⌋`, the first-layer product over the divisors of `m`
is at most `2^(25 · x · τ(m))`. The count in the exponent is the library's
Dirichlet convolution of the constant-one functions. Adding the existing
higher-layer estimate gives a binary logarithm bound on the literal packet
product.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.ConvolutionAssoc (dv)
open LeanProofs.IPRA.AnalyticNumberTheory.DirichletLeibniz (cvB cv_at)
open LeanProofs.IPRA.AnalyticNumberTheory.TauParity (tau)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody)
open LeanProofs.IPRA.AnalyticNumberTheory.TotientCorollaries (phi_zero)
open LeanProofs.IPRA.Signum (sg_succ)
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num pred)
open LeanProofs.ConciseIPRA.Syn (var)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms

variable {k : Nat} {Γ : List (Fm PTm k)}

private theorem tau_factor (r m : PTm k) :
    Γ ⊢[PRAAx] inst2 (cvB (succ zero) (succ zero)) r (pairT m zero) ≐ dv r m := by
  refine (cv_at (succ zero) (succ zero) r m zero).eqTrans ?_
  simp only [inst2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact (congrMul (.eqRefl _) (one_mul _)).eqTrans (Common.mul_one_right _)

private theorem divisor_power (r m x : PTm k) :
    Γ ⊢[PRAAx] inst2 ppB r (pairT m x) ≐ pw (pw (apProd x r) (phi r)) (dv r m) := by
  have exponent : Γ ⊢[PRAAx] eqb (rem m r) zero * phi r ≐ phi r * dv r m := by
    refine .orE (zero_or_succ r) ?_ ?_
    · have h : ((r ≐ zero) :: Γ) ⊢[PRAAx] r ≐ zero := Prf.hyp0
      have vanishes := (congrAp2 (sumF totBody) h h).eqTrans phi_zero
      exact (mul_eq_zero_of_right vanishes).eqTrans (mul_eq_zero_of_left vanishes).eqSymm
    · have h : ((r ≐ succ (pred r)) :: Γ) ⊢[PRAAx] r ≐ succ (pred r) := Prf.hyp0
      have bit := (Common.congrSg h).eqTrans (sg_succ _)
      exact (mul_comm _ _).eqTrans (congrMul (.eqRefl _) (mul_eq_of_left_one bit).eqSymm)
  exact (ppB_pow r m x).eqTrans ((congrAp2 powF exponent (.eqRefl _)).eqTrans (pw_pow _ _ _).eqSymm)

private theorem sieve_factor_le {r m x : PTm k} (hx : Γ ⊢[PRAAx] le (num 16) x)
    (hrx : Γ ⊢[PRAAx] le r (isqrt x)) :
    Γ ⊢[PRAAx] le (inst2 ppB r (pairT m x))
      (pw (pw (num 2) (num 25 * x)) (inst2 (cvB (succ zero) (succ zero)) r (pairT m zero))) := by
  refine le_congr (divisor_power r m x).eqSymm (congrAp2 powF (tau_factor r m).eqSymm (.eqRefl _)) ?_
  refine AnalyticNumberTheory.DivisorCases.divisor_orE (d := r) (N := m) ?_ ?_
  · have off : ((dv r m ≐ zero) :: Γ) ⊢[PRAAx] dv r m ≐ zero := Prf.hyp0
    exact le_congr ((congrAp2 powF off (.eqRefl _)).eqTrans (pw_zero _)).eqSymm
      ((congrAp2 powF off (.eqRefl _)).eqTrans (pw_zero _)).eqSymm (le_refl _)
  · exact pw_le_pw _ (ap_prod_totient_le_sieve hx.wk.wk (Common.one_le_of_pos Prf.hyp1) hrx.wk.wk)

/-- Bound the exact first-layer product by charging `25x` in the dyadic exponent to each divisor of `m`. -/
theorem phi_prod_le_sieve {m x : PTm k} (hx : Γ ⊢[PRAAx] le (num 16) x)
    (hmx : Γ ⊢[PRAAx] le m (isqrt x)) :
    Γ ⊢[PRAAx] le (phiProd m x) (pw (num 2) (num 25 * x * tau m)) := by
  let cap := pw (num 2) (num 25 * x)
  have shift_hx : Γ.map Fm.shift ⊢[PRAAx] le (num 16) (Syn.shift x) := by
    simpa [Syn.shift] using Order.shift_le hx
  have shift_hmx : Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift m) (isqrt (Syn.shift x)) := by
    simpa [isqrt, Syn.shift] using Order.shift_le hmx
  have folded := prod_le_prod_pw ppB (succ zero) (cvB (succ zero) (succ zero))
    (pairT m x) zero (pairT m zero) cap (succ m) (.allI (.impI (by
      have hr := Prf.hyp0 (Ax := PRAAx) (Γ := Γ.map Fm.shift) (φ := lt (var 0) (Syn.shift (succ m)))
      rw [show Syn.shift (succ m) = succ (Syn.shift m) by simp [Syn.shift]] at hr
      have shift_cap : Syn.shift cap = pw (num 2) (num 25 * Syn.shift x) := by simp [cap, Syn.shift]
      simp only [shift_pairT, shift_cap, show Syn.shift (zero : PTm k) = zero by simp [Syn.shift]]
      rw [show inst2 (succ zero : PTm 2) (var 0 : PTm (k + 1)) zero = succ zero by simp [inst2]]
      exact le_congr (.eqRefl _) (one_mul _).eqSymm
        (sieve_factor_le shift_hx.wk (le_trans (Order.le_of_lt_succ hr) shift_hmx.wk)))))
  exact le_congr (.eqRefl _)
    ((congrMul (prod_one (succ m) zero) (.eqRefl _)).eqTrans ((one_mul _).eqTrans (pw_pow _ _ _))) folded

/-- The sieve bounds the first layer of the literal prime product, leaving the higher layers unchanged. -/
theorem prime_product_le_sieve {m x : PTm k} (hm : Γ ⊢[PRAAx] le (succ zero) m)
    (hx : Γ ⊢[PRAAx] le (num 16) x) (hmx : Γ ⊢[PRAAx] le m (isqrt x)) :
    Γ ⊢[PRAAx] le (app RiemannIPRA.primeProduct (five m zero zero (succ zero) x))
      (pw (num 2) (num 25 * x * tau m) * higherLayers m x) := by
  have hx₂ : Γ ⊢[PRAAx] le (num 2) x := le_trans (by ipra_le 14) hx
  exact le_congr (prime_product_phi m x hm hx₂).eqSymm (.eqRefl _)
    (mul_le_mul_right (higherLayers m x) (phi_prod_le_sieve hx hmx))

/-- A binary logarithm bound on the literal prime product from the sieve and the higher-layer estimate. -/
theorem prime_product_bits_le_sieve {m x : PTm k} (hm : Γ ⊢[PRAAx] le (succ zero) m)
    (hx : Γ ⊢[PRAAx] le (num 16) x) (hmx : Γ ⊢[PRAAx] le m (isqrt x)) :
    Γ ⊢[PRAAx] le (blog (app RiemannIPRA.primeProduct (five m zero zero (succ zero) x)))
      (num 25 * x * tau m + succ (blog x) * m * blog x * succ (isqrt x)) := by
  have hx₂ : Γ ⊢[PRAAx] le (num 2) x := le_trans (by ipra_le 14) hx
  have higher := le_trans (higher_layers_le m x hm hx₂)
    (nested_pw_le_dyadic (le_trans le_one_two hx₂) m (succ (isqrt x)))
  exact blog_le_of_le_pw (le_trans (prime_product_le_sieve hm hx hmx)
    (le_congr (.eqRefl _) (pw_add (num 2) _ _).eqSymm (mul_le_mul_left _ higher)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
